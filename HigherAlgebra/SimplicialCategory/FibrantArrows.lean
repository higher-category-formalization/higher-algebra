module

public import HigherToposTheory.Chapter2.EnrichedCartesianSquares
public import HigherToposTheory.Chapter5.CoherentCollageCylinder
public import HigherToposTheory.Chapter3.CartesianExponentials
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import HigherToposTheory.Chapter1.BousfieldLocalEquivalences
import HigherToposTheory.Chapter1.EnrichedDiagramFree
import HigherToposTheory.Chapter5.LocalObjectLimits
-- The body of `coherentCylinderEndpoint` is not exposed and has no public lemma. We need that it is
-- the pair of the identity and a constant map.
import all HigherToposTheory.Chapter5.CoherentCollageCylinder

/-!
# The simplicial category of arrows

Let `C` be a simplicial category. A fibrant arrow of `C` is a morphism `G` such that composition
with `G` is a Kan fibration of mapping spaces (`FibrantArrow`). The fibrant arrows form a simplicial
category `FibrantArrow.category C`. The mapping space from `G` to `G'` is the strict pullback of the
mapping spaces of the sources and of the targets, so its points are strictly commutative squares.

The source and the target of an arrow are simplicial functors, and `G ↦ G.hom` is a transformation
between them. It gives a functor `FibrantArrow.toArrows` from the coherent nerve of
`FibrantArrow.category C` to the simplicial set of arrows of the coherent nerve of `C`.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra EnrichedCategory Limits MonoidalCategory HigherToposTheory
  SSet
open MonoidalClosed Opposite
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.SimplicialCategory

variable (C : Type u) [EnrichedCategory SSet.{u} C]

section

variable {C} {W X Y Z : C}

private theorem id_comp_aux {H K : SSet.{u}} {i : 𝟙_ _ ⟶ K} {q : K ⟶ (X ⟶[SSet.{u}] X)}
    (p : H ⟶ (X ⟶[SSet.{u}] Y)) (h : i ≫ q = eId SSet.{u} X) :
    (λ_ H).inv ≫ i ▷ H ≫ (q ⊗ₘ p) ≫ eComp SSet.{u} X X Y = p := by
  rw [whiskerRight_comp_tensorHom_assoc, h, tensorHom_def', Category.assoc,
    ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]

private theorem comp_id_aux {H K : SSet.{u}} {i : 𝟙_ _ ⟶ K} {q : K ⟶ (Y ⟶[SSet.{u}] Y)}
    (p : H ⟶ (X ⟶[SSet.{u}] Y)) (h : i ≫ q = eId SSet.{u} Y) :
    (ρ_ H).inv ≫ H ◁ i ≫ (p ⊗ₘ q) ≫ eComp SSet.{u} X Y Y = p := by
  rw [whiskerLeft_comp_tensorHom_assoc, h, tensorHom_def, Category.assoc,
    ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]

private theorem assoc_aux {H₁ H₂ H₃ K K' : SSet.{u}} {p₁ : H₁ ⟶ (W ⟶[SSet.{u}] X)}
    {p₂ : H₂ ⟶ (X ⟶[SSet.{u}] Y)} {p₃ : H₃ ⟶ (Y ⟶[SSet.{u}] Z)} {c : H₁ ⊗ H₂ ⟶ K}
    {c' : H₂ ⊗ H₃ ⟶ K'} {q : K ⟶ (W ⟶[SSet.{u}] Y)} {q' : K' ⟶ (X ⟶[SSet.{u}] Z)}
    (h : c ≫ q = (p₁ ⊗ₘ p₂) ≫ eComp SSet.{u} W X Y)
    (h' : c' ≫ q' = (p₂ ⊗ₘ p₃) ≫ eComp SSet.{u} X Y Z) :
    (α_ H₁ H₂ H₃).inv ≫ c ▷ H₃ ≫ (q ⊗ₘ p₃) ≫ eComp SSet.{u} W Y Z =
      H₁ ◁ c' ≫ (p₁ ⊗ₘ q') ≫ eComp SSet.{u} W X Z := by
  rw [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc, h, h',
    ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc, ← e_assoc,
    associator_inv_naturality_assoc]

end

/-- An arrow of a simplicial category such that composition with it is a Kan fibration of mapping
spaces. -/
structure FibrantArrow where
  /-- The source of the arrow. -/
  src : ForgetEnrichment SSet.{u} C
  /-- The target of the arrow. -/
  tgt : ForgetEnrichment SSet.{u} C
  /-- The underlying morphism. -/
  hom : src ⟶ tgt
  /-- Composition with the morphism is a Kan fibration. -/
  mem_fibrations (X : ForgetEnrichment SSet.{u} C) :
    Fibration (eHomWhiskerLeft SSet.{u} X hom)

namespace FibrantArrow

variable {C}

/-- The simplicial set of strictly commutative squares from `G` to `G'`. -/
noncomputable abbrev Hom (G G' : FibrantArrow C) : SSet.{u} :=
  pullback (eHomWhiskerLeft SSet.{u} G.src G'.hom) (eHomWhiskerRight SSet.{u} G.hom G'.tgt)

/-- The map of the sources in a commutative square. -/
noncomputable abbrev homSrc (G G' : FibrantArrow C) : Hom G G' ⟶ (G.src ⟶[SSet.{u}] G'.src) :=
  pullback.fst _ _

/-- The map of the targets in a commutative square. -/
noncomputable abbrev homTgt (G G' : FibrantArrow C) : Hom G G' ⟶ (G.tgt ⟶[SSet.{u}] G'.tgt) :=
  pullback.snd _ _

/-- The defining equation of the mapping space between two arrows. -/
theorem hom_w (G G' : FibrantArrow C) :
    homSrc G G' ≫ eHomWhiskerLeft SSet.{u} G.src G'.hom =
      homTgt G G' ≫ eHomWhiskerRight SSet.{u} G.hom G'.tgt := pullback.condition

/-- The composition on sources and on targets gives a point of the mapping space of squares. -/
theorem comp_w (G G' G'' : FibrantArrow C) :
    ((homSrc G G' ⊗ₘ homSrc G' G'') ≫ eComp SSet.{u} _ _ _) ≫
        eHomWhiskerLeft SSet.{u} G.src G''.hom =
      ((homTgt G G' ⊗ₘ homTgt G' G'') ≫ eComp SSet.{u} _ _ _) ≫
        eHomWhiskerRight SSet.{u} G.hom G''.tgt := by
  have h := eHomWhiskerLeft_whiskerRight_eComp (X := G.src) (Z := G''.tgt) G'.hom
  rw [Category.assoc, Category.assoc, eComp_eHomWhiskerLeft, eComp_eHomWhiskerRight,
    ← Category.assoc, ← Category.assoc, tensorHom_comp_whiskerLeft, tensorHom_comp_whiskerRight,
    hom_w G' G'', ← hom_w G G', ← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft,
    Category.assoc, Category.assoc, h]

/-- The identities of source and target give a point of the mapping space of squares. -/
theorem id_w (G : FibrantArrow C) :
    eId SSet.{u} G.src ≫ eHomWhiskerLeft SSet.{u} G.src G.hom =
      eId SSet.{u} G.tgt ≫ eHomWhiskerRight SSet.{u} G.hom G.tgt := by
  rw [← eHomEquiv_id, ← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerLeft,
    ← eHomEquiv_comp_eHomWhiskerRight, Category.id_comp, Category.comp_id]

/-- The simplicial category of arrows. -/
noncomputable instance : EnrichedCategory SSet.{u} (FibrantArrow C) where
  Hom := Hom
  id G := pullback.lift (eId SSet.{u} G.src) (eId SSet.{u} G.tgt) (id_w G)
  comp G G' G'' := pullback.lift ((homSrc G G' ⊗ₘ homSrc G' G'') ≫ eComp SSet.{u} _ _ _)
    ((homTgt G G' ⊗ₘ homTgt G' G'') ≫ eComp SSet.{u} _ _ _) (comp_w G G' G'')
  id_comp G G' := by
    apply pullback.hom_ext <;> simp only [Category.assoc, limit.lift_π] <;>
      exact (id_comp_aux _ (by simp)).trans (Category.id_comp _).symm
  comp_id G G' := by
    apply pullback.hom_ext <;> simp only [Category.assoc, limit.lift_π] <;>
      exact (comp_id_aux _ (by simp)).trans (Category.id_comp _).symm
  assoc G G' G'' G''' := by
    apply pullback.hom_ext <;> simp only [Category.assoc, limit.lift_π]
    · exact assoc_aux (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)
    · exact assoc_aux (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)

variable (B : SmallSimplicialCategory.{u})

/-- The small simplicial category of arrows. -/
noncomputable abbrev category : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (FibrantArrow B)

/-- A strictly commutative square as a morphism of the ordinary category of arrows. -/
noncomputable def homMk {B : SmallSimplicialCategory.{u}} {G G' : FibrantArrow B}
    (a : G.src ⟶ G'.src) (b : G.tgt ⟶ G'.tgt)
    (w : a ≫ G'.hom = G.hom ≫ b) :
    @Quiver.Hom (ForgetEnrichment SSet.{u} (category B)) _ G G' :=
  (eHomEquiv SSet.{u}).symm
    (pullback.lift (eHomEquiv SSet.{u} a) (eHomEquiv SSet.{u} b) (by
      rw [← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight, w]))

/-- The point of the mapping space that belongs to a strictly commutative square. -/
theorem eHomEquiv_homMk {B : SmallSimplicialCategory.{u}} {G G' : FibrantArrow B}
    (a : G.src ⟶ G'.src) (b : G.tgt ⟶ G'.tgt)
    (w : a ≫ G'.hom = G.hom ≫ b) : eHomEquiv SSet.{u} (homMk a b w) =
      pullback.lift (eHomEquiv SSet.{u} a) (eHomEquiv SSet.{u} b) (by
        rw [← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight, w]) :=
  Equiv.apply_symm_apply _ _

private theorem comp_aux {H H' K : SSet.{u}} {X Y Z : B} {E : 𝟙_ _ ⟶ H} {E' : 𝟙_ _ ⟶ K}
    {p : H ⟶ (X ⟶[SSet.{u}] Y)} {q : K ⟶ (Y ⟶[SSet.{u}] Z)} {r : H' ⟶ (X ⟶[SSet.{u}] Z)}
    {c : H ⊗ K ⟶ H'} {a : 𝟙_ _ ⟶ (X ⟶[SSet.{u}] Y)} {a' : 𝟙_ _ ⟶ (Y ⟶[SSet.{u}] Z)}
    (ha : E ≫ p = a) (ha' : E' ≫ q = a') (hc : c ≫ r = (p ⊗ₘ q) ≫ eComp SSet.{u} X Y Z) :
    ((λ_ _).inv ≫ (E ⊗ₘ E') ≫ c) ≫ r = (λ_ _).inv ≫ (a ⊗ₘ a') ≫ eComp SSet.{u} X Y Z := by
  rw [Category.assoc, Category.assoc, hc, ← ha, ← ha', ← tensorHom_comp_tensorHom_assoc]

/-- Strictly commutative squares are composed by composing their sources and their targets. -/
theorem homMk_comp_homMk {B : SmallSimplicialCategory.{u}} {G G' G'' : FibrantArrow B}
    {a : G.src ⟶ G'.src} {b : G.tgt ⟶ G'.tgt} (w : a ≫ G'.hom = G.hom ≫ b)
    {a' : G'.src ⟶ G''.src} {b' : G'.tgt ⟶ G''.tgt} (w' : a' ≫ G''.hom = G'.hom ≫ b')
    {a'' : G.src ⟶ G''.src} {b'' : G.tgt ⟶ G''.tgt} (w'' : a'' ≫ G''.hom = G.hom ≫ b'')
    (ha : a ≫ a' = a'') (hb : b ≫ b' = b'') :
    homMk a b w ≫ homMk a' b' w' = homMk a'' b'' w'' := by
  subst ha hb
  apply (eHomEquiv SSet.{u}).injective
  refine (eHomEquiv_comp SSet.{u} _ _).trans (Eq.trans ?_ (eHomEquiv_homMk _ _ _).symm)
  rw [eHomEquiv_homMk, eHomEquiv_homMk]
  apply pullback.hom_ext
  · refine (comp_aux B (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)
      (pullback.lift_fst _ _ _)).trans ?_
    exact (eHomEquiv_comp SSet.{u} a a').symm.trans (pullback.lift_fst _ _ _).symm
  · refine (comp_aux B (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
      (pullback.lift_snd _ _ _)).trans ?_
    exact (eHomEquiv_comp SSet.{u} b b').symm.trans (pullback.lift_snd _ _ _).symm

private theorem whiskerRight_aux {H H' K : SSet.{u}} {X Y Z : B} (E : 𝟙_ _ ⟶ H)
    {p : H ⟶ (X ⟶[SSet.{u}] Y)} {q : K ⟶ (Y ⟶[SSet.{u}] Z)} {r : H' ⟶ (X ⟶[SSet.{u}] Z)}
    {c : H ⊗ K ⟶ H'} {a : 𝟙_ _ ⟶ (X ⟶[SSet.{u}] Y)} (ha : E ≫ p = a)
    (hc : c ≫ r = (p ⊗ₘ q) ≫ eComp SSet.{u} X Y Z) :
    ((λ_ K).inv ≫ E ▷ K ≫ c) ≫ r = q ≫ (λ_ _).inv ≫ a ▷ _ ≫ eComp SSet.{u} X Y Z := by
  rw [Category.assoc, Category.assoc, hc, whiskerRight_comp_tensorHom_assoc, ha, tensorHom_def',
    Category.assoc, ← leftUnitor_inv_naturality_assoc]

/-- Composition with a square of arrows is composition with its sources on the sources. -/
theorem eHomWhiskerRight_homSrc {B : SmallSimplicialCategory.{u}} {G G' : FibrantArrow B}
    (a : G.src ⟶ G'.src)
    (b : G.tgt ⟶ G'.tgt) (w : a ≫ G'.hom = G.hom ≫ b) (K : FibrantArrow B) :
    eHomWhiskerRight SSet.{u} (homMk a b w) K ≫ homSrc G K =
      homSrc G' K ≫ eHomWhiskerRight SSet.{u} a K.src :=
  whiskerRight_aux B _ (by rw [eHomEquiv_homMk]; exact pullback.lift_fst _ _ _)
    (pullback.lift_fst _ _ _)

/-- Composition with a square of arrows is composition with its targets on the targets. -/
theorem eHomWhiskerRight_homTgt {B : SmallSimplicialCategory.{u}} {G G' : FibrantArrow B}
    (a : G.src ⟶ G'.src)
    (b : G.tgt ⟶ G'.tgt) (w : a ≫ G'.hom = G.hom ≫ b) (K : FibrantArrow B) :
    eHomWhiskerRight SSet.{u} (homMk a b w) K ≫ homTgt G K =
      homTgt G' K ≫ eHomWhiskerRight SSet.{u} b K.tgt :=
  whiskerRight_aux B _ (by rw [eHomEquiv_homMk]; exact pullback.lift_snd _ _ _)
    (pullback.lift_snd _ _ _)

/-- The simplicial functor that sends an arrow to its source. -/
noncomputable def srcFunctor : category B ⟶ B where
  obj G := G.src
  map G G' := homSrc G G'
  map_id _ := pullback.lift_fst _ _ _
  map_comp _ _ _ := pullback.lift_fst _ _ _

/-- The simplicial functor that sends an arrow to its target. -/
noncomputable def tgtFunctor : category B ⟶ B where
  obj G := G.tgt
  map G G' := homTgt G G'
  map_id _ := pullback.lift_snd _ _ _
  map_comp _ _ _ := pullback.lift_snd _ _ _

/-- The functor to the sources sends a strictly commutative square to its map of sources. -/
theorem srcFunctor_forget_map_homMk {B : SmallSimplicialCategory.{u}} {G G' : FibrantArrow B}
    (a : G.src ⟶ G'.src) (b : G.tgt ⟶ G'.tgt) (w : a ≫ G'.hom = G.hom ≫ b) :
    (srcFunctor B).forget.map (homMk a b w) = a :=
  (congrArg (· ≫ _) (eHomEquiv_homMk a b w)).trans (pullback.lift_fst _ _ _)

/-- The functor to the targets sends a strictly commutative square to its map of targets. -/
theorem tgtFunctor_forget_map_homMk {B : SmallSimplicialCategory.{u}} {G G' : FibrantArrow B}
    (a : G.src ⟶ G'.src) (b : G.tgt ⟶ G'.tgt) (w : a ≫ G'.hom = G.hom ≫ b) :
    (tgtFunctor B).forget.map (homMk a b w) = b :=
  (congrArg (· ≫ _) (eHomEquiv_homMk a b w)).trans (pullback.lift_snd _ _ _)

/-- The arrows form a simplicial transformation from the source to the target. -/
noncomputable def transformation : GradedNatTrans (𝟙_ (Center SSet.{u})) (srcFunctor B)
    ((show category B ⟶ category B from 𝟙 _).comp SSet.{u} (tgtFunctor B)) where
  app G := eHomEquiv SSet.{u} G.hom
  naturality G G' := by
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨⟨⟩, f⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hom_w G G') n) f

/-- The functor from arrows with a parameter in the interval. -/
noncomputable def cylinder :
    (simplicialNerveFunctor.obj (category B)) ⊗ (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj B :=
  coherentCollageCylinder (𝟙 (category B)) ≫ simplicialNerveFunctor.map
    (SimplicialEnrichedCollage.desc (𝟙 (category B)) (srcFunctor B) (tgtFunctor B)
      (transformation B))

/-- The functor from the ∞-category of arrows in the simplicial category to the ∞-category of
functors from the interval to the nerve. -/
noncomputable def toArrows : simplicialNerveFunctor.obj (category B) ⟶
    (ihom (Δ[1] : SSet.{u})).obj (simplicialNerveFunctor.obj B) :=
  curry ((β_ _ _).hom ≫ cylinder B)

/-- The start of the cylinder is the functor that sends an arrow to its source. -/
theorem cylinder_zero :
    coherentCylinderEndpoint _ 0 ≫ cylinder B = simplicialNerveFunctor.map (srcFunctor B) := by
  rw [cylinder, ← Category.assoc, coherentCollageCylinder_source]
  exact (simplicialNerveFunctor.map_comp _ _).symm.trans (congrArg simplicialNerveFunctor.map
    (SimplicialEnrichedCollage.sourceInclusion_comp_desc ..))

/-- The end of the cylinder is the functor that sends an arrow to its target. -/
theorem cylinder_one :
    coherentCylinderEndpoint _ 1 ≫ cylinder B = simplicialNerveFunctor.map (tgtFunctor B) := by
  rw [cylinder, ← Category.assoc, coherentCollageCylinder_target, simplicialNerveFunctor.map_id,
    Category.id_comp]
  exact (simplicialNerveFunctor.map_comp _ _).symm.trans (congrArg simplicialNerveFunctor.map
    (SimplicialEnrichedCollage.targetInclusion_comp_desc ..))

/-- The comparison functor sends an arrow to an arrow with the same source. -/
theorem toArrows_evalAtVertex_zero : toArrows B ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) _ =
    simplicialNerveFunctor.map (srcFunctor B) := by
  rw [comp_evalAtVertex, toArrows, uncurry_curry, ← cylinder_zero, ← Category.assoc]
  congr 1

/-- The comparison functor sends an arrow to an arrow with the same target. -/
theorem toArrows_evalAtVertex_one : toArrows B ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) _ =
    simplicialNerveFunctor.map (tgtFunctor B) := by
  rw [comp_evalAtVertex, toArrows, uncurry_curry, ← cylinder_one, ← Category.assoc]
  congr 1

/-- The vertex of the nerve that belongs to an arrow. -/
noncomputable abbrev vertex (G : FibrantArrow B) :
    (simplicialNerveFunctor.obj (category B)) _⦋0⦌ :=
  (coherentNerveVertexEquiv (category B)).symm G

/-- The functor to the arrows of the nerve sends an arrow to the edge given by its morphism. -/
theorem toArrows_vertex (G : FibrantArrow B) :
    (functionSpaceVertexEquiv _ _).symm ((toArrows B).app _ (vertex B G)) =
      (coherentNerveEdgeOfPoint (eHomEquiv SSet.{u} G.hom)).val := by
  refine (LocalEquivalences.functionSpaceVertexEquiv_symm_app _ _).trans ?_
  rw [toArrows, uncurry_curry]
  have h : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (vertex B G)) ≫ (β_ _ _).hom =
      lift (SSet.const (vertex B G)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, h, cylinder, ← Category.assoc]
  refine (congrArg (· ≫ _) (coherentCollageCylinder_vertical (𝟙 (category B)) G)).trans ?_
  have hb : coherentCollageBridge (𝟙 (category B)) G =
      coherentNerveEdgeOfPoint (C := simplicialCollage (𝟙 (category B)))
        (b := SimplicialEnrichedCollage.source (𝟙 (category B)) G)
        (c := SimplicialEnrichedCollage.target (𝟙 (category B)) G)
        (SimplicialEnrichedCollage.mixedEdge (𝟙 (category B)) G) :=
    (coherentNerveEdgeOfPoint_eq _).symm
  rw [hb]
  refine (congrArg Subtype.val (coherentNerveEdgeOfPoint_map
    (C := simplicialCollage (𝟙 (category B))) (D := B)
    (SimplicialEnrichedCollage.desc (𝟙 (category B)) (srcFunctor B) (tgtFunctor B)
      (transformation B))
    (b := SimplicialEnrichedCollage.source (𝟙 (category B)) G)
    (c := SimplicialEnrichedCollage.target (𝟙 (category B)) G)
    (SimplicialEnrichedCollage.mixedEdge (𝟙 (category B)) G))).trans ?_
  exact congrArg (fun u ↦ (coherentNerveEdgeOfPoint (C := B) (b := G.src) (c := G.tgt) u).val)
    (SimplicialEnrichedCollage.mixedEdge_desc ..)

end FibrantArrow

end HigherAlgebra.SimplicialCategory
