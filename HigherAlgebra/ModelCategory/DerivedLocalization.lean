module

public import HigherAlgebra.ModelCategory.BifibrantNerve
public import HigherAlgebra.ModelCategory.DerivedAdjunction
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherAlgebra.Fibrations.CylinderLifting
import HigherToposTheory.Chapter1.FibrantSimplicialCategories
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import HigherToposTheory.Chapter4.CoherentRealizationProducts
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherAlgebra.ModelCategory.BifibrantNerve
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter4.WeakExponentialLimit.RealizedWeakExponential
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# Localization criterion for derived left adjoints on the bifibrant nerve

Let `F ⊣ G` be a simplicial Quillen endoadjunction on a simplicial model category `C` in which
every object is cofibrant, and let `V` be the coherent nerve map of the restricted right adjoint
on the full simplicial subcategory of bifibrant objects.

Given a natural transformation `η : 𝟭 C ⟶ F` whose right mate `m : G ⟶ 𝟭 C` is simplicially
natural and satisfies `adj.unit.app X ≫ m.app (F.obj X) = η.app X`, the simplicial naturality of
`m` induces a simplicial homotopy `β : V ⟶ 𝟙 Op` on the bifibrant coherent nerve `Op`.
Composing an adjunction unit `𝟙 Op ⟶ U ≫ V` of any left adjoint `U` to `V` with `U ▷ β` yields a
`LocalizationUnit U` whose component at every vertex `x` (representing a bifibrant object `X`)
corresponds in the ordinary localization `(weakEquivalences C).Localization` to `Q.map (η.app X)`.

If `F.map (η.app X)` and `η.app (F.obj X)` are weak equivalences for every fibrant object `X`,
then both whiskerings of this unit are pointwise equivalences, so `U` is a localization
endofunctor by HTT Proposition 5.2.7.4 (`localizationUnitCriterion`).
-/

open CategoryTheory CartesianMonoidalCategory HigherToposTheory
open HigherToposTheory.WeakExponentialLimit HomotopicalAlgebra Limits
open MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open LeanFormalizations.Quasicategories.SimplicialComponents (ComponentCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.ModelCategory

noncomputable section

variable {C : Type (u + 1)} [Category.{u} C] [ModelCategory C]
  [EnrichedOrdinaryCategory SSet.{u} C]

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private abbrev B (C : Type (u + 1)) [Category.{u} C] [ModelCategory C]
    [EnrichedOrdinaryCategory SSet.{u} C] :=
  bifibrantSimplicialCategory.{u, u + 1, u, u + 1} C

private abbrev Op (C : Type (u + 1)) [Category.{u} C] [ModelCategory C]
    [EnrichedOrdinaryCategory SSet.{u} C] :=
  simplicialNerveFunctor.obj (B C)

private abbrev locQ (C : Type (u + 1)) [Category.{u} C] [ModelCategory C] :=
  MorphismProperty.Q (weakEquivalences C)

private theorem kan_bifibrant (hC : IsSimplicialModelCategory.{u} C) :
    ∀ X Y : B C, (X ⟶[SSet.{u + 1}] Y).KanComplex := by
  obtain ⟨T, hT⟩ := hC
  intro X Y
  have hk : (X.down.obj ⟶[SSet.{u}] Y.down.obj).KanComplex :=
    (isFibrant_iff _).mp ((T.enrichedModelTensors hT).hom_isFibrant
      (X := X.down.obj) (Y := Y.down.obj))
  change (SSet.uliftFunctor.{u + 1, u}.obj (X.down.obj ⟶[SSet.{u}] Y.down.obj)).KanComplex
  infer_instance

/-- The coherent nerve of the bifibrant simplicial subcategory of a simplicial model category
is a quasicategory. -/
public theorem quasicategory_bifibrantNerve (hC : IsSimplicialModelCategory.{u} C) :
    (simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} C)).Quasicategory :=
  simplicialNerve_quasicategory_of_isFibrant (B C) (kan_bifibrant hC)

/-! ### Simplicial homotopy on the bifibrant nerve from a simplicially natural transformation -/

private def uliftPoint {X Y : B C} (f : X.down.obj ⟶ Y.down.obj) :
    𝟙_ SSet.{u + 1} ⟶ (X ⟶[SSet.{u + 1}] Y) :=
  Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 1, u} ≫
    SSet.uliftFunctor.{u + 1, u}.map (eHomEquiv SSet.{u} f)

private theorem uliftPoint_whiskerRight {X Y : B C} (f : X.down.obj ⟶ Y.down.obj) (Z : B C) :
    eHomWhiskerRight SSet.{u + 1} (ForgetEnrichment.homOf SSet.{u + 1} (uliftPoint f))
      (ForgetEnrichment.of SSet.{u + 1} Z) =
    SSet.uliftFunctor.{u + 1, u}.map (eHomWhiskerRight SSet.{u} f Z.down.obj) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let w := eHomEquiv SSet.{u} f
  change (λ_ _).inv ≫ (Functor.LaxMonoidal.ε L ≫ L.map w) ▷ _ ≫
      Functor.LaxMonoidal.μ L _ _ ≫ L.map (eComp SSet.{u} X.down.obj Y.down.obj Z.down.obj) =
    L.map ((λ_ _).inv ≫ w ▷ _ ≫ eComp SSet.{u} X.down.obj Y.down.obj Z.down.obj)
  rw [Functor.map_comp, Functor.map_comp, comp_whiskerRight, Category.assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.left_unitality_inv_assoc]

private theorem uliftPoint_whiskerLeft (Z : B C) {X Y : B C} (f : X.down.obj ⟶ Y.down.obj) :
    eHomWhiskerLeft SSet.{u + 1} (ForgetEnrichment.of SSet.{u + 1} Z)
      (ForgetEnrichment.homOf SSet.{u + 1} (uliftPoint f)) =
    SSet.uliftFunctor.{u + 1, u}.map (eHomWhiskerLeft SSet.{u} Z.down.obj f) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let w := eHomEquiv SSet.{u} f
  change (ρ_ _).inv ≫ _ ◁ (Functor.LaxMonoidal.ε L ≫ L.map w) ≫
      Functor.LaxMonoidal.μ L _ _ ≫ L.map (eComp SSet.{u} Z.down.obj X.down.obj Y.down.obj) =
    L.map ((ρ_ _).inv ≫ _ ◁ w ≫ eComp SSet.{u} Z.down.obj X.down.obj Y.down.obj)
  rw [Functor.map_comp, Functor.map_comp, whiskerLeft_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc, Functor.LaxMonoidal.right_unitality_inv_assoc]

/-- The walking arrow as a small simplicial category. -/
private abbrev I : SmallSimplicialCategory.{u + 1} :=
  cosimplicialThickening.obj ⦋1⦌

private theorem eId_comp_eId_comp {α : Type (u + 1)} [EnrichedCategory SSet.{u + 1} α] (X : α) :
    (λ_ (𝟙_ SSet.{u + 1})).hom ≫ eId SSet.{u + 1} X =
      (eId SSet.{u + 1} X ⊗ₘ eId SSet.{u + 1} X) ≫ eComp SSet.{u + 1} X X X := by
  have h1 := e_id_comp SSet.{u + 1} X X
  have h2 := congrArg (eId SSet.{u + 1} X ≫ ·) h1
  rw [Category.comp_id, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
    ← tensorHom_def'_assoc] at h2
  exact (congrArg ((λ_ (𝟙_ SSet.{u + 1})).hom ≫ ·) h2.symm).trans
    (by rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp])

private theorem constObj_map_id {α β : Type (u + 1)}
    [EnrichedCategory SSet.{u + 1} α] [EnrichedCategory SSet.{u + 1} β] (X : β) (x : α) :
    eId SSet.{u + 1} x ≫ toUnit (x ⟶[SSet.{u + 1}] x) ≫ eId SSet.{u + 1} X =
      eId SSet.{u + 1} X := by
  have h : eId SSet.{u + 1} x ≫ toUnit (x ⟶[SSet.{u + 1}] x) = 𝟙 (𝟙_ SSet.{u + 1}) :=
    (isTerminalTensorUnit (C := SSet.{u + 1})).hom_ext _ _
  rw [← Category.assoc, h, Category.id_comp]

private theorem constObj_map_comp {α β : Type (u + 1)}
    [EnrichedCategory SSet.{u + 1} α] [EnrichedCategory SSet.{u + 1} β] (X : β) (x y z : α) :
    eComp SSet.{u + 1} x y z ≫ toUnit (x ⟶[SSet.{u + 1}] z) ≫ eId SSet.{u + 1} X =
      ((toUnit (x ⟶[SSet.{u + 1}] y) ≫ eId SSet.{u + 1} X) ⊗ₘ
        (toUnit (y ⟶[SSet.{u + 1}] z) ≫ eId SSet.{u + 1} X)) ≫ eComp SSet.{u + 1} X X X := by
  have h : eComp SSet.{u + 1} x y z ≫ toUnit (x ⟶[SSet.{u + 1}] z) =
      (toUnit (x ⟶[SSet.{u + 1}] y) ⊗ₘ toUnit (y ⟶[SSet.{u + 1}] z)) ≫ (λ_ (𝟙_ SSet.{u + 1})).hom :=
    (isTerminalTensorUnit (C := SSet.{u + 1})).hom_ext _ _
  rw [← Category.assoc, h, Category.assoc, eId_comp_eId_comp X, ← tensorHom_comp_tensorHom_assoc]

private def constObj {D E : SmallSimplicialCategory.{u + 1}} (X : E) : D ⟶ E where
  obj _ := X
  map _ _ := toUnit _ ≫ eId SSet.{u + 1} X
  map_id x := constObj_map_id (α := D.α) (β := E.α) X x
  map_comp x y z := constObj_map_comp (α := D.α) (β := E.α) X x y z

private theorem constObj_comp {D E E' : SmallSimplicialCategory.{u + 1}} (X : E) (F : E ⟶ E') :
    constObj (D := D) X ≫ F = constObj (F.obj X) := by
  refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) fun _ _ ↦ ?_
  change (toUnit _ ≫ eId SSet.{u + 1} X) ≫ F.map X X = toUnit _ ≫ eId SSet.{u + 1} (F.obj X)
  rw [Category.assoc, F.map_id]

private def constInterval (k : Fin 2) (D : SmallSimplicialCategory.{u + 1}) : D ⟶ I.{u} :=
  constObj (⟨ULift.up k⟩ : I.{u})

private def isInitial_tensor_right (X : SSet.{u + 1}) {Y : SSet.{u + 1}} (hY : IsInitial Y) :
    IsInitial (X ⊗ Y) :=
  IsInitial.ofUniqueHom
    (fun Z ↦ ((ihom.adjunction X).homEquiv Y Z).symm (hY.to _))
    (fun Z _ ↦ ((ihom.adjunction X).homEquiv Y Z).injective (hY.hom_ext _ _))

private def isInitial_tensor_left {X : SSet.{u + 1}} (hX : IsInitial X) (Y : SSet.{u + 1}) :
    IsInitial (X ⊗ Y) :=
  IsInitial.ofIso (isInitial_tensor_right Y hX) (β_ Y X)

/-- The canonical 1-simplex `Δ[1] ⟶ N(I)`. -/
private def intervalInclusion : (Δ[1] : SSet.{u + 1}) ⟶ simplicialNerveFunctor.obj I.{u} :=
  SSet.yonedaEquiv.symm (𝟙 I.{u})

private theorem stdSimplex_const_comp_intervalInclusion (k : Fin 2) :
    (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
      intervalInclusion.{u} =
    SSet.const ((coherentNerveVertexEquiv I.{u}).symm ⟨ULift.up k⟩) := by
  apply SSet.yonedaEquiv.injective
  apply (coherentNerveVertexEquiv I.{u}).injective
  rw [SSet.yonedaEquiv_const]
  erw [Equiv.apply_symm_apply]
  have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) := by
    apply SSet.yonedaEquiv.injective
    rfl
  rw [h1, SSet.yonedaEquiv_comp, coherentNerveVertexEquiv_eval]
  rfl

section SimplicialHomotopy

variable {F : C ⥤ C} {G : EnrichedFunctor SSet.{u} C C}
  {adj : F ⊣ enrichedUnderlying G} (q : IsQuillenAdjunction adj)
  (cof : ∀ X : C, IsCofibrant X)
  (m : enrichedUnderlying G ⟶ 𝟭 C)
  (hm_enr : ∀ X Y : C, G.map X Y ≫ eHomWhiskerLeft SSet.{u} (G.obj X) (m.app Y) =
    eHomWhiskerRight SSet.{u} (m.app X) Y)

private abbrev G_B : B C ⟶ B C := bifibrantRightSimplicialFunctor q cof

private def m_B (X : B C) :
    ForgetEnrichment.of SSet.{u + 1} ((G_B q cof).obj X) ⟶ ForgetEnrichment.of SSet.{u + 1} X :=
  ForgetEnrichment.homOf SSet.{u + 1} (uliftPoint (m.app X.down.obj))

include hm_enr in
private theorem m_B_natural (X Y : B C) :
    (G_B q cof).map X Y ≫
      eHomWhiskerLeft SSet.{u + 1} (ForgetEnrichment.of SSet.{u + 1} ((G_B q cof).obj X))
        (m_B q cof m Y) =
    eHomWhiskerRight SSet.{u + 1} (m_B q cof m X) (ForgetEnrichment.of SSet.{u + 1} Y) := by
  dsimp only [m_B]
  erw [uliftPoint_whiskerLeft, uliftPoint_whiskerRight]
  change SSet.uliftFunctor.{u + 1, u}.map (G.map X.down.obj Y.down.obj) ≫
      SSet.uliftFunctor.{u + 1, u}.map
        (eHomWhiskerLeft SSet.{u} (G.obj X.down.obj) (m.app Y.down.obj)) =
    SSet.uliftFunctor.{u + 1, u}.map (eHomWhiskerRight SSet.{u} (m.app X.down.obj) Y.down.obj)
  rw [← Functor.map_comp, hm_enr]

private theorem eComp_comp_eHomWhiskerLeft {α : Type (u + 1)} [EnrichedCategory SSet.{u + 1} α]
    (X Y Z W : α) (f : ForgetEnrichment.of SSet.{u + 1} Z ⟶ ForgetEnrichment.of SSet.{u + 1} W) :
    eComp SSet.{u + 1} X Y Z ≫ eHomWhiskerLeft SSet.{u + 1} (ForgetEnrichment.of SSet.{u + 1} X) f =
      (𝟙 (X ⟶[SSet.{u + 1}] Y) ⊗ₘ
        eHomWhiskerLeft SSet.{u + 1} (ForgetEnrichment.of SSet.{u + 1} Y) f) ≫
      eComp SSet.{u + 1} X Y W := by
  let h : 𝟙_ SSet.{u + 1} ⟶ (Z ⟶[SSet.{u + 1}] W) := ForgetEnrichment.homTo SSet.{u + 1} f
  have htri : (ρ_ ((X ⟶[SSet.{u + 1}] Y) ⊗ (Y ⟶[SSet.{u + 1}] Z))).inv =
      ((X ⟶[SSet.{u + 1}] Y) ◁ (ρ_ (Y ⟶[SSet.{u + 1}] Z)).inv) ≫
        (α_ (X ⟶[SSet.{u + 1}] Y) (Y ⟶[SSet.{u + 1}] Z) (𝟙_ SSet.{u + 1})).inv := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · exact (isTerminalTensorUnit (C := SSet.{u + 1})).hom_ext _ _
  change eComp SSet.{u + 1} X Y Z ≫ (ρ_ (X ⟶[SSet.{u + 1}] Z)).inv ≫
      ((X ⟶[SSet.{u + 1}] Z) ◁ h) ≫ eComp SSet.{u + 1} X Z W =
    (𝟙 (X ⟶[SSet.{u + 1}] Y) ⊗ₘ ((ρ_ (Y ⟶[SSet.{u + 1}] Z)).inv ≫
      ((Y ⟶[SSet.{u + 1}] Z) ◁ h) ≫ eComp SSet.{u + 1} Y Z W)) ≫ eComp SSet.{u + 1} X Y W
  rw [id_tensorHom, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc]
  rw [← Category.assoc (eComp SSet.{u + 1} X Y Z), rightUnitor_inv_naturality, Category.assoc,
    ← Category.assoc (eComp SSet.{u + 1} X Y Z ▷ _), ← whisker_exchange, Category.assoc,
    htri, Category.assoc, ← Category.assoc (α_ _ _ _).inv,
    ← associator_inv_naturality_right, Category.assoc]
  congr 2
  exact e_assoc SSet.{u + 1} X Y Z W

private theorem eComp_comp_eHomWhiskerRight {α : Type (u + 1)} [EnrichedCategory SSet.{u + 1} α]
    (W X Y Z : α) (f : ForgetEnrichment.of SSet.{u + 1} W ⟶ ForgetEnrichment.of SSet.{u + 1} X) :
    eComp SSet.{u + 1} X Y Z ≫ eHomWhiskerRight SSet.{u + 1} f (ForgetEnrichment.of SSet.{u + 1} Z) =
      (eHomWhiskerRight SSet.{u + 1} f (ForgetEnrichment.of SSet.{u + 1} Y) ⊗ₘ
        𝟙 (Y ⟶[SSet.{u + 1}] Z)) ≫
      eComp SSet.{u + 1} W Y Z := by
  let h : 𝟙_ SSet.{u + 1} ⟶ (W ⟶[SSet.{u + 1}] X) := ForgetEnrichment.homTo SSet.{u + 1} f
  have htri : (λ_ ((X ⟶[SSet.{u + 1}] Y) ⊗ (Y ⟶[SSet.{u + 1}] Z))).inv =
      ((λ_ (X ⟶[SSet.{u + 1}] Y)).inv ▷ (Y ⟶[SSet.{u + 1}] Z)) ≫
        (α_ (𝟙_ SSet.{u + 1}) (X ⟶[SSet.{u + 1}] Y) (Y ⟶[SSet.{u + 1}] Z)).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · exact (isTerminalTensorUnit (C := SSet.{u + 1})).hom_ext _ _
    · apply CartesianMonoidalCategory.hom_ext <;> simp
  change eComp SSet.{u + 1} X Y Z ≫ (λ_ (X ⟶[SSet.{u + 1}] Z)).inv ≫
      (h ▷ (X ⟶[SSet.{u + 1}] Z)) ≫ eComp SSet.{u + 1} W X Z =
    (((λ_ (X ⟶[SSet.{u + 1}] Y)).inv ≫ (h ▷ (X ⟶[SSet.{u + 1}] Y)) ≫
      eComp SSet.{u + 1} W X Y) ⊗ₘ 𝟙 (Y ⟶[SSet.{u + 1}] Z)) ≫ eComp SSet.{u + 1} W Y Z
  rw [tensorHom_id, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
  rw [← Category.assoc (eComp SSet.{u + 1} X Y Z), leftUnitor_inv_naturality, Category.assoc,
    ← Category.assoc (_ ◁ eComp SSet.{u + 1} X Y Z), whisker_exchange, Category.assoc,
    htri, Category.assoc, ← Category.assoc (α_ _ _ _).hom,
    ← associator_naturality_left, Category.assoc]
  congr 2
  have hα := congrArg ((α_ (W ⟶[SSet.{u + 1}] X) (X ⟶[SSet.{u + 1}] Y)
    (Y ⟶[SSet.{u + 1}] Z)).hom ≫ ·) (e_assoc SSet.{u + 1} W X Y Z)
  rw [Iso.hom_inv_id_assoc] at hα
  exact hα.symm

private def mateObj (p : (B C) × I.{u}) : B C :=
  match p with
  | (X, ⟨⟨⟨0, _⟩⟩⟩) => (G_B q cof).obj X
  | (X, ⟨⟨⟨1, _⟩⟩⟩) => X

include hm_enr in
/-- The enriched functor `B × I ⟶ B` encoding the simplicially natural transformation `m`. -/
private def mateCylinderFunctor :
    SimplicialCategoryProduct.obj (B C) I.{u} ⟶ B C where
  obj := mateObj q cof
  map p q' :=
    match p, q' with
    | (X, ⟨⟨⟨0, _⟩⟩⟩), (Y, ⟨⟨⟨0, _⟩⟩⟩) => fst (X ⟶[SSet.{u + 1}] Y) _ ≫ (G_B q cof).map X Y
    | (X, ⟨⟨⟨1, _⟩⟩⟩), (Y, ⟨⟨⟨1, _⟩⟩⟩) => fst (X ⟶[SSet.{u + 1}] Y) _
    | (X, ⟨⟨⟨0, _⟩⟩⟩), (Y, ⟨⟨⟨1, _⟩⟩⟩) =>
        fst (X ⟶[SSet.{u + 1}] Y) _ ≫ (G_B q cof).map X Y ≫
          eHomWhiskerLeft SSet.{u + 1} (ForgetEnrichment.of SSet.{u + 1} ((G_B q cof).obj X))
            (m_B q cof m Y)
    | (_, ⟨⟨⟨1, _⟩⟩⟩), (_, ⟨⟨⟨0, _⟩⟩⟩) =>
        (isInitial_tensor_right _
          (simplicialThickening_isInitial_of_lt (⟨⟨1⟩⟩ : I.{u}) ⟨⟨0⟩⟩ (by decide))).to _
  map_id p :=
    match p with
    | (X, ⟨⟨⟨0, _⟩⟩⟩) => by
        change SimplicialCategoryProduct.productId (B C) I.{u} (X, ⟨⟨0⟩⟩) ≫
          fst (X ⟶[SSet.{u + 1}] X) _ ≫ (G_B q cof).map X X = eId SSet.{u + 1} ((G_B q cof).obj X)
        rw [← Category.assoc, SimplicialCategoryProduct.productId, lift_fst, (G_B q cof).map_id]
    | (X, ⟨⟨⟨1, _⟩⟩⟩) => by
        change SimplicialCategoryProduct.productId (B C) I.{u} (X, ⟨⟨1⟩⟩) ≫
          fst (X ⟶[SSet.{u + 1}] X) _ = eId SSet.{u + 1} X
        rw [SimplicialCategoryProduct.productId, lift_fst]
  map_comp p₁ p₂ p₃ :=
    match p₁, p₂, p₃ with
    | (X, ⟨⟨⟨0, _⟩⟩⟩), (Y, ⟨⟨⟨0, _⟩⟩⟩), (Z, ⟨⟨⟨0, _⟩⟩⟩) => by
        change SimplicialCategoryProduct.productComp (B C) I.{u} (X, ⟨⟨0⟩⟩) (Y, ⟨⟨0⟩⟩) (Z, ⟨⟨0⟩⟩) ≫
            fst (X ⟶[SSet.{u + 1}] Z) _ ≫ (G_B q cof).map X Z =
          ((fst (X ⟶[SSet.{u + 1}] Y) _ ≫ (G_B q cof).map X Y) ⊗ₘ
            (fst (Y ⟶[SSet.{u + 1}] Z) _ ≫ (G_B q cof).map Y Z)) ≫
            eComp SSet.{u + 1} ((G_B q cof).obj X) ((G_B q cof).obj Y) ((G_B q cof).obj Z)
        rw [← Category.assoc, SimplicialCategoryProduct.productComp, lift_fst, Category.assoc]
        dsimp only
        erw [(G_B q cof).map_comp]
        rw [tensorHom_comp_tensorHom_assoc]
    | (X, ⟨⟨⟨0, _⟩⟩⟩), (Y, ⟨⟨⟨0, _⟩⟩⟩), (Z, ⟨⟨⟨1, _⟩⟩⟩) => by
        change SimplicialCategoryProduct.productComp (B C) I.{u} (X, ⟨⟨0⟩⟩) (Y, ⟨⟨0⟩⟩) (Z, ⟨⟨1⟩⟩) ≫
            fst (X ⟶[SSet.{u + 1}] Z) _ ≫ (G_B q cof).map X Z ≫
              eHomWhiskerLeft SSet.{u + 1} _ (m_B q cof m Z) =
          ((fst (X ⟶[SSet.{u + 1}] Y) _ ≫ (G_B q cof).map X Y) ⊗ₘ
            (fst (Y ⟶[SSet.{u + 1}] Z) _ ≫ (G_B q cof).map Y Z ≫
              eHomWhiskerLeft SSet.{u + 1} _ (m_B q cof m Z))) ≫
            eComp SSet.{u + 1} ((G_B q cof).obj X) ((G_B q cof).obj Y) Z
        rw [← Category.assoc, SimplicialCategoryProduct.productComp, lift_fst, Category.assoc]
        dsimp only
        erw [(G_B q cof).map_comp_assoc,
          eComp_comp_eHomWhiskerLeft (α := (B C).α) ((G_B q cof).obj X) ((G_B q cof).obj Y)
            ((G_B q cof).obj Z) Z (m_B q cof m Z)]
        erw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
          Category.assoc]
    | (_, ⟨⟨⟨0, _⟩⟩⟩), (_, ⟨⟨⟨1, _⟩⟩⟩), (_, ⟨⟨⟨0, _⟩⟩⟩) =>
        (isInitial_tensor_right _
          (isInitial_tensor_right _
            (simplicialThickening_isInitial_of_lt (⟨⟨1⟩⟩ : I.{u}) ⟨⟨0⟩⟩ (by decide)))).hom_ext _ _
    | (X, ⟨⟨⟨0, _⟩⟩⟩), (Y, ⟨⟨⟨1, _⟩⟩⟩), (Z, ⟨⟨⟨1, _⟩⟩⟩) => by
        change SimplicialCategoryProduct.productComp (B C) I.{u} (X, ⟨⟨0⟩⟩) (Y, ⟨⟨1⟩⟩) (Z, ⟨⟨1⟩⟩) ≫
            fst (X ⟶[SSet.{u + 1}] Z) _ ≫ (G_B q cof).map X Z ≫
              eHomWhiskerLeft SSet.{u + 1} _ (m_B q cof m Z) =
          ((fst (X ⟶[SSet.{u + 1}] Y) _ ≫ (G_B q cof).map X Y ≫
              eHomWhiskerLeft SSet.{u + 1} _ (m_B q cof m Y)) ⊗ₘ
            fst (Y ⟶[SSet.{u + 1}] Z) _) ≫ eComp SSet.{u + 1} ((G_B q cof).obj X) Y Z
        rw [← Category.assoc, SimplicialCategoryProduct.productComp, lift_fst, Category.assoc]
        dsimp only
        erw [m_B_natural q cof m hm_enr X Z,
          eComp_comp_eHomWhiskerRight (α := (B C).α) ((G_B q cof).obj X) X Y Z (m_B q cof m X),
          ← m_B_natural q cof m hm_enr X Y]
        erw [tensorHom_comp_tensorHom_assoc, Category.comp_id]
    | (_, ⟨⟨⟨1, _⟩⟩⟩), (_, ⟨⟨⟨0, _⟩⟩⟩), (_, ⟨⟨⟨0, _⟩⟩⟩) =>
        (isInitial_tensor_left
          (isInitial_tensor_right _
            (simplicialThickening_isInitial_of_lt (⟨⟨1⟩⟩ : I.{u}) ⟨⟨0⟩⟩ (by decide))) _).hom_ext _ _
    | (_, ⟨⟨⟨1, _⟩⟩⟩), (_, ⟨⟨⟨0, _⟩⟩⟩), (_, ⟨⟨⟨1, _⟩⟩⟩) =>
        (isInitial_tensor_left
          (isInitial_tensor_right _
            (simplicialThickening_isInitial_of_lt (⟨⟨1⟩⟩ : I.{u}) ⟨⟨0⟩⟩ (by decide))) _).hom_ext _ _
    | (_, ⟨⟨⟨1, _⟩⟩⟩), (_, ⟨⟨⟨1, _⟩⟩⟩), (_, ⟨⟨⟨0, _⟩⟩⟩) =>
        (isInitial_tensor_right _
          (isInitial_tensor_right _
            (simplicialThickening_isInitial_of_lt (⟨⟨1⟩⟩ : I.{u}) ⟨⟨0⟩⟩ (by decide)))).hom_ext _ _
    | (X, ⟨⟨⟨1, _⟩⟩⟩), (Y, ⟨⟨⟨1, _⟩⟩⟩), (Z, ⟨⟨⟨1, _⟩⟩⟩) => by
        change SimplicialCategoryProduct.productComp (B C) I.{u} (X, ⟨⟨1⟩⟩) (Y, ⟨⟨1⟩⟩) (Z, ⟨⟨1⟩⟩) ≫
            fst (X ⟶[SSet.{u + 1}] Z) _ =
          (fst (X ⟶[SSet.{u + 1}] Y) _ ⊗ₘ fst (Y ⟶[SSet.{u + 1}] Z) _) ≫ eComp SSet.{u + 1} X Y Z
        rw [SimplicialCategoryProduct.productComp, lift_fst]

/-- The cylinder `Op ⊗ Δ[1] ⟶ Op` induced by `mateCylinderFunctor`. -/
private def mateCylinder : Op C ⊗ (Δ[1] : SSet.{u + 1}) ⟶ Op C :=
  (𝟙 (Op C) ⊗ₘ intervalInclusion.{u}) ≫ (coherentNerveProductIso (B C) I.{u}).hom ≫
    simplicialNerveFunctor.map (mateCylinderFunctor q cof m hm_enr)

private theorem thickening_diag_hom_ext (k : Fin 2) {A : SSet.{u + 1}}
    (f g : A ⟶ ((⟨ULift.up k⟩ : I.{u}) ⟶[SSet.{u + 1}] ⟨ULift.up k⟩)) : f = g := by
  have : Quiver.IsThin (SimplicialThickening.Path (ULift.up.{u + 1} k) (ULift.up.{u + 1} k)) :=
    inferInstance
  have : Subsingleton (SimplicialThickening.Path (ULift.up.{u + 1} k) (ULift.up.{u + 1} k)) :=
    SimplicialThickening.Path.subsingleton_of_forall_not_lt (fun _ h h' ↦ lt_asymm h h')
  apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro t
  exact nerve.ext_of_isThin (C := SimplicialThickening.Path (ULift.up.{u + 1} k) (ULift.up.{u + 1} k))
    (funext fun _ ↦ Subsingleton.elim
      (α := SimplicialThickening.Path (ULift.up.{u + 1} k) (ULift.up.{u + 1} k)) _ _)

private theorem const_coherentNerveVertex_eq_map_constInterval (k : Fin 2)
    (D : SmallSimplicialCategory.{u + 1}) :
    (SSet.const ((coherentNerveVertexEquiv I.{u}).symm ⟨ULift.up k⟩) :
      simplicialNerveFunctor.obj D ⟶ simplicialNerveFunctor.obj I.{u}) =
    simplicialNerveFunctor.map (constInterval k D) := by
  apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro s
  refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ ?_) fun _ _ ↦ ?_
  · have hpt := Equiv.apply_symm_apply (coherentNerveVertexEquiv I.{u}) ⟨ULift.up k⟩
    rw [coherentNerveVertexEquiv_eval] at hpt
    exact hpt
  · exact thickening_diag_hom_ext k _ _

private theorem ι₀_comp_mateCylinder :
    SSet.ι₀ ≫ mateCylinder q cof m hm_enr = bifibrantRightNerveMap q cof := by
  have hpair : SSet.ι₀ ≫ (𝟙 (Op C) ⊗ₘ intervalInclusion.{u}) ≫
      (coherentNerveProductIso (B C) I.{u}).hom =
      simplicialNerveFunctor.map (SimplicialCategoryProduct.pair (𝟙 (B C)) (constInterval 0 (B C))) := by
    let : PreservesLimits simplicialNerveFunctor.{u + 1} :=
      coherentRealizationAdjunction.rightAdjoint_preservesLimits
    apply (mapIsLimitOfPreservesOfIsLimit simplicialNerveFunctor _ _
      (SimplicialCategoryProduct.isLimit (B C) I.{u})).hom_ext
    rintro ⟨_ | _⟩
    · change SSet.ι₀ ≫ (𝟙 (Op C) ⊗ₘ intervalInclusion.{u}) ≫
          (coherentNerveProductIso (B C) I.{u}).hom ≫
          simplicialNerveFunctor.map (SimplicialCategoryProduct.π₁ _ _) =
        simplicialNerveFunctor.map _ ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₁ _ _)
      rw [coherentNerveProductIso_π₁, ← CategoryTheory.Functor.map_comp,
        SimplicialCategoryProduct.pair_π₁, CategoryTheory.Functor.map_id, tensorHom_fst,
        Category.comp_id]
      exact SSet.ι₀_fst _
    · change SSet.ι₀ ≫ (𝟙 (Op C) ⊗ₘ intervalInclusion.{u}) ≫
          (coherentNerveProductIso (B C) I.{u}).hom ≫
          simplicialNerveFunctor.map (SimplicialCategoryProduct.π₂ _ _) =
        simplicialNerveFunctor.map _ ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₂ _ _)
      rw [coherentNerveProductIso_π₂, ← CategoryTheory.Functor.map_comp,
        SimplicialCategoryProduct.pair_π₂, tensorHom_snd, ← Category.assoc, SSet.ι₀_snd]
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
          (Op C) ⟶ (Δ[1] : SSet.{u + 1})) ≫ intervalInclusion.{u} =
          SSet.const ((coherentNerveVertexEquiv I.{u}).symm ⟨ULift.up 0⟩) := by
        rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from (Op C)), Category.assoc,
          stdSimplex_const_comp_intervalInclusion, SSet.comp_const]
      rw [hconst]
      exact const_coherentNerveVertex_eq_map_constInterval 0 (B C)
  rw [mateCylinder, reassoc_of% hpair, ← CategoryTheory.Functor.map_comp]
  congr 1

private theorem ι₁_comp_mateCylinder :
    SSet.ι₁ ≫ mateCylinder q cof m hm_enr = 𝟙 (Op C) := by
  have hpair : SSet.ι₁ ≫ (𝟙 (Op C) ⊗ₘ intervalInclusion.{u}) ≫
      (coherentNerveProductIso (B C) I.{u}).hom =
      simplicialNerveFunctor.map (SimplicialCategoryProduct.pair (𝟙 (B C)) (constInterval 1 (B C))) := by
    let : PreservesLimits simplicialNerveFunctor.{u + 1} :=
      coherentRealizationAdjunction.rightAdjoint_preservesLimits
    apply (mapIsLimitOfPreservesOfIsLimit simplicialNerveFunctor _ _
      (SimplicialCategoryProduct.isLimit (B C) I.{u})).hom_ext
    rintro ⟨_ | _⟩
    · change SSet.ι₁ ≫ (𝟙 (Op C) ⊗ₘ intervalInclusion.{u}) ≫
          (coherentNerveProductIso (B C) I.{u}).hom ≫
          simplicialNerveFunctor.map (SimplicialCategoryProduct.π₁ _ _) =
        simplicialNerveFunctor.map _ ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₁ _ _)
      rw [coherentNerveProductIso_π₁, ← CategoryTheory.Functor.map_comp,
        SimplicialCategoryProduct.pair_π₁, CategoryTheory.Functor.map_id, tensorHom_fst,
        Category.comp_id]
      exact SSet.ι₁_fst _
    · change SSet.ι₁ ≫ (𝟙 (Op C) ⊗ₘ intervalInclusion.{u}) ≫
          (coherentNerveProductIso (B C) I.{u}).hom ≫
          simplicialNerveFunctor.map (SimplicialCategoryProduct.π₂ _ _) =
        simplicialNerveFunctor.map _ ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₂ _ _)
      rw [coherentNerveProductIso_π₂, ← CategoryTheory.Functor.map_comp,
        SimplicialCategoryProduct.pair_π₂, tensorHom_snd, ← Category.assoc, SSet.ι₁_snd]
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
          (Op C) ⟶ (Δ[1] : SSet.{u + 1})) ≫ intervalInclusion.{u} =
          SSet.const ((coherentNerveVertexEquiv I.{u}).symm ⟨ULift.up 1⟩) := by
        rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from (Op C)), Category.assoc,
          stdSimplex_const_comp_intervalInclusion, SSet.comp_const]
      rw [hconst]
      exact const_coherentNerveVertex_eq_map_constInterval 1 (B C)
  rw [mateCylinder, reassoc_of% hpair, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_id]
  congr 1

/-- The simplicial homotopy `β : V ⟶ 𝟙 Op` induced by `m`. -/
private def mateHomotopy :
    SSet.Homotopy (bifibrantRightNerveMap q cof) (𝟙 (Op C)) :=
  simplicialHomotopyOfCylinder (mateCylinder q cof m hm_enr)
    (ι₀_comp_mateCylinder q cof m hm_enr) (ι₁_comp_mateCylinder q cof m hm_enr)

private theorem eId_comp_eHomWhiskerLeft {α : Type (u + 1)} [EnrichedCategory SSet.{u + 1} α]
    (X Y : α) (f : ForgetEnrichment.of SSet.{u + 1} X ⟶ ForgetEnrichment.of SSet.{u + 1} Y) :
    eId SSet.{u + 1} X ≫ eHomWhiskerLeft SSet.{u + 1} (ForgetEnrichment.of SSet.{u + 1} X) f =
      ForgetEnrichment.homTo SSet.{u + 1} f := by
  let h : 𝟙_ SSet.{u + 1} ⟶ (X ⟶[SSet.{u + 1}] Y) := ForgetEnrichment.homTo SSet.{u + 1} f
  change eId SSet.{u + 1} X ≫ (ρ_ (X ⟶[SSet.{u + 1}] X)).inv ≫
      ((X ⟶[SSet.{u + 1}] X) ◁ h) ≫ eComp SSet.{u + 1} X X Y = h
  rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc, ← tensorHom_def_assoc]
  have h1 := e_id_comp SSet.{u + 1} X Y
  have h2 := congrArg (h ≫ ·) h1
  rw [Category.comp_id, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
    ← tensorHom_def'_assoc, unitors_inv_equal] at h2
  exact h2

private theorem map_eqToHom_comp_eqToHom {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {x x' y' y : A} (hx : x = x') (f : x' ⟶ y') (hy : y' = y) :
    F.map (eqToHom hx ≫ f ≫ eqToHom hy) =
      eqToHom (congrArg F.obj hx) ≫ F.map f ≫ eqToHom (congrArg F.obj hy) := by
  subst hx; subst hy; simp

private theorem mateHomotopy_edge (x : (Op C) _⦋0⦌) :
    (Edge.ofSimplicialObjectHomotopy
      (mateHomotopy q cof m hm_enr).toSimplicialObjectHomotopy x).edge =
      SimplicialCategoryProduct.pair (constObj (coherentNerveVertexEquiv (B C) x)) (𝟙 I.{u}) ≫
        mateCylinderFunctor q cof m hm_enr := by
  let X := coherentNerveVertexEquiv (B C) x
  have hedge : SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy
      (mateHomotopy q cof m hm_enr).toSimplicialObjectHomotopy x).edge =
      lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ mateCylinder q cof m hm_enr :=
    HigherToposTheory.simplicialHomotopy_component_yoneda (mateHomotopy q cof m hm_enr) x
  have hcomp : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      (𝟙 (Op C) ⊗ₘ intervalInclusion.{u}) ≫ (coherentNerveProductIso (B C) I.{u}).hom =
      intervalInclusion.{u} ≫
        simplicialNerveFunctor.map (SimplicialCategoryProduct.pair (constObj X) (𝟙 I.{u})) := by
    let : PreservesLimits simplicialNerveFunctor.{u + 1} :=
      coherentRealizationAdjunction.rightAdjoint_preservesLimits
    apply (mapIsLimitOfPreservesOfIsLimit simplicialNerveFunctor _ _
      (SimplicialCategoryProduct.isLimit (B C) I.{u})).hom_ext
    rintro ⟨_ | _⟩
    · change lift (SSet.const x) (𝟙 Δ[1]) ≫ (𝟙 (Op C) ⊗ₘ intervalInclusion.{u}) ≫
          (coherentNerveProductIso (B C) I.{u}).hom ≫
          simplicialNerveFunctor.map (SimplicialCategoryProduct.π₁ _ _) =
        intervalInclusion.{u} ≫ simplicialNerveFunctor.map _ ≫
          simplicialNerveFunctor.map (SimplicialCategoryProduct.π₁ _ _)
      rw [coherentNerveProductIso_π₁, ← Functor.map_comp, SimplicialCategoryProduct.pair_π₁,
        tensorHom_fst, Category.comp_id, lift_fst]
      apply SSet.yonedaEquiv.injective
      have hrhs : SSet.yonedaEquiv (intervalInclusion.{u} ≫
          simplicialNerveFunctor.map (constObj (D := I.{u}) X)) = constObj X := by
        rw [SSet.yonedaEquiv_comp]
        erw [Equiv.apply_symm_apply (SSet.yonedaEquiv (X := simplicialNerveFunctor.obj I.{u}))]
        exact Category.id_comp (f := constObj (D := I.{u}) X)
      rw [hrhs]
      have hpt : (SSet.const x : (Δ[1] : SSet.{u + 1}) ⟶ Op C) =
          stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm x := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      rw [hpt, SSet.yonedaEquiv_comp]
      change cosimplicialThickening.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ x = constObj X
      let pt0 : cosimplicialThickening.{u + 1}.obj ⦋0⦌ := ⟨ULift.up (0 : Fin 1)⟩
      have hterm : cosimplicialThickening.{u + 1}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) =
          constObj (D := I.{u}) pt0 := by
        refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) fun a b ↦ ?_
        have : Quiver.IsThin (SimplicialThickening.Path (ULift.up.{u + 1} (0 : Fin 1))
            (ULift.up.{u + 1} (0 : Fin 1))) := inferInstance
        have : Subsingleton (SimplicialThickening.Path (ULift.up.{u + 1} (0 : Fin 1))
            (ULift.up.{u + 1} (0 : Fin 1))) :=
          SimplicialThickening.Path.subsingleton_of_forall_not_lt (fun _ h h' ↦ lt_asymm h h')
        apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro t
        exact nerve.ext_of_isThin
          (C := SimplicialThickening.Path (ULift.up.{u + 1} (0 : Fin 1))
            (ULift.up.{u + 1} (0 : Fin 1)))
          (funext fun _ ↦ Subsingleton.elim
            (α := SimplicialThickening.Path (ULift.up.{u + 1} (0 : Fin 1))
              (ULift.up.{u + 1} (0 : Fin 1))) _ _)
      rw [hterm]
      erw [constObj_comp]
      congr 1
      exact (coherentNerveVertexEquiv_eval x).symm
    · change lift (SSet.const x) (𝟙 Δ[1]) ≫ (𝟙 (Op C) ⊗ₘ intervalInclusion.{u}) ≫
          (coherentNerveProductIso (B C) I.{u}).hom ≫
          simplicialNerveFunctor.map (SimplicialCategoryProduct.π₂ _ _) =
        intervalInclusion.{u} ≫ simplicialNerveFunctor.map _ ≫
          simplicialNerveFunctor.map (SimplicialCategoryProduct.π₂ _ _)
      rw [coherentNerveProductIso_π₂, ← CategoryTheory.Functor.map_comp,
        SimplicialCategoryProduct.pair_π₂, CategoryTheory.Functor.map_id, Category.comp_id,
        tensorHom_snd, lift_snd_assoc, Category.id_comp]
  have h1 := congrArg SSet.yonedaEquiv hedge
  rw [Equiv.apply_symm_apply, mateCylinder, reassoc_of% hcomp,
    ← CategoryTheory.Functor.map_comp] at h1
  rw [SSet.yonedaEquiv_comp] at h1
  erw [Equiv.apply_symm_apply (SSet.yonedaEquiv (X := simplicialNerveFunctor.obj I.{u}))] at h1
  exact h1.trans (Category.id_comp
    (f := SimplicialCategoryProduct.pair (constObj X) (𝟙 I.{u}) ≫
      mateCylinderFunctor q cof m hm_enr))

private theorem mateCylinder_pair_map_01 (X : B C) :
    ((SimplicialCategoryProduct.pair (constObj X) (𝟙 I.{u}) ≫
      mateCylinderFunctor q cof m hm_enr).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) =
      toUnit _ ≫ uliftPoint (m.app X.down.obj) := by
  have h1 : eId SSet.{u + 1} X ≫ (G_B q cof).map X X =
      eId SSet.{u + 1} ((G_B q cof).obj X) :=
    (G_B q cof).map_id X
  have h2 : eId SSet.{u + 1} ((G_B q cof).obj X) ≫
      eHomWhiskerLeft SSet.{u + 1} (ForgetEnrichment.of SSet.{u + 1} ((G_B q cof).obj X))
        (m_B q cof m X) =
      uliftPoint (m.app X.down.obj) :=
    eId_comp_eHomWhiskerLeft (α := (B C).α) ((G_B q cof).obj X) X (m_B q cof m X)
  change lift (toUnit _ ≫ eId SSet.{u + 1} X) (𝟙 _) ≫ fst _ _ ≫
    (G_B q cof).map X X ≫
    eHomWhiskerLeft SSet.{u + 1} (ForgetEnrichment.of SSet.{u + 1} ((G_B q cof).obj X))
      (m_B q cof m X) = _
  rw [← Category.assoc, lift_fst, Category.assoc]
  exact congrArg (toUnit _ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans h2))

/-- At each vertex `x` (representing a bifibrant object `X`), `bifibrantNerveToLocalization` sends
the component of `mateHomotopy` at `x` to `(locQ C).map (m.app X)`. -/
private theorem bifibrantNerveToLocalization_map_mateHomotopy
    (hC : IsSimplicialModelCategory.{u} C) (x : (Op C) _⦋0⦌) :
    let e := Edge.ofSimplicialObjectHomotopy
      (mateHomotopy q cof m hm_enr).toSimplicialObjectHomotopy x
    (bifibrantNerveToLocalization hC).map (homMk e) =
      eqToHom (by
        rw [bifibrantNerveToLocalization_obj, bifibrantRightNerveMap_vertex]) ≫
        (locQ C).map (m.app (coherentNerveVertexEquiv (B C) x).down.obj) ≫
        eqToHom (bifibrantNerveToLocalization_obj hC x).symm := by
  intro e
  let X := coherentNerveVertexEquiv (B C) x
  have hyon : e.edge =
      SimplicialCategoryProduct.pair (constObj X) (𝟙 I.{u}) ≫
        mateCylinderFunctor q cof m hm_enr :=
    mateHomotopy_edge q cof m hm_enr x
  -- Now evaluate `bifibrantNerveToLocalization hC` on `homMk e`.
  have hntc₁ : (nerveToComponents (C := C)).obj
      (mk ((bifibrantRightNerveMap q cof).app (op ⦋0⦌) x)) =
      LeanFormalizations.Quasicategories.SimplicialComponents.of ((G_B q cof).obj X) := by
    rw [nerveToComponents_obj]
    exact congrArg LeanFormalizations.Quasicategories.SimplicialComponents.of
      (coherentNerveVertexEquiv_naturality (G_B q cof) x)
  have hnerve : (nerveToComponents (C := C)).map (homMk e) =
      eqToHom hntc₁ ≫
      LeanFormalizations.Quasicategories.SimplicialComponents.homMk
        (ULift.up ((eHomEquiv SSet.{u} (m.app X.down.obj)).app (op ⦋0⦌) PUnit.unit)) ≫
      eqToHom (nerveToComponents_obj x).symm := by
    change (nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u + 1} (B C))).map
        (homMk e) = _
    erw [nerveHomotopyCategoryToComponents_map]
    dsimp only [simplicialNerveHom]
    erw [map_eqToHom_comp_eqToHom]
    have hF : ∀ (F₁ F₂ : (SimplicialNerve (ForgetEnrichment SSet.{u + 1} (B C))) _⦋1⦌)
        (_ : F₁ = F₂)
        {a b}
        (ha : a = LeanFormalizations.Quasicategories.SimplicialComponents.of (F₁.obj ⟨⟨0⟩⟩))
        (hb : LeanFormalizations.Quasicategories.SimplicialComponents.of (F₁.obj ⟨⟨1⟩⟩) = b)
        (ha' : a = LeanFormalizations.Quasicategories.SimplicialComponents.of (F₂.obj ⟨⟨0⟩⟩))
        (hb' : LeanFormalizations.Quasicategories.SimplicialComponents.of (F₂.obj ⟨⟨1⟩⟩) = b),
        eqToHom ha ≫ (simplicialHomClassFunctor (ForgetEnrichment SSet.{u + 1} (B C))).map
          (simplicialNerveEdgeHom F₁) ≫ eqToHom hb =
        eqToHom ha' ≫ (simplicialHomClassFunctor (ForgetEnrichment SSet.{u + 1} (B C))).map
          (simplicialNerveEdgeHom F₂) ≫ eqToHom hb' := by
      rintro F _ rfl _ _ _ _ _ _; rfl
    refine (hF e.edge _ hyon _ _ hntc₁ (nerveToComponents_obj x).symm).trans ?_
    congr 2
    change LeanFormalizations.Quasicategories.SimplicialComponents.homMk
        ((eHomEquiv SSet.{u + 1} (simplicialNerveEdgeHom
          (C := ForgetEnrichment SSet.{u + 1} (B C))
          (SimplicialCategoryProduct.pair (constObj X) (𝟙 I.{u}) ≫
            mateCylinderFunctor q cof m hm_enr))).app (op ⦋0⦌) PUnit.unit) = _
    congr 1
    erw [eHomEquiv_thickeningFunctorHom]
    rw [mateCylinder_pair_map_01 q cof m hm_enr X]
    rfl
  unfold bifibrantNerveToLocalization
  dsimp only [Functor.comp_map]
  rw [hnerve, map_eqToHom_comp_eqToHom, map_eqToHom_comp_eqToHom]
  have hmap := bifibrantComponentsToLocalization_map (tensors hC)
    (ObjectProperty.homMk (X := ((G_B q cof).obj X).down) (Y := X.down) (m.app X.down.obj))
  change _ ≫ (bifibrantComponentsToLocalization (tensors hC)).map
      ((toBifibrantComponents.{u, u + 1, u, 0} C).map
        (ObjectProperty.homMk (X := ((G_B q cof).obj X).down) (Y := X.down) (m.app X.down.obj))) ≫
      _ = _
  rw [hmap]
  rfl

end SimplicialHomotopy

/-! ### Composing two simplicial homotopies into a quasicategory -/

private theorem exists_comp_homotopy {A D : SSet.{u}} [D.Quasicategory]
    {f g k : A ⟶ D} (α : SSet.Homotopy f g) (β : SSet.Homotopy g k) :
    ∃ γ : SSet.Homotopy f k, ∀ x : A _⦋0⦌,
      homMk (Edge.ofSimplicialObjectHomotopy γ.toSimplicialObjectHomotopy x) =
        homMk (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy x) ≫
          homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy x) := by
  have : InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
  obtain ⟨T, -, hT₂, hT₀⟩ := Fibrations.exists_prism_lift (terminal.from D)
    (terminal.from (A ⊗ (Δ[2] : SSet.{u}))) α.h β.h (α.h₁.trans β.h₀.symm)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  let M : A ⊗ (Δ[1] : SSet.{u}) ⟶ D := (A ◁ stdSimplex.δ (1 : Fin 3)) ≫ T
  have hM₀ : SSet.ι₀ ≫ M = f := by
    have h : SSet.ι₀ ≫ (A ◁ stdSimplex.δ (1 : Fin 3)) = SSet.ι₀ ≫ (A ◁ stdSimplex.δ (2 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, whiskerLeft_snd, SSet.ι₀_snd_assoc, SSet.const_comp]
        exact congrArg SSet.const (stdSimplex.obj₀Equiv.injective (by decide))
    rw [← Category.assoc, h, Category.assoc, hT₂, α.h₀]
  have hM₁ : SSet.ι₁ ≫ M = k := by
    have h : SSet.ι₁ ≫ (A ◁ stdSimplex.δ (1 : Fin 3)) = SSet.ι₁ ≫ (A ◁ stdSimplex.δ (0 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, whiskerLeft_snd, SSet.ι₁_snd_assoc, SSet.const_comp]
        exact congrArg SSet.const (stdSimplex.obj₀Equiv.injective (by decide))
    rw [← Category.assoc, h, Category.assoc, hT₀, β.h₁]
  let γ : SSet.Homotopy f k := simplicialHomotopyOfCylinder M hM₀ hM₁
  refine ⟨γ, fun x ↦ ?_⟩
  let σ : D _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ T)
  have hσ₂ : D.δ 2 σ = (Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy x).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply,
      HigherToposTheory.simplicialHomotopy_component_yoneda]
    have h : stdSimplex.δ (2 : Fin 3) ≫ lift (SSet.const x) (𝟙 Δ[2]) =
        lift (SSet.const x) (𝟙 Δ[1]) ≫ (A ◁ stdSimplex.δ (2 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, hT₂]
  have hσ₀ : D.δ 0 σ = (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy x).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply,
      HigherToposTheory.simplicialHomotopy_component_yoneda]
    have h : stdSimplex.δ (0 : Fin 3) ≫ lift (SSet.const x) (𝟙 Δ[2]) =
        lift (SSet.const x) (𝟙 Δ[1]) ≫ (A ◁ stdSimplex.δ (0 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc, hT₀]
  have hσ₁ : D.δ 1 σ = (Edge.ofSimplicialObjectHomotopy γ.toSimplicialObjectHomotopy x).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply,
      HigherToposTheory.simplicialHomotopy_component_yoneda]
    have h : stdSimplex.δ (1 : Fin 3) ≫ lift (SSet.const x) (𝟙 Δ[2]) =
        lift (SSet.const x) (𝟙 Δ[1]) ≫ (A ◁ stdSimplex.δ (1 : Fin 3)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, h, Category.assoc]
    rfl
  exact (SSet.HomotopyCategory.homMk_comp_homMk ⟨σ, hσ₂, hσ₀, hσ₁⟩).symm

/-! ### Equivalence `bifibrantNerveToLocalization` and main localization theorem -/

private theorem essSurj_bifibrantNerveToLocalization (hC : IsSimplicialModelCategory.{u} C)
    (cof : ∀ X : C, IsCofibrant X) :
    (bifibrantNerveToLocalization hC).EssSurj := by
  refine ⟨fun Z ↦ ?_⟩
  let X := (locQ C).objPreimage Z
  let R := FibrantObject.HoCat.resolutionObj X
  let i : X ⟶ R := FibrantObject.HoCat.iResolutionObj X
  have hi : IsIso ((locQ C).map i) :=
    Localization.inverts (locQ C) (weakEquivalences C) i ((weakEquivalence_iff i).mp inferInstance)
  let Rb : B C := ULift.up ⟨R, cof R, inferInstanceAs (IsFibrant (FibrantObject.HoCat.resolutionObj X))⟩
  refine ⟨mk ((coherentNerveVertexEquiv (B C)).symm Rb), ⟨?_⟩⟩
  rw [bifibrantNerveToLocalization_obj]
  refine eqToIso (congrArg (fun b : B C ↦ (locQ C).obj b.down.obj) (Equiv.apply_symm_apply _ Rb)) ≪≫
    (asIso ((locQ C).map i)).symm ≪≫ (locQ C).objObjPreimageIso Z

private theorem isEquivalence_bifibrantNerveToLocalization (hC : IsSimplicialModelCategory.{u} C)
    (cof : ∀ X : C, IsCofibrant X) :
    (bifibrantNerveToLocalization hC).IsEquivalence :=
  letI := essSurj_bifibrantNerveToLocalization hC cof
  {}

section MainTheorem

variable {F : C ⥤ C} {G : EnrichedFunctor SSet.{u} C C}
  {adj : F ⊣ enrichedUnderlying G} (q : IsQuillenAdjunction adj)
  (cof : ∀ X : C, IsCofibrant X) (hC : IsSimplicialModelCategory.{u} C)
  (η : 𝟭 C ⟶ F) (m : enrichedUnderlying G ⟶ 𝟭 C)
  (hm_unit : ∀ X : C, adj.unit.app X ≫ m.app (F.obj X) = η.app X)
  (hm_enr : ∀ X Y : C, G.map X Y ≫ eHomWhiskerLeft SSet.{u} (G.obj X) (m.app Y) =
    eHomWhiskerRight SSet.{u} (m.app X) Y)
  (hL : ∀ X : C, IsFibrant X → WeakEquivalence (F.map (η.app X)))
  (hR : ∀ X : C, IsFibrant X → WeakEquivalence (η.app (F.obj X)))

/-- `bifibrantNerveToLocalization` intertwines `mapHomotopyCategory V` with `q.rightDerived`. -/
private def rightDerivedNatIso :
    mapHomotopyCategory (bifibrantRightNerveMap q cof) ⋙ bifibrantNerveToLocalization hC ≅
      bifibrantNerveToLocalization hC ⋙ q.rightDerived :=
  NatIso.ofComponents
    (fun z ↦ by
      induction z using SSet.HomotopyCategory.rec with
      | mk x =>
        let X := (coherentNerveVertexEquiv (B C) x).down.obj
        have : IsFibrant X := (coherentNerveVertexEquiv (B C) x).down.property.2
        exact eqToIso (by
            change (bifibrantNerveToLocalization hC).obj
              (mk ((bifibrantRightNerveMap q cof).app (op ⦋0⦌) x)) = (locQ C).obj (G.obj X)
            rw [bifibrantNerveToLocalization_obj, bifibrantRightNerveMap_vertex]) ≪≫
          asIso (q.rightComparison.app X) ≪≫
          q.rightDerived.mapIso (eqToIso (bifibrantNerveToLocalization_obj hC x).symm))
    (fun {z₁ z₂} f ↦ by
      induction z₁ using SSet.HomotopyCategory.rec with
      | mk x₁ =>
        induction z₂ using SSet.HomotopyCategory.rec with
        | mk x₂ =>
          have : (Op C).Quasicategory := quasicategory_bifibrantNerve hC
          obtain ⟨e₀, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
          let e : Edge x₁ x₂ := e₀
          let s : (SimplicialNerve (ForgetEnrichment SSet.{u + 1} (B C))) _⦋1⦌ := e.edge
          let A : B C := s.obj ⟨⟨0⟩⟩
          let B₀ : B C := s.obj ⟨⟨1⟩⟩
          have hA : coherentNerveVertexEquiv (B C) x₁ = A := by
            rw [← e.src_eq]; exact coherentNerveVertexEquiv_eval _
          have hB₀ : coherentNerveVertexEquiv (B C) x₂ = B₀ := by
            rw [← e.tgt_eq]; exact coherentNerveVertexEquiv_eval _
          have hobj₁ : (bifibrantNerveToLocalization hC).obj (mk x₁) = (locQ C).obj A.down.obj := by
            rw [bifibrantNerveToLocalization_obj, hA]
          have hobj₂ : (bifibrantNerveToLocalization hC).obj (mk x₂) = (locQ C).obj B₀.down.obj := by
            rw [bifibrantNerveToLocalization_obj, hB₀]
          have hVobj₁ : (bifibrantNerveToLocalization hC).obj
              (mk ((bifibrantRightNerveMap q cof).app (op ⦋0⦌) x₁)) =
              (locQ C).obj (G.obj A.down.obj) := by
            rw [bifibrantNerveToLocalization_obj, bifibrantRightNerveMap_vertex, hA]
          have hVobj₂ : (bifibrantNerveToLocalization hC).obj
              (mk ((bifibrantRightNerveMap q cof).app (op ⦋0⦌) x₂)) =
              (locQ C).obj (G.obj B₀.down.obj) := by
            rw [bifibrantNerveToLocalization_obj, bifibrantRightNerveMap_vertex, hB₀]
          let u : (A.down.obj ⟶[SSet.{u}] B₀.down.obj) _⦋0⦌ :=
            ((eHomEquiv SSet.{u + 1} (simplicialNerveEdgeHom s)).app (op ⦋0⦌) PUnit.unit).down
          let g : A.down.obj ⟶ B₀.down.obj :=
            (eHomEquiv SSet.{u}).symm ((A.down.obj ⟶[SSet.{u}] B₀.down.obj).unitHomEquiv.symm u)
          have hu_eq : (eHomEquiv SSet.{u} g).app (op ⦋0⦌) PUnit.unit = u := by
            dsimp only [g]
            rw [Equiv.apply_symm_apply]
            exact Equiv.apply_symm_apply (A.down.obj ⟶[SSet.{u}] B₀.down.obj).unitHomEquiv u
          have hfg : (bifibrantNerveToLocalization hC).map (homMk e) =
              eqToHom hobj₁ ≫ (locQ C).map g ≫ eqToHom hobj₂.symm := by
            have hntc₁ : (nerveToComponents (C := C)).obj (mk x₁) =
                LeanFormalizations.Quasicategories.SimplicialComponents.of A := by
              rw [nerveToComponents_obj]; exact congrArg _ hA
            have hntc₂ : (nerveToComponents (C := C)).obj (mk x₂) =
                LeanFormalizations.Quasicategories.SimplicialComponents.of B₀ := by
              rw [nerveToComponents_obj]; exact congrArg _ hB₀
            have hnerve : (nerveToComponents (C := C)).map (homMk e) =
                eqToHom hntc₁ ≫
                LeanFormalizations.Quasicategories.SimplicialComponents.homMk
                  (ULift.up ((eHomEquiv SSet.{u} g).app (op ⦋0⦌) PUnit.unit)) ≫
                eqToHom hntc₂.symm := by
              change (nerveHomotopyCategoryToComponents
                (ForgetEnrichment SSet.{u + 1} (B C))).map (homMk e) = _
              erw [nerveHomotopyCategoryToComponents_map]
              dsimp only [simplicialNerveHom]
              erw [map_eqToHom_comp_eqToHom]
              change _ ≫ LeanFormalizations.Quasicategories.SimplicialComponents.homMk
                ((eHomEquiv SSet.{u + 1} (simplicialNerveEdgeHom s)).app (op ⦋0⦌) PUnit.unit) ≫ _ = _
              rw [hu_eq]
              rfl
            unfold bifibrantNerveToLocalization
            dsimp only [Functor.comp_map]
            rw [hnerve, map_eqToHom_comp_eqToHom, map_eqToHom_comp_eqToHom]
            have hmap := bifibrantComponentsToLocalization_map (tensors hC)
              (ObjectProperty.homMk (X := A.down) (Y := B₀.down) g)
            change _ ≫ (bifibrantComponentsToLocalization (tensors hC)).map
                ((toBifibrantComponents.{u, u + 1, u, 0} C).map
                  (ObjectProperty.homMk (X := A.down) (Y := B₀.down) g)) ≫ _ = _
            rw [hmap]
            rfl
          have hVfg : (bifibrantNerveToLocalization hC).map
              ((mapHomotopyCategory (bifibrantRightNerveMap q cof)).map (homMk e)) =
              eqToHom hVobj₁ ≫ (locQ C).map ((enrichedUnderlying G).map g) ≫ eqToHom hVobj₂.symm := by
            have hntcV₁ : (nerveToComponents (C := C)).obj
                (mk ((bifibrantRightNerveMap q cof).app (op ⦋0⦌) x₁)) =
                LeanFormalizations.Quasicategories.SimplicialComponents.of ((G_B q cof).obj A) := by
              rw [nerveToComponents_obj]
              exact congrArg LeanFormalizations.Quasicategories.SimplicialComponents.of
                ((coherentNerveVertexEquiv_naturality (G_B q cof) x₁).trans
                  (congrArg (G_B q cof).obj hA))
            have hntcV₂ : (nerveToComponents (C := C)).obj
                (mk ((bifibrantRightNerveMap q cof).app (op ⦋0⦌) x₂)) =
                LeanFormalizations.Quasicategories.SimplicialComponents.of ((G_B q cof).obj B₀) := by
              rw [nerveToComponents_obj]
              exact congrArg LeanFormalizations.Quasicategories.SimplicialComponents.of
                ((coherentNerveVertexEquiv_naturality (G_B q cof) x₂).trans
                  (congrArg (G_B q cof).obj hB₀))
            have hnerveV : (nerveToComponents (C := C)).map
                (homMk (e.map (bifibrantRightNerveMap q cof))) =
                eqToHom hntcV₁ ≫
                LeanFormalizations.Quasicategories.SimplicialComponents.homMk
                  (ULift.up ((eHomEquiv SSet.{u} ((enrichedUnderlying G).map g)).app
                    (op ⦋0⦌) PUnit.unit)) ≫
                eqToHom hntcV₂.symm := by
              change (nerveHomotopyCategoryToComponents
                (ForgetEnrichment SSet.{u + 1} (B C))).map
                  (homMk (e.map (bifibrantRightNerveMap q cof))) = _
              erw [nerveHomotopyCategoryToComponents_map]
              dsimp only [simplicialNerveHom]
              erw [map_eqToHom_comp_eqToHom]
              have hvalV : (eHomEquiv SSet.{u + 1} (simplicialNerveEdgeHom
                  (C := ForgetEnrichment SSet.{u + 1} (B C))
                  (e.map (bifibrantRightNerveMap q cof)).edge)).app (op ⦋0⦌) PUnit.unit =
                  ULift.up ((eHomEquiv SSet.{u} ((enrichedUnderlying G).map g)).app
                    (op ⦋0⦌) PUnit.unit) := by
                erw [eHomEquiv_thickeningFunctorHom]
                have hsu : ((s.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
                    (CategoryTheory.nerveEquiv.symm thickenedIntervalPath)) = ULift.up u := by
                  dsimp only [u]
                  erw [eHomEquiv_thickeningFunctorHom]
                  rfl
                change ((G_B q cof).map A B₀).app (op ⦋0⦌)
                  ((s.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
                    (CategoryTheory.nerveEquiv.symm thickenedIntervalPath)) = _
                rw [hsu]
                change ULift.up ((G.map A.down.obj B₀.down.obj).app (op ⦋0⦌) u) = _
                congr 1
                have hGg : eHomEquiv SSet.{u} ((enrichedUnderlying G).map g) =
                    eHomEquiv SSet.{u} g ≫ G.map A.down.obj B₀.down.obj :=
                  Equiv.apply_symm_apply (eHomEquiv SSet.{u}) _
                rw [hGg]
                change (G.map A.down.obj B₀.down.obj).app (op ⦋0⦌) u =
                  (G.map A.down.obj B₀.down.obj).app (op ⦋0⦌)
                    ((eHomEquiv SSet.{u} g).app (op ⦋0⦌) PUnit.unit)
                rw [hu_eq]
              change _ ≫ LeanFormalizations.Quasicategories.SimplicialComponents.homMk
                ((eHomEquiv SSet.{u + 1} (simplicialNerveEdgeHom
                  (C := ForgetEnrichment SSet.{u + 1} (B C))
                  (e.map (bifibrantRightNerveMap q cof)).edge)).app (op ⦋0⦌) PUnit.unit) ≫ _ = _
              rw [hvalV]
              rfl
            change (bifibrantNerveToLocalization hC).map
              (homMk (e.map (bifibrantRightNerveMap q cof))) = _
            unfold bifibrantNerveToLocalization
            dsimp only [Functor.comp_map]
            rw [hnerveV, map_eqToHom_comp_eqToHom, map_eqToHom_comp_eqToHom]
            have hmap := bifibrantComponentsToLocalization_map (tensors hC)
              (ObjectProperty.homMk (X := ((G_B q cof).obj A).down)
                (Y := ((G_B q cof).obj B₀).down) ((enrichedUnderlying G).map g))
            change _ ≫ (bifibrantComponentsToLocalization (tensors hC)).map
                ((toBifibrantComponents.{u, u + 1, u, 0} C).map
                  (ObjectProperty.homMk (X := ((G_B q cof).obj A).down)
                    (Y := ((G_B q cof).obj B₀).down) ((enrichedUnderlying G).map g))) ≫ _ = _
            rw [hmap]
            rfl
          have hrc_subst : ∀ {Z₁ Z₂ : C} (_ : Z₁ = Z₂)
              {a b : (weakEquivalences C).Localization}
              (h1 : a = (locQ C).obj (G.obj Z₁)) (h2 : b = (locQ C).obj Z₁)
              (h1' : a = (locQ C).obj (G.obj Z₂)) (h2' : b = (locQ C).obj Z₂),
              eqToHom h1 ≫ q.rightComparison.app Z₁ ≫ q.rightDerived.map (eqToHom h2.symm) =
              eqToHom h1' ≫ q.rightComparison.app Z₂ ≫ q.rightDerived.map (eqToHom h2'.symm) := by
            rintro Z₁ _ rfl _ _ _ _ _ _; rfl
          have hV₁' : (bifibrantNerveToLocalization hC).obj
              ((mapHomotopyCategory (bifibrantRightNerveMap q cof)).obj (mk x₁)) =
              (locQ C).obj (G.obj (coherentNerveVertexEquiv (B C) x₁).down.obj) := by
            change (bifibrantNerveToLocalization hC).obj
              (mk ((bifibrantRightNerveMap q cof).app (op ⦋0⦌) x₁)) = _
            rw [bifibrantNerveToLocalization_obj, bifibrantRightNerveMap_vertex]
          have hV₂' : (bifibrantNerveToLocalization hC).obj
              ((mapHomotopyCategory (bifibrantRightNerveMap q cof)).obj (mk x₂)) =
              (locQ C).obj (G.obj (coherentNerveVertexEquiv (B C) x₂).down.obj) := by
            change (bifibrantNerveToLocalization hC).obj
              (mk ((bifibrantRightNerveMap q cof).app (op ⦋0⦌) x₂)) = _
            rw [bifibrantNerveToLocalization_obj, bifibrantRightNerveMap_vertex]
          have hrc₁ := hrc_subst (congrArg (fun Z : B C ↦ Z.down.obj) hA)
            hV₁' (bifibrantNerveToLocalization_obj hC x₁) hVobj₁ hobj₁
          have hrc₂ := hrc_subst (congrArg (fun Z : B C ↦ Z.down.obj) hB₀)
            hV₂' (bifibrantNerveToLocalization_obj hC x₂) hVobj₂ hobj₂
          change (bifibrantNerveToLocalization hC).map
              ((mapHomotopyCategory (bifibrantRightNerveMap q cof)).map (homMk e)) ≫
              (eqToHom hV₂' ≫ q.rightComparison.app (coherentNerveVertexEquiv (B C) x₂).down.obj ≫
                q.rightDerived.map (eqToHom (bifibrantNerveToLocalization_obj hC x₂).symm)) =
            (eqToHom hV₁' ≫ q.rightComparison.app (coherentNerveVertexEquiv (B C) x₁).down.obj ≫
                q.rightDerived.map (eqToHom (bifibrantNerveToLocalization_obj hC x₁).symm)) ≫
              q.rightDerived.map ((bifibrantNerveToLocalization hC).map (homMk e))
          rw [hVfg, hfg, hrc₁, hrc₂]
          have hnat_eq : ∀ {A' B' : C} (f' : A' ⟶ B')
              {a₁ b₁ a₂ b₂ : (weakEquivalences C).Localization}
              (pV₁ : a₁ = (locQ C).obj (G.obj A')) (pV₂ : b₁ = (locQ C).obj (G.obj B'))
              (p₁ : a₂ = (locQ C).obj A') (p₂ : b₂ = (locQ C).obj B'),
              (eqToHom pV₁ ≫ (locQ C).map ((enrichedUnderlying G).map f') ≫ eqToHom pV₂.symm) ≫
                (eqToHom pV₂ ≫ q.rightComparison.app B' ≫ q.rightDerived.map (eqToHom p₂.symm)) =
              (eqToHom pV₁ ≫ q.rightComparison.app A' ≫ q.rightDerived.map (eqToHom p₁.symm)) ≫
                q.rightDerived.map (eqToHom p₁ ≫ (locQ C).map f' ≫ eqToHom p₂.symm) := by
            rintro A' B' f' _ _ _ _ rfl rfl rfl rfl
            simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp,
              Category.comp_id]
            erw [Category.comp_id, Category.comp_id]
            exact q.rightComparison.naturality f'
          exact hnat_eq g hVobj₁ hVobj₂ hobj₁ hobj₂)

/-- Naturality of a simplicial homotopy `𝟙 D ⟶ U ≫ V` in the homotopy category of `D`. -/
private theorem homotopy_naturality_homotopyCategory {D : SSet.{u}} [D.Quasicategory]
    {U V : D ⟶ D} (α : AdjunctionUnitTransformation U V)
    {X Y : D.HomotopyCategory} (f : X ⟶ Y) :
    f ≫ homMk (α.component (HomotopyCategory.objEquiv Y)) =
      homMk (α.component (HomotopyCategory.objEquiv X)) ≫
        (mapHomotopyCategory V).map ((mapHomotopyCategory U).map f) := by
  obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  let x₁ : D _⦋0⦌ := HomotopyCategory.objEquiv X
  let x₂ : D _⦋0⦌ := HomotopyCategory.objEquiv Y
  let s₀ : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ := SimplexCategory.mkHom ⟨![0, 0, 1], by decide⟩
  let s₁ : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ := SimplexCategory.mkHom ⟨![0, 1, 1], by decide⟩
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.yonedaEquiv.symm x₁ := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, e.src_eq]
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.yonedaEquiv.symm x₂ := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, e.tgt_eq]
  let diagEdge : D _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm e.edge) (𝟙 Δ[1]) ≫ α.h)
  let diag : Edge x₁ ((U ≫ V).app (op ⦋0⦌) x₂) :=
    Edge.mk diagEdge
      (by
        have h0 : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.yonedaEquiv.symm e.edge) (𝟙 Δ[1]) =
            SSet.yonedaEquiv.symm x₁ ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, lift_fst, Category.assoc, SSet.ι₀_fst, Category.comp_id, hsrc]
          · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, SSet.ι₀_snd,
              SSet.comp_const]
            apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; decide
        have h := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ D ↦ SSet.yonedaEquiv g)
          (show stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.yonedaEquiv.symm e.edge) (𝟙 Δ[1]) ≫ α.h =
              SSet.yonedaEquiv.symm x₁ by
            rw [← Category.assoc, h0, Category.assoc, α.h₀, Category.comp_id])
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h
        exact h)
      (by
        have h1 : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.yonedaEquiv.symm e.edge) (𝟙 Δ[1]) =
            SSet.yonedaEquiv.symm x₂ ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, lift_fst, Category.assoc, SSet.ι₁_fst, Category.comp_id, htgt]
          · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, SSet.ι₁_snd,
              SSet.comp_const]
            apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; decide
        have h := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ D ↦ SSet.yonedaEquiv g)
          (show stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.yonedaEquiv.symm e.edge) (𝟙 Δ[1]) ≫ α.h =
              SSet.yonedaEquiv.symm ((U ≫ V).app (op ⦋0⦌) x₂) by
            rw [← Category.assoc, h1, Category.assoc, α.h₁, SSet.yonedaEquiv_symm_comp])
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h
        exact h)
  let σ₁ : D _⦋2⦌ :=
    SSet.yonedaEquiv (lift (stdSimplex.map s₁ ≫ SSet.yonedaEquiv.symm e.edge)
      (stdSimplex.map s₀) ≫ α.h)
  have hσ₁2 : D.δ 2 σ₁ = e.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply, ← Category.assoc]
    have h : stdSimplex.δ (2 : Fin 3) ≫
        lift (stdSimplex.map s₁ ≫ SSet.yonedaEquiv.symm e.edge) (stdSimplex.map s₀) =
        SSet.yonedaEquiv.symm e.edge ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.assoc, SSet.ι₀_fst, Category.comp_id,
          ← Category.assoc]
        have hs : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.map s₁ = 𝟙 (Δ[1] : SSet.{u}) := by
          change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map s₁ = _
          rw [← CategoryTheory.Functor.map_comp,
            show SimplexCategory.δ (2 : Fin 3) ≫ s₁ = 𝟙 _ by ext i; fin_cases i <;> rfl,
            CategoryTheory.Functor.map_id]
        rw [hs, Category.id_comp]
      · rw [Category.assoc, lift_snd, Category.assoc, SSet.ι₀_snd, SSet.comp_const]
        have hs : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.map s₀ =
            stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
          change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map s₀ = _
          rw [← CategoryTheory.Functor.map_comp]
          congr 1; ext i; fin_cases i <;> rfl
        rw [hs]; apply SSet.yonedaEquiv.injective; rfl
    rw [h, Category.assoc, α.h₀, Category.comp_id]
  have hσ₁0 : D.δ 0 σ₁ = (α.component x₂).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply,
      AdjunctionUnitTransformation.component_yoneda, ← Category.assoc]
    have h : stdSimplex.δ (0 : Fin 3) ≫
        lift (stdSimplex.map s₁ ≫ SSet.yonedaEquiv.symm e.edge) (stdSimplex.map s₀) =
        lift (SSet.const x₂) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc]
        have hs : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map s₁ =
            stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ stdSimplex.δ (0 : Fin 2) := by
          change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map s₁ =
            stdSimplex.map _ ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
          congr 1; ext i; fin_cases i <;> rfl
        rw [hs, Category.assoc, htgt, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      · rw [Category.assoc, lift_snd, lift_snd]
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map s₀ = _
        rw [← CategoryTheory.Functor.map_comp,
          show SimplexCategory.δ (0 : Fin 3) ≫ s₀ = 𝟙 _ by ext i; fin_cases i <;> rfl,
          CategoryTheory.Functor.map_id]
    rw [h]
  have hσ₁1 : D.δ 1 σ₁ = diag.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
    change stdSimplex.δ (1 : Fin 3) ≫ _ = SSet.yonedaEquiv.symm diagEdge
    rw [Equiv.symm_apply_apply, ← Category.assoc]
    have h : stdSimplex.δ (1 : Fin 3) ≫
        lift (stdSimplex.map s₁ ≫ SSet.yonedaEquiv.symm e.edge) (stdSimplex.map s₀) =
        lift (SSet.yonedaEquiv.symm e.edge) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc]
        have hs : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.map s₁ = 𝟙 (Δ[1] : SSet.{u}) := by
          change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map s₁ = _
          rw [← CategoryTheory.Functor.map_comp,
            show SimplexCategory.δ (1 : Fin 3) ≫ s₁ = 𝟙 _ by ext i; fin_cases i <;> rfl,
            CategoryTheory.Functor.map_id]
        rw [hs, Category.id_comp]
      · rw [Category.assoc, lift_snd, lift_snd]
        change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map s₀ = _
        rw [← CategoryTheory.Functor.map_comp,
          show SimplexCategory.δ (1 : Fin 3) ≫ s₀ = 𝟙 _ by ext i; fin_cases i <;> rfl,
          CategoryTheory.Functor.map_id]
    rw [h]
  let σ₂ : D _⦋2⦌ :=
    SSet.yonedaEquiv (lift (stdSimplex.map s₀ ≫ SSet.yonedaEquiv.symm e.edge)
      (stdSimplex.map s₁) ≫ α.h)
  have hσ₂2 : D.δ 2 σ₂ = (α.component x₁).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply,
      AdjunctionUnitTransformation.component_yoneda, ← Category.assoc]
    have h : stdSimplex.δ (2 : Fin 3) ≫
        lift (stdSimplex.map s₀ ≫ SSet.yonedaEquiv.symm e.edge) (stdSimplex.map s₁) =
        lift (SSet.const x₁) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc]
        have hs : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.map s₀ =
            stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ stdSimplex.δ (1 : Fin 2) := by
          change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map s₀ =
            stdSimplex.map _ ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
          congr 1; ext i; fin_cases i <;> rfl
        rw [hs, Category.assoc, hsrc, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      · rw [Category.assoc, lift_snd, lift_snd]
        change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map s₁ = _
        rw [← CategoryTheory.Functor.map_comp,
          show SimplexCategory.δ (2 : Fin 3) ≫ s₁ = 𝟙 _ by ext i; fin_cases i <;> rfl,
          CategoryTheory.Functor.map_id]
    rw [h]
  have hσ₂0 : D.δ 0 σ₂ = (e.map (U ≫ V)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply, ← Category.assoc]
    have h : stdSimplex.δ (0 : Fin 3) ≫
        lift (stdSimplex.map s₀ ≫ SSet.yonedaEquiv.symm e.edge) (stdSimplex.map s₁) =
        SSet.yonedaEquiv.symm e.edge ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.assoc, SSet.ι₁_fst, Category.comp_id,
          ← Category.assoc]
        have hs : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map s₀ = 𝟙 (Δ[1] : SSet.{u}) := by
          change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map s₀ = _
          rw [← CategoryTheory.Functor.map_comp,
            show SimplexCategory.δ (0 : Fin 3) ≫ s₀ = 𝟙 _ by ext i; fin_cases i <;> rfl,
            CategoryTheory.Functor.map_id]
        rw [hs, Category.id_comp]
      · rw [Category.assoc, lift_snd, Category.assoc, SSet.ι₁_snd, SSet.comp_const]
        have hs : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map s₁ =
            stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) := by
          change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map s₁ = _
          rw [← CategoryTheory.Functor.map_comp]
          congr 1; ext i; fin_cases i <;> rfl
        rw [hs]; apply SSet.yonedaEquiv.injective; rfl
    rw [h, Category.assoc, α.h₁, SSet.yonedaEquiv_symm_comp]
    rfl
  have hσ₂1 : D.δ 1 σ₂ = diag.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
    change stdSimplex.δ (1 : Fin 3) ≫ _ = SSet.yonedaEquiv.symm diagEdge
    rw [Equiv.symm_apply_apply, ← Category.assoc]
    have h : stdSimplex.δ (1 : Fin 3) ≫
        lift (stdSimplex.map s₀ ≫ SSet.yonedaEquiv.symm e.edge) (stdSimplex.map s₁) =
        lift (SSet.yonedaEquiv.symm e.edge) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc]
        have hs : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.map s₀ = 𝟙 (Δ[1] : SSet.{u}) := by
          change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map s₀ = _
          rw [← CategoryTheory.Functor.map_comp,
            show SimplexCategory.δ (1 : Fin 3) ≫ s₀ = 𝟙 _ by ext i; fin_cases i <;> rfl,
            CategoryTheory.Functor.map_id]
        rw [hs, Category.id_comp]
      · rw [Category.assoc, lift_snd, lift_snd]
        change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map s₁ = _
        rw [← CategoryTheory.Functor.map_comp,
          show SimplexCategory.δ (1 : Fin 3) ≫ s₁ = 𝟙 _ by ext i; fin_cases i <;> rfl,
          CategoryTheory.Functor.map_id]
    rw [h]
  have h1 : homMk e ≫ homMk (α.component x₂) = homMk diag :=
    SSet.HomotopyCategory.homMk_comp_homMk (X := D) ⟨σ₁, hσ₁2, hσ₁0, hσ₁1⟩
  have h2 : homMk (α.component x₁) ≫ homMk (e.map (U ≫ V)) = homMk diag :=
    SSet.HomotopyCategory.homMk_comp_homMk (X := D) ⟨σ₂, hσ₂2, hσ₂0, hσ₂1⟩
  exact h1.trans h2.symm

/-- An ∞-adjunction unit induces an adjunction on homotopy categories with the same unit. -/
private def homotopyAdjunctionOfIsUnit {D : SSet.{u}} [D.Quasicategory] {U V : D ⟶ D}
    (α : AdjunctionUnitTransformation U V) (hα : α.IsUnit) :
    mapHomotopyCategory U ⊣ mapHomotopyCategory V :=
  let homEquiv (X Y : D.HomotopyCategory) :
      ((mapHomotopyCategory U).obj X ⟶ Y) ≃ (X ⟶ (mapHomotopyCategory V).obj Y) :=
    Equiv.ofBijective
      (fun φ ↦ homMk (α.component (HomotopyCategory.objEquiv X)) ≫ (mapHomotopyCategory V).map φ)
      (α.bijective_component_comp hα (HomotopyCategory.objEquiv X) (HomotopyCategory.objEquiv Y))
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := fun {X' X Y} f g ↦ (homEquiv X' Y).injective (by
        dsimp only [homEquiv]
        rw [Equiv.apply_symm_apply]
        symm
        change homMk (α.component (HomotopyCategory.objEquiv X')) ≫
          (mapHomotopyCategory V).map ((mapHomotopyCategory U).map f ≫ (homEquiv X Y).symm g) =
          f ≫ g
        rw [CategoryTheory.Functor.map_comp]
        erw [← Category.assoc, ← homotopy_naturality_homotopyCategory α f, Category.assoc]
        exact congrArg (f ≫ ·) (Equiv.apply_symm_apply (homEquiv X Y) g))
      homEquiv_naturality_right := fun {X Y Y'} f g ↦ by
        change homMk (α.component (HomotopyCategory.objEquiv X)) ≫
          (mapHomotopyCategory V).map (f ≫ g) =
          (homMk (α.component (HomotopyCategory.objEquiv X)) ≫
            (mapHomotopyCategory V).map f) ≫ (mapHomotopyCategory V).map g
        erw [CategoryTheory.Functor.map_comp, ← Category.assoc] }

private theorem homotopyAdjunctionOfIsUnit_unit_app {D : SSet.{u}} [D.Quasicategory] {U V : D ⟶ D}
    (α : AdjunctionUnitTransformation U V) (hα : α.IsUnit) (x : D _⦋0⦌) :
    (homotopyAdjunctionOfIsUnit α hα).unit.app (mk x) = homMk (α.component x) := by
  change homMk (α.component x) ≫
    (mapHomotopyCategory V).map (𝟙 ((mapHomotopyCategory U).obj (mk x))) = homMk (α.component x)
  rw [CategoryTheory.Functor.map_id]
  erw [Category.comp_id]

private noncomputable def derivedLeftIso {A B : Type*} [Category* A] [Category* B]
    (eΦ : A ≌ B) {L₁ R₁ : A ⥤ A} {L₂ R₂ : B ⥤ B}
    (adjHo : L₁ ⊣ R₁) (adjD : L₂ ⊣ R₂) (γR : R₁ ⋙ eΦ.functor ≅ eΦ.functor ⋙ R₂) :
    L₁ ⋙ eΦ.functor ≅ eΦ.functor ⋙ L₂ :=
  let adj₁ : (eΦ.inverse ⋙ L₁) ⋙ eΦ.functor ⊣ R₂ :=
    ((eΦ.symm.toAdjunction.comp adjHo).comp eΦ.toAdjunction).ofNatIsoRight
      (Functor.isoWhiskerLeft eΦ.inverse γR ≪≫
        (Functor.associator eΦ.inverse eΦ.functor R₂).symm ≪≫
        Functor.isoWhiskerRight eΦ.counitIso R₂ ≪≫
        Functor.leftUnitor R₂)
  let γL₀ : (eΦ.inverse ⋙ L₁) ⋙ eΦ.functor ≅ L₂ := adj₁.leftAdjointUniq adjD
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight eΦ.unitIso (L₁ ⋙ eΦ.functor) ≪≫
    Functor.associator eΦ.functor eΦ.inverse (L₁ ⋙ eΦ.functor) ≪≫
    Functor.isoWhiskerLeft eΦ.functor (Functor.associator eΦ.inverse L₁ eΦ.functor).symm ≪≫
    Functor.isoWhiskerLeft eΦ.functor γL₀

private theorem derivedLeftIso_unit_compat {A B : Type*} [Category* A] [Category* B]
    (eΦ : A ≌ B) {L₁ R₁ : A ⥤ A} {L₂ R₂ : B ⥤ B}
    (adjHo : L₁ ⊣ R₁) (adjD : L₂ ⊣ R₂) (γR : R₁ ⋙ eΦ.functor ≅ eΦ.functor ⋙ R₂) (z : A) :
    eΦ.functor.map (adjHo.unit.app z) ≫ γR.hom.app (L₁.obj z) ≫
        R₂.map ((derivedLeftIso eΦ adjHo adjD γR).hom.app z) =
      adjD.unit.app (eΦ.functor.obj z) := by
  let adj₁ : (eΦ.inverse ⋙ L₁) ⋙ eΦ.functor ⊣ R₂ :=
    ((eΦ.symm.toAdjunction.comp adjHo).comp eΦ.toAdjunction).ofNatIsoRight
      (Functor.isoWhiskerLeft eΦ.inverse γR ≪≫
        (Functor.associator eΦ.inverse eΦ.functor R₂).symm ≪≫
        Functor.isoWhiskerRight eΦ.counitIso R₂ ≪≫
        Functor.leftUnitor R₂)
  let γL₀ : (eΦ.inverse ⋙ L₁) ⋙ eΦ.functor ≅ L₂ := adj₁.leftAdjointUniq adjD
  have hu : adj₁.unit.app (eΦ.functor.obj z) ≫ R₂.map (γL₀.hom.app (eΦ.functor.obj z)) =
      adjD.unit.app (eΦ.functor.obj z) :=
    Adjunction.unit_leftAdjointUniq_hom_app adj₁ adjD (eΦ.functor.obj z)
  rw [← hu]
  have htri := eΦ.functor_unitIso_comp z
  have hinv : eΦ.counitIso.inv.app (eΦ.functor.obj z) =
      eΦ.functor.map (eΦ.unitIso.hom.app z) := by
    rw [← Category.id_comp (eΦ.counitIso.inv.app (eΦ.functor.obj z))]
    change (𝟙 (eΦ.functor.obj z)) ≫ eΦ.counitIso.inv.app (eΦ.functor.obj z) = _
    rw [← htri, Category.assoc]
    erw [Iso.hom_inv_id_app, Category.comp_id]
  have h_γL : (derivedLeftIso eΦ adjHo adjD γR).hom.app z =
      eΦ.functor.map (L₁.map (eΦ.unitIso.hom.app z)) ≫ γL₀.hom.app (eΦ.functor.obj z) := by
    dsimp only [derivedLeftIso]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.leftUnitor_inv_app,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.comp_map, Category.id_comp]
    erw [Category.id_comp]
  have h_adj1 : adj₁.unit.app (eΦ.functor.obj z) =
      eΦ.counitIso.inv.app (eΦ.functor.obj z) ≫
        eΦ.functor.map (adjHo.unit.app (eΦ.inverse.obj (eΦ.functor.obj z))) ≫
        γR.hom.app (L₁.obj (eΦ.inverse.obj (eΦ.functor.obj z))) := by
    change ((eΦ.symm.toAdjunction.comp adjHo).comp eΦ.toAdjunction).unit.app (eΦ.functor.obj z) ≫
        (eΦ.inverse.isoWhiskerLeft γR ≪≫
          (eΦ.inverse.associator eΦ.functor R₂).symm ≪≫
          Functor.isoWhiskerRight eΦ.counitIso R₂ ≪≫
          R₂.leftUnitor).hom.app
            (((eΦ.inverse ⋙ L₁) ⋙ eΦ.functor).obj (eΦ.functor.obj z)) = _
    rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app]
    simp only [Equivalence.toAdjunction_unit, Equivalence.symm_unit, Functor.comp_map,
      Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_inv_app, Functor.leftUnitor_hom_app, Category.assoc, Category.id_comp]
    let z₀ := L₁.obj (eΦ.inverse.obj (eΦ.functor.obj z))
    change eΦ.counitIso.inv.app (eΦ.functor.obj z) ≫
        eΦ.functor.map (adjHo.unit.app (eΦ.inverse.obj (eΦ.functor.obj z))) ≫
        eΦ.functor.map (R₁.map (eΦ.unitIso.hom.app z₀)) ≫
        γR.hom.app (eΦ.inverse.obj (eΦ.functor.obj z₀)) ≫
        R₂.map (eΦ.counitIso.hom.app (eΦ.functor.obj z₀)) ≫ 𝟙 _ = _
    have hnat_γ₁ : eΦ.functor.map (R₁.map (eΦ.unitIso.hom.app z₀)) ≫
        γR.hom.app (eΦ.inverse.obj (eΦ.functor.obj z₀)) =
        γR.hom.app z₀ ≫ R₂.map (eΦ.functor.map (eΦ.unitIso.hom.app z₀)) :=
      γR.hom.naturality (eΦ.unitIso.hom.app z₀)
    have htriU : eΦ.functor.map (eΦ.unitIso.hom.app z₀) ≫ eΦ.counitIso.hom.app (eΦ.functor.obj z₀) =
        𝟙 (eΦ.functor.obj z₀) :=
      eΦ.functor_unitIso_comp z₀
    rw [Category.comp_id, reassoc_of% hnat_γ₁, ← CategoryTheory.Functor.map_comp, htriU,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hnat_u := congrArg eΦ.functor.map (adjHo.unit.naturality (eΦ.unitIso.hom.app z))
  dsimp only [Functor.id_map, Functor.comp_map] at hnat_u
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hnat_u
  have hnat_γ₂ := γR.hom.naturality (L₁.map (eΦ.unitIso.hom.app z))
  dsimp only [Functor.comp_map] at hnat_γ₂
  rw [h_γL, h_adj1, hinv, CategoryTheory.Functor.map_comp, Category.assoc,
    ← reassoc_of% hnat_γ₂, ← reassoc_of% hnat_u]
  simp only [Category.assoc]

include hm_unit in
private theorem localization_unit_whiskering_eq
    {X Y R : C} [IsFibrant R]
    {a b c : (weakEquivalences C).Localization}
    (hx : a = (locQ C).obj X) (hy : b = (locQ C).obj Y) (hVy : c = (locQ C).obj (G.obj Y))
    (f₀ : a ⟶ c) (gL : b ⟶ q.leftDerived.obj a)
    (i : F.obj X ⟶ R) (w : Y ⟶ R)
    (hw : (locQ C).map w =
      eqToHom hy.symm ≫ gL ≫ q.leftDerived.map (eqToHom hx) ≫
        q.leftComparison.app X ≫ (locQ C).map i)
    (huc : f₀ ≫ (eqToHom hVy ≫ q.rightComparison.app Y ≫
        q.rightDerived.map (eqToHom hy.symm)) ≫ q.rightDerived.map gL =
      q.derivedAdjunction.unit.app a) :
    f₀ ≫ (eqToHom hVy ≫ (locQ C).map (m.app Y) ≫ eqToHom hy.symm) ≫
        (gL ≫ q.leftDerived.map (eqToHom hx) ≫ q.leftComparison.app X) ≫ (locQ C).map i =
      eqToHom hx ≫ (locQ C).map (η.app X) ≫ (locQ C).map i := by
  subst hx; subst hy; subst hVy
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Category.assoc] at hw huc ⊢
  rw [← hw]
  have hmnat : (enrichedUnderlying G).map w ≫ m.app R = m.app Y ≫ w := m.naturality w
  have hmnat_i : (enrichedUnderlying G).map i ≫ m.app R = m.app (F.obj X) ≫ i := m.naturality i
  rw [← CategoryTheory.Functor.map_comp, ← hmnat, CategoryTheory.Functor.map_comp]
  have hγRw : (locQ C).map ((enrichedUnderlying G).map w) ≫ q.rightComparison.app R =
      q.rightComparison.app Y ≫ q.rightDerived.map ((locQ C).map w) :=
    q.rightComparison.naturality w
  have hq_unit : q.derivedAdjunction.unit.app ((locQ C).obj X) ≫
      q.rightDerived.map (q.leftComparison.app X ≫ (locQ C).map i) =
      (locQ C).map (adj.unit.app X ≫ (enrichedUnderlying G).map i) ≫ q.rightComparison.app R := by
    have hd := q.derived_homEquiv i
    rw [Adjunction.homEquiv_unit] at hd
    rw [Adjunction.homEquiv_unit] at hd
    exact hd
  have hGw : f₀ ≫ (locQ C).map ((enrichedUnderlying G).map w) =
      (locQ C).map (adj.unit.app X ≫ (enrichedUnderlying G).map i) := by
    apply (cancel_mono (q.rightComparison.app R)).1
    rw [Category.assoc, hγRw, hw, CategoryTheory.Functor.map_comp, reassoc_of% huc, hq_unit]
  rw [reassoc_of% hGw, ← CategoryTheory.Functor.map_comp, Category.assoc, hmnat_i,
    ← Category.assoc, hm_unit X, CategoryTheory.Functor.map_comp]

include hC hm_unit hm_enr hL hR in
/-- If a simplicial Quillen endoadjunction admits a natural transformation `η : 𝟭 C ⟶ F`
whose right mate `m : G ⟶ 𝟭 C` is simplicially natural and satisfies `adj.unit ≫ m_F = η`,
and both `F.map (η.app X)` and `η.app (F.obj X)` are weak equivalences for every fibrant `X`,
then any quasicategory left adjoint `U` to the bifibrant right nerve map is a localization
endofunctor. -/
public theorem isLocalizationEndofunctor_bifibrantLeftAdjoint
    {U : simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} C) ⟶
      simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u, u + 1, u, u + 1} C)}
    (hU : IsQuasicategoryLeftAdjoint U (bifibrantRightNerveMap q cof)) :
    IsLocalizationEndofunctor U := by
  have : (Op C).Quasicategory := quasicategory_bifibrantNerve hC
  have : (bifibrantNerveToLocalization hC).IsEquivalence :=
    isEquivalence_bifibrantNerveToLocalization hC cof
  let Φ := bifibrantNerveToLocalization hC
  let V := bifibrantRightNerveMap q cof
  -- Obtain the adjunction unit `α : 𝟙 Op ⟶ U ≫ V` and compose it with `U ▷ β`.
  obtain ⟨α, hα⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation U V).1 hU
  let β := mateHomotopy q cof m hm_enr
  let Uβ : SSet.Homotopy (U ≫ V) U :=
    simplicialHomotopyOfCylinder ((U ▷ (Δ[1] : SSet.{u + 1})) ≫ β.h)
      (by
        have h0 : SSet.ι₀ ≫ (U ▷ (Δ[1] : SSet.{u + 1})) = U ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, whiskerRight_fst, SSet.ι₀_fst, SSet.ι₀_fst_assoc,
              Category.comp_id]
          · simp only [Category.assoc, whiskerRight_snd, SSet.ι₀_snd, SSet.comp_const]
        rw [← Category.assoc, h0, Category.assoc, β.h₀])
      (by
        have h1 : SSet.ι₁ ≫ (U ▷ (Δ[1] : SSet.{u + 1})) = U ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, whiskerRight_fst, SSet.ι₁_fst, SSet.ι₁_fst_assoc,
              Category.comp_id]
          · simp only [Category.assoc, whiskerRight_snd, SSet.ι₁_snd, SSet.comp_const]
        rw [← Category.assoc, h1, Category.assoc, β.h₁, Category.comp_id])
  obtain ⟨θ, hθ⟩ := exists_comp_homotopy α Uβ
  change LocalizationUnit U at θ
  let adjHo : mapHomotopyCategory U ⊣ mapHomotopyCategory V :=
    homotopyAdjunctionOfIsUnit α hα
  have hadjHo : ∀ x : (Op C) _⦋0⦌, adjHo.unit.app (mk x) = homMk (α.component x) :=
    homotopyAdjunctionOfIsUnit_unit_app α hα
  let γR : mapHomotopyCategory V ⋙ Φ ≅ Φ ⋙ q.rightDerived := rightDerivedNatIso q cof hC
  let eΦ := Φ.asEquivalence
  let γL : mapHomotopyCategory U ⋙ Φ ≅ Φ ⋙ q.leftDerived :=
    derivedLeftIso eΦ adjHo q.derivedAdjunction γR
  have hγL_iso : ∀ z, IsIso (γL.hom.app z) := fun z ↦ inferInstanceAs (IsIso (γL.app z).hom)
  -- Master identity: for every vertex `x`, `Φ(θ x) ≫ γL(x) ≫ leftComparison(X) = Q(η X)`.
  have hθ_eq (x : (Op C) _⦋0⦌) :
      let X := (coherentNerveVertexEquiv (B C) x).down.obj
      Φ.map (homMk (θ.app x)) ≫ γL.hom.app (mk x) ≫
          q.leftDerived.map (eqToHom (bifibrantNerveToLocalization_obj hC x)) ≫
          q.leftComparison.app X =
        eqToHom (bifibrantNerveToLocalization_obj hC x) ≫ (locQ C).map (η.app X) := by
    intro X
    let y := U.app (op ⦋0⦌) x
    let Y := (coherentNerveVertexEquiv (B C) y).down.obj
    have : IsCofibrant X := cof X
    have : IsCofibrant Y := cof Y
    have : IsFibrant X := (coherentNerveVertexEquiv (B C) x).down.property.2
    have : IsFibrant Y := (coherentNerveVertexEquiv (B C) y).down.property.2
    let R := FibrantObject.HoCat.resolutionObj (F.obj X)
    let i : F.obj X ⟶ R := FibrantObject.HoCat.iResolutionObj (F.obj X)
    have : IsCofibrant R := cof R
    have : IsFibrant R := inferInstance
    have hi : IsIso ((locQ C).map i) :=
      Localization.inverts (locQ C) (weakEquivalences C) i ((weakEquivalence_iff i).mp inferInstance)
    let wQ : (locQ C).obj Y ⟶ (locQ C).obj R :=
      eqToHom (bifibrantNerveToLocalization_obj hC y).symm ≫
        γL.hom.app (mk x) ≫
        q.leftDerived.map (eqToHom (bifibrantNerveToLocalization_obj hC x)) ≫
        q.leftComparison.app X ≫ (locQ C).map i
    obtain ⟨w, hw⟩ := map_surjective_of_isLocalization (locQ C) Y R wQ
    apply (cancel_mono ((locQ C).map i)).1
    rw [Category.assoc, Category.assoc]
    have hθx : homMk (θ.app x) = adjHo.unit.app (mk x) ≫
        homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y) := by
      have h1 := hθ x
      have hUβ : Edge.ofSimplicialObjectHomotopy Uβ.toSimplicialObjectHomotopy x =
          Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y := by
        apply Edge.ext
        apply SSet.yonedaEquiv.symm.injective
        rw [HigherToposTheory.simplicialHomotopy_component_yoneda,
          HigherToposTheory.simplicialHomotopy_component_yoneda]
        exact HigherToposTheory.vertexEvaluation_whiskerRight x U β.h
      rw [hUβ] at h1
      erw [← hadjHo x] at h1
      exact h1
    have hmapθ : Φ.map (homMk (θ.app x)) =
        Φ.map (adjHo.unit.app (mk x)) ≫
          Φ.map (homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y)) := by
      rw [hθx]
      exact Φ.map_comp _ _
    have hVy : Φ.obj (mk (V.app (op ⦋0⦌) y)) = (locQ C).obj (G.obj Y) := by
      rw [bifibrantNerveToLocalization_obj, bifibrantRightNerveMap_vertex]
    have hβy : Φ.map (homMk (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy y)) =
        eqToHom hVy ≫ (locQ C).map (m.app Y) ≫
          eqToHom (bifibrantNerveToLocalization_obj hC y).symm :=
      bifibrantNerveToLocalization_map_mateHomotopy q cof m hm_enr hC y
    refine ((congrArg (· ≫ _) hmapθ).trans ((Category.assoc _ _ _).trans
      (congrArg (Φ.map (adjHo.unit.app (mk x)) ≫ ·) (congrArg (· ≫ _) hβy)))).trans ?_
    exact localization_unit_whiskering_eq q η m hm_unit
      (bifibrantNerveToLocalization_obj hC x) (bifibrantNerveToLocalization_obj hC y) hVy
      (Φ.map (adjHo.unit.app (mk x))) (γL.hom.app (mk x)) i w hw
      (derivedLeftIso_unit_compat eΦ adjHo q.derivedAdjunction γR (mk x))
  -- Apply HTT 5.2.7.4 (`localizationUnitCriterion`).
  have hcrit : IsLocalizationEndofunctor U ↔
      ∃ η : LocalizationUnit U, η.HasInvertibleWhiskerings :=
    (localizationUnitCriterion U).out 1 3
  refine hcrit.2 ⟨θ, fun x ↦ ⟨?_, ?_⟩⟩
  · -- Target whiskering: `(θ.app x).map U`
    let X := (coherentNerveVertexEquiv (B C) x).down.obj
    have : IsCofibrant X := cof X
    have : IsCofibrant (F.obj X) := cof (F.obj X)
    have : IsFibrant X := (coherentNerveVertexEquiv (B C) x).down.property.2
    have hFη : IsIso ((locQ C).map (F.map (η.app X))) :=
      Localization.inverts (locQ C) (weakEquivalences C) _
        ((weakEquivalence_iff _).mp (hL X inferInstance))
    have hnat : Φ.map ((mapHomotopyCategory U).map (homMk (θ.app x))) ≫ γL.hom.app (mk (U.app (op ⦋0⦌) x)) =
        γL.hom.app (mk x) ≫ q.leftDerived.map (Φ.map (homMk (θ.app x))) :=
      γL.hom.naturality (homMk (θ.app x))
    have h1 : Φ.map ((mapHomotopyCategory U).map (homMk (θ.app x))) =
        γL.hom.app (mk x) ≫ q.leftDerived.map (Φ.map (homMk (θ.app x))) ≫
          γL.inv.app (mk (U.app (op ⦋0⦌) x)) := by
      rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app]
      erw [Category.comp_id]
    have h2 : IsIso (q.leftDerived.map (Φ.map (homMk (θ.app x)))) := by
      have hnat_lc := q.leftComparison.naturality (η.app X)
      dsimp only [Functor.comp_map] at hnat_lc
      have h3 : IsIso (q.leftDerived.map ((locQ C).map (η.app X))) := by
        have h4 : q.leftDerived.map ((locQ C).map (η.app X)) =
            q.leftComparison.app X ≫ (locQ C).map (F.map (η.app X)) ≫
              inv (q.leftComparison.app (F.obj X)) := by
          rw [← Category.assoc]
          erw [← hnat_lc]
          rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        rw [h4]
        infer_instance
      let g₀ : Φ.obj (mk (U.app (op ⦋0⦌) x)) ⟶ (locQ C).obj (F.obj X) :=
        γL.hom.app (mk x) ≫
          q.leftDerived.map (eqToHom (bifibrantNerveToLocalization_obj hC x)) ≫
          q.leftComparison.app X
      have hg₀ : IsIso g₀ :=
        @IsIso.comp_isIso _ _ _ _ _ _ _ (hγL_iso (mk x))
          (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
            (inferInstanceAs (IsIso (q.leftComparison.app X))))
      have h5 : IsIso (q.leftDerived.map (Φ.map (homMk (θ.app x))) ≫ q.leftDerived.map g₀) := by
        rw [← CategoryTheory.Functor.map_comp]
        have hcomp : Φ.map (homMk (θ.app x)) ≫ g₀ =
            eqToHom (bifibrantNerveToLocalization_obj hC x) ≫ (locQ C).map (η.app X) := hθ_eq x
        rw [hcomp, CategoryTheory.Functor.map_comp]
        infer_instance
      exact @IsIso.of_isIso_comp_right _ _ _ _ _
        (q.leftDerived.map (Φ.map (homMk (θ.app x)))) (q.leftDerived.map g₀) inferInstance h5
    have hΦiso : IsIso (Φ.map (homMk ((θ.app x).map U))) := by
      change IsIso (Φ.map ((mapHomotopyCategory U).map (homMk (θ.app x))))
      rw [h1]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (hγL_iso (mk x))
        (@IsIso.comp_isIso _ _ _ _ _ _ _ h2
          (inferInstanceAs (IsIso (γL.app (mk (U.app (op ⦋0⦌) x))).inv)))
    exact isIso_of_reflects_iso (homMk ((θ.app x).map U)) Φ
  · -- Source whiskering: `θ.app (U x)`
    let y := U.app (op ⦋0⦌) x
    let X := (coherentNerveVertexEquiv (B C) x).down.obj
    let Y := (coherentNerveVertexEquiv (B C) y).down.obj
    have : IsCofibrant X := cof X
    have : IsCofibrant Y := cof Y
    have : IsCofibrant (F.obj X) := cof (F.obj X)
    have : IsFibrant X := (coherentNerveVertexEquiv (B C) x).down.property.2
    have : IsFibrant Y := (coherentNerveVertexEquiv (B C) y).down.property.2
    let R := FibrantObject.HoCat.resolutionObj (F.obj X)
    let i : F.obj X ⟶ R := FibrantObject.HoCat.iResolutionObj (F.obj X)
    have : IsCofibrant R := cof R
    have : IsFibrant R := inferInstance
    have hiQ : IsIso ((locQ C).map i) :=
      Localization.inverts (locQ C) (weakEquivalences C) i ((weakEquivalence_iff i).mp inferInstance)
    let wQ : (locQ C).obj Y ⟶ (locQ C).obj R :=
      eqToHom (bifibrantNerveToLocalization_obj hC y).symm ≫
        γL.hom.app (mk x) ≫
        q.leftDerived.map (eqToHom (bifibrantNerveToLocalization_obj hC x)) ≫
        q.leftComparison.app X ≫ (locQ C).map i
    obtain ⟨w, hw⟩ := map_surjective_of_isLocalization (locQ C) Y R wQ
    have hwQ : IsIso ((locQ C).map w) := by
      rw [hw]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
        (@IsIso.comp_isIso _ _ _ _ _ _ _ (hγL_iso (mk x))
          (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
            (@IsIso.comp_isIso _ _ _ _ _ _ _
              (inferInstanceAs (IsIso (q.leftComparison.app X))) hiQ)))
    have hw_weq : WeakEquivalence w :=
      (HigherToposTheory.weakEquivalence_iff_localization_isIso w).2 hwQ
    have hFw_weq : WeakEquivalence (F.map w) := q.map_cofibrant_weakEquivalence w
    have hFi_weq : WeakEquivalence (F.map i) := q.map_cofibrant_weakEquivalence i
    have hFwQ : IsIso ((locQ C).map (F.map w)) :=
      Localization.inverts (locQ C) (weakEquivalences C) _ ((weakEquivalence_iff _).mp hFw_weq)
    have hFiQ : IsIso ((locQ C).map (F.map i)) :=
      Localization.inverts (locQ C) (weakEquivalences C) _ ((weakEquivalence_iff _).mp hFi_weq)
    have hηFX : IsIso ((locQ C).map (η.app (F.obj X))) :=
      Localization.inverts (locQ C) (weakEquivalences C) _
        ((weakEquivalence_iff _).mp (hR X inferInstance))
    have hηR : IsIso ((locQ C).map (η.app R)) := by
      have hnat := congrArg (locQ C).map (η.naturality i)
      dsimp only [Functor.id_map] at hnat
      rw [Functor.map_comp, Functor.map_comp] at hnat
      have h1 : (locQ C).map (η.app R) =
          inv ((locQ C).map i) ≫ (locQ C).map (η.app (F.obj X)) ≫ (locQ C).map (F.map i) := by
        rw [← hnat, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
      rw [h1]
      infer_instance
    have hηY : IsIso ((locQ C).map (η.app Y)) := by
      have hnat := congrArg (locQ C).map (η.naturality w)
      dsimp only [Functor.id_map] at hnat
      rw [Functor.map_comp, Functor.map_comp] at hnat
      have h1 : (locQ C).map (η.app Y) =
          (locQ C).map w ≫ (locQ C).map (η.app R) ≫ inv ((locQ C).map (F.map w)) := by
        rw [← Category.assoc, hnat, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [h1]
      infer_instance
    let g₁ : Φ.obj (mk (U.app (op ⦋0⦌) y)) ⟶ (locQ C).obj (F.obj Y) :=
      γL.hom.app (mk y) ≫
        q.leftDerived.map (eqToHom (bifibrantNerveToLocalization_obj hC y)) ≫
        q.leftComparison.app Y
    have hg₁ : IsIso g₁ :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ (hγL_iso (mk y))
        (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
          (inferInstanceAs (IsIso (q.leftComparison.app Y))))
    have h5 : IsIso (Φ.map (homMk (θ.app y)) ≫ g₁) := by
      have hcomp : Φ.map (homMk (θ.app y)) ≫ g₁ =
          eqToHom (bifibrantNerveToLocalization_obj hC y) ≫ (locQ C).map (η.app Y) := hθ_eq y
      rw [hcomp]
      infer_instance
    have hΦiso : IsIso (Φ.map (homMk (θ.app y))) :=
      @IsIso.of_isIso_comp_right _ _ _ _ _ (Φ.map (homMk (θ.app y))) g₁ hg₁ h5
    exact isIso_of_reflects_iso (homMk (θ.app y)) Φ

end MainTheorem

end
end HigherAlgebra.ModelCategory
