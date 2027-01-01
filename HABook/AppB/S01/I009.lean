module

public import HASpec.AppB.S01.I009
import HigherAlgebra.CategoricalPattern.InitialEdgeMarking
import HigherAlgebra.CategoricalPattern.OuterHornMarking
import HigherAlgebra.CategoricalPattern.PrismAnodyne
import HigherAlgebra.MarkedSimplicialSet.PatternAnodyne
import all HigherAlgebra.MarkedSimplicialSet.PatternLifting
import HigherAlgebra.MarkedSimplicialSet.ProductPattern
import HigherAlgebra.Quasicategory.RelativeLimitPrism
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter2.LeftAnodynePrism
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedDiagramTensorCofibrations
import HigherToposTheory.Chapter3.MarkedCartesianExcellentModel
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory SSet
open HigherToposTheory HigherToposTheory.MarkedSSet HigherToposTheory.EnrichedModel HigherAlgebra
open scoped Simplicial

universe u v v' w

/-!
# The pushout-product of pattern-anodyne maps and cofibrations

The proof of Higher Algebra B.1.9 starts with the weak saturation of the
pushout-product test in each variable. This reduces it to the seven families
of B.1.1 against the two marked cofibration generators.

In case A1 the coproduct has one A0 cell for each of the four nondegenerate
edges of the collapsed tetrahedron paired with the interval edge.
In case C′0 the first edge of the simplex is marked in the second factor of the
retraction prism.
In case C′2 the filtration includes simplices whose simplex-factor prefix
projects nonsurjectively to the first simplex.
-/

namespace HABook

private abbrev identityArrow {D : Type*} [Category* D] : D ⥤ Arrow D where
  obj X := Arrow.mk (𝟙 X)
  map f := Arrow.homMk f f (by simp)

private abbrev toIdentityArrow {D : Type*} [Category* D] :
    𝟭 (Arrow D) ⟶ Arrow.rightFunc ⋙ identityArrow where
  app a := Arrow.homMk a.hom (𝟙 _) rfl
  naturality := by
    intro a b f
    apply Arrow.hom_ext
    · change f.left ≫ b.hom = a.hom ≫ f.right
      exact f.w
    · change f.right ≫ 𝟙 _ = 𝟙 _ ≫ f.right
      simp

private abbrev transformationArrow {C D : Type*} [Category* C] [Category* D]
    {L R : C ⥤ D} (η : L ⟶ R) : C ⥤ Arrow D where
  obj X := Arrow.mk (η.app X)
  map f := Arrow.homMk (L.map f) (R.map f) (η.naturality f)

private theorem preservesColimitsOfSize_transformationArrow
    {C D : Type*} [Category* C] [Category* D]
    {L R : C ⥤ D} [PreservesColimitsOfSize.{w, w} L] [PreservesColimitsOfSize.{w, w} R]
    (η : L ⟶ R) : PreservesColimitsOfSize.{w, w} (transformationArrow η) where
  preservesColimitsOfShape := ⟨fun {_} ↦ ⟨fun {_} hc ↦
    ⟨Comma.fstSndJointlyReflectColimit
      (isColimitOfPreserves L hc) (isColimitOfPreserves R hc)⟩⟩⟩

/-- The test against a fixed natural transformation is weakly saturated, by viewing it
as the corner obtained from the natural map from an arrow to its target identity. -/
private theorem isWeaklySaturated_leibniz
    {C D : Type*} [Category* C] [Category* D] [HasColimitsOfSize.{w, w} D]
    {L R : C ⥤ D} [PreservesColimitsOfSize.{w, w} L] [PreservesColimitsOfSize.{w, w} R]
    (η : L ⟶ R) (W : MorphismProperty D) [IsWeaklySaturated.{w} W] :
    IsWeaklySaturated.{w} (fun X Y (f : X ⟶ Y) ↦
      ∀ ⦃P : D⦄ {l : L.obj Y ⟶ P} {r : R.obj X ⟶ P}
        (sq : IsPushout (L.map f) (η.app X) l r),
        W (sq.desc (η.app Y) (R.map f) (η.naturality f))) := by
  let F := transformationArrow η
  let T : Arrow D ⥤ Arrow D := Arrow.rightFunc ⋙ identityArrow
  let W' := W.inverseImage (Arrow.leftFunc : Arrow D ⥤ D)
  have : PreservesColimitsOfSize.{w, w} F := preservesColimitsOfSize_transformationArrow η
  have : PreservesColimitsOfSize.{w, w} (identityArrow : D ⥤ Arrow D) :=
    preservesColimitsOfSize_transformationArrow (𝟙 (𝟭 D))
  have : PreservesColimitsOfSize.{w, w} T := by
    dsimp only [T]
    exact ⟨fun {_} [_] ↦ by infer_instance⟩
  have : PreservesColimitsOfSize.{w, w} (Arrow.leftFunc : Arrow D ⥤ D) :=
    ⟨fun {_} [_] ↦ by infer_instance⟩
  have : IsWeaklySaturated.{w} W' := isWeaklySaturated_inverseImage_of_preservesColimits _ W
  have : HasColimitsOfSize.{w, w} (Arrow D) :=
    ⟨fun {_} [_] ↦ by infer_instance⟩
  let η' : 𝟭 (Arrow D) ⟶ T := toIdentityArrow
  have : IsWeaklySaturated.{w} (pushoutCornerProp W' η') :=
    isWeaklySaturated_pushoutCornerProp W' η'
  let U := (pushoutCornerProp W' η').inverseImage F
  have : IsWeaklySaturated.{w} U := isWeaklySaturated_inverseImage_of_preservesColimits F _
  suffices (fun X Y (f : X ⟶ Y) ↦
      ∀ ⦃P : D⦄ {l : L.obj Y ⟶ P} {r : R.obj X ⟶ P}
        (sq : IsPushout (L.map f) (η.app X) l r),
        W (sq.desc (η.app Y) (R.map f) (η.naturality f))) = U by
    rw [this]
    infer_instance
  ext X Y f
  let : HasPushouts D := hasColimitsOfShape_of_equivalence
    (ULiftHomULiftCategory.equiv.{w, w} WalkingSpan).symm
  let sq₀ := IsPushout.of_hasPushout (F.map f) (η'.app (F.obj X))
  let P := Arrow.leftFunc.map (sq₀.desc (η'.app (F.obj Y)) (T.map (F.map f))
    (η'.naturality (F.map f)))
  have sq₁ := sq₀.map (Arrow.leftFunc : Arrow D ⥤ D)
  change IsPushout (L.map f) (η.app X) _ _ at sq₁
  have hP : P = sq₁.desc (η.app Y) (R.map f) (η.naturality f) := by
    apply sq₁.hom_ext
    · rw [sq₁.inl_desc]
      rw [← Functor.map_comp, sq₀.inl_desc]
      rfl
    · rw [sq₁.inr_desc]
      rw [← Functor.map_comp, sq₀.inr_desc]
      rfl
  change _ ↔ pushoutCornerProp W' η' (F.map f)
  rw [pushoutCornerProp_iff_of_isPushout _ _ sq₀]
  change _ ↔ W P
  rw [hP]
  refine ⟨fun h ↦ h sq₁, fun h P' l r sq ↦ ?_⟩
  let e := sq₁.isoIsPushout _ _ sq
  have hcomm : e.hom ≫ sq.desc (η.app Y) (R.map f) (η.naturality f) =
      sq₁.desc (η.app Y) (R.map f) (η.naturality f) := by
    apply sq₁.hom_ext
    · rw [← Category.assoc, sq₁.inl_isoIsPushout_hom, sq.inl_desc, sq₁.inl_desc]
    · rw [← Category.assoc, sq₁.inr_isoIsPushout_hom, sq.inr_desc, sq₁.inr_desc]
  exact (W.arrow_mk_iso_iff (Arrow.isoMk e (Iso.refl _) (by simpa using hcomm))).1 h


variable {S S' : SSet.{u}}
  {M : Set ((Δ[1] : SSet.{u}) ⟶ S)} {M' : Set ((Δ[1] : SSet.{u}) ⟶ S')}

private noncomputable abbrev productBase (X : MarkedOver M) (Y : MarkedOver M') :
    (X.obj.left ⊗ Y.obj.left).obj ⟶ S ⨯ S' :=
  prod.lift ((fst X.obj.left Y.obj.left).hom ≫ X.obj.hom.hom)
    ((snd X.obj.left Y.obj.left).hom ≫ Y.obj.hom.hom)

private noncomputable abbrev productObj (X : MarkedOver M) (Y : MarkedOver M') :
    MarkedOver (prodSimplices M M') :=
  ⟨MarkedSSetOver.mk (X.obj.left ⊗ Y.obj.left) (productBase X Y),
    fun e he ↦ (comp_lift_mem_prodSimplices_iff _ _ _).2
      ⟨by rw [← Category.assoc]; exact X.property _ he.1,
        by rw [← Category.assoc]; exact Y.property _ he.2⟩⟩

private noncomputable abbrev productMap {X₀ X₁ : MarkedOver M} {Y₀ Y₁ : MarkedOver M'}
    (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁) :
    productObj X₀ Y₀ ⟶ productObj X₁ Y₁ :=
  ObjectProperty.homMk (Over.homMk (f.hom.left ⊗ₘ g.hom.left) (by
    apply MarkedSSet.hom_ext
    apply prod.hom_ext
    · change (f.hom.left ⊗ₘ g.hom.left).hom ≫ productBase X₁ Y₁ ≫ prod.fst =
        productBase X₀ Y₀ ≫ prod.fst
      simp only [prod.lift_fst, ← MarkedSSet.comp_hom, tensorHom_fst_assoc, CategoryTheory.Over.w]
    · change (f.hom.left ⊗ₘ g.hom.left).hom ≫ productBase X₁ Y₁ ≫ prod.snd =
        productBase X₀ Y₀ ≫ prod.snd
      simp only [prod.lift_snd, ← MarkedSSet.comp_hom, tensorHom_snd_assoc, CategoryTheory.Over.w]))


private theorem productMap_id (X : MarkedOver M) (Y : MarkedOver M') :
    productMap (𝟙 X) (𝟙 Y) = 𝟙 (productObj X Y) := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact tensorHom_id _ _

private theorem productMap_comp {X₀ X₁ X₂ : MarkedOver M} {Y₀ Y₁ Y₂ : MarkedOver M'}
    (f : X₀ ⟶ X₁) (f' : X₁ ⟶ X₂) (g : Y₀ ⟶ Y₁) (g' : Y₁ ⟶ Y₂) :
    productMap (f ≫ f') (g ≫ g') = productMap f g ≫ productMap f' g' := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact (tensorHom_comp_tensorHom f.hom.left g.hom.left f'.hom.left g'.hom.left).symm

private noncomputable def externalProduct :
    MarkedOver M ⥤ MarkedOver M' ⥤ MarkedOver (prodSimplices M M') where
  obj X :=
    { obj Y := productObj X Y
      map g := productMap (𝟙 X) g
      map_id Y := productMap_id X Y
      map_comp g h := by simpa only [Category.id_comp] using productMap_comp (𝟙 X) (𝟙 X) g h }
  map f :=
    { app Y := productMap f (𝟙 Y)
      naturality _ _ g := by simp only [← productMap_comp, Category.id_comp, Category.comp_id] }
  map_id X := by
    ext Y : 2
    exact productMap_id X Y
  map_comp f g := by
    ext Y : 2
    simpa only [Category.id_comp, NatTrans.comp_app] using productMap_comp f g (𝟙 Y) (𝟙 Y)

private theorem preservesColimits_productLeft
    (hM' : ∀ s : S' _⦋0⦌, SSet.const s ∈ M')
    (hP : ∀ s : (S ⨯ S') _⦋0⦌, SSet.const s ∈ prodSimplices M M')
    (X : MarkedOver M) :
    PreservesColimitsOfSize.{u, u} ((externalProduct (M' := M')).obj X) := by
  let B : MarkedSSet.{u} := ⟨S ⨯ S', prodSimplices M M', hP⟩
  have := MarkedOver.toOver_isEquivalence B
  have := MarkedOver.forgetBase_isLeftAdjoint hM'
  refine ⟨fun {_} [_] ↦ ⟨fun {_} ↦ ⟨fun {_} hc ↦ ⟨?_⟩⟩⟩⟩
  apply isColimitOfReflects (MarkedOver.toOver B)
  apply isColimitOfReflects (Over.forget B)
  exact isColimitOfPreserves (MarkedOver.forgetBase M' ⋙ tensorLeft X.obj.left) hc

private theorem preservesColimits_productRight
    (hM : ∀ s : S _⦋0⦌, SSet.const s ∈ M)
    (hP : ∀ s : (S ⨯ S') _⦋0⦌, SSet.const s ∈ prodSimplices M M')
    (Y : MarkedOver M') :
    PreservesColimitsOfSize.{u, u} ((externalProduct (M := M)).flip.obj Y) := by
  let B : MarkedSSet.{u} := ⟨S ⨯ S', prodSimplices M M', hP⟩
  have := MarkedOver.toOver_isEquivalence B
  have := MarkedOver.forgetBase_isLeftAdjoint hM
  refine ⟨fun {_} [_] ↦ ⟨fun {_} ↦ ⟨fun {_} hc ↦ ⟨?_⟩⟩⟩⟩
  apply isColimitOfReflects (MarkedOver.toOver B)
  apply isColimitOfReflects (Over.forget B)
  exact isColimitOfPreserves (MarkedOver.forgetBase M ⋙ tensorRight Y.obj.left) hc


/-- The two marked cofibration generators, with their maps into the pattern base. -/
private abbrev sliceCofibrationGenerators :
    MorphismProperty (MarkedOver M') :=
  cofibrationGenerators.inverseImage (MarkedOver.forgetBase M')

private theorem cofibration_mem_weakSaturation
    (hM' : ∀ s : S' _⦋0⦌, SSet.const s ∈ M') {X Y : MarkedOver M'} (g : X ⟶ Y)
    (hg : MarkedOver.cofibrations M' g) :
    weakSaturation.{u} (sliceCofibrationGenerators (M' := M')) g := by
  have := MarkedOver.isLocallyPresentable hM'
  have : IsSmall.{u} cofibrationGenerators.{u} :=
    HigherToposTheory.MarkedCartesianExcellentModel.isSmall_cofibrationGenerators
  have : IsSmall.{u} (sliceCofibrationGenerators (M' := M')) :=
    MarkedOver.isSmall_inverseImage_forgetBase cofibrationGenerators
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  intro Z W p hp
  have hl : MarkedSSet.cofibrations.rlp p.hom.left := by
    rw [← weakSaturation_cofibrationGenerators, rlp_weakSaturation]
    exact (MarkedOver.rlp_inverseImage_forgetBase_iff cofibrationGenerators p).1 hp
  exact (MarkedOver.rlp_inverseImage_forgetBase_iff MarkedSSet.cofibrations p).2 hl g
    ((cofibrations_iff _).2 hg)

variable {T : Set ((Δ[2] : SSet.{u}) ⟶ S)} {T' : Set ((Δ[2] : SSet.{u}) ⟶ S')}
  {A : Type v} {K : A → SSet.{u}} {p : ∀ α, simplicialLeftCone (K α) ⟶ S}
  {B : Type v'} {L : B → SSet.{u}} {q : ∀ β, simplicialLeftCone (L β) ⟶ S'}

private abbrev productAnodyne (p : ∀ α, simplicialLeftCone (K α) ⟶ S)
    (q : ∀ β, simplicialLeftCone (L β) ⟶ S') :=
  patternAnodyne (prodSimplices M M') (prodSimplices T T') (prodPatternDiagram p q)

/-- The generator reduction in the proof of HA B.1.9, p. 1476. In each variable the test for
the pushout-product is weakly saturated. This argument uses the saturation of pattern-anodyne
maps directly and allows independent universes for the two indexing types. -/
private theorem pushoutProduct_of_generator_pairs
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (hgen : ∀ ⦃X Y : MarkedOver M⦄ (f : X ⟶ Y)
      ⦃X' Y' : MarkedOver M'⦄ (g : X' ⟶ Y'),
      patternAnodyneGenerators M T p f → sliceCofibrationGenerators g →
      ∀ P : externalProduct.PushoutObjObj f g, productAnodyne (T := T) (T' := T') p q P.ι)
    {X Y : MarkedOver M} (f : X ⟶ Y) {X' Y' : MarkedOver M'} (g : X' ⟶ Y')
    (hf : patternAnodyne M T p f) (hg : MarkedOver.cofibrations M' g)
    (P : externalProduct.PushoutObjObj f g) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  let E := externalProduct (M := M) (M' := M')
  let W := productAnodyne (M := M) (M' := M') (T := T) (T' := T') p q
  have hpq := hp.prod hq
  have := MarkedOver.isLocallyPresentable hpq.const_mem
  have := preservesColimits_productRight hp.const_mem hpq.const_mem X'
  have := preservesColimits_productRight hp.const_mem hpq.const_mem Y'
  let F : MorphismProperty (MarkedOver M) := fun _ _ f ↦ ∀ P : E.PushoutObjObj f g, W P.ι
  have hF : IsWeaklySaturated.{u} F := by
    let η := E.flip.map g
    let Corner : MorphismProperty _ := fun X Y f ↦
      ∀ ⦃P⦄ {l : _ ⟶ P} {r : _ ⟶ P}
        (sq : IsPushout ((E.flip.obj X').map f) (η.app X) l r),
        W (sq.desc (η.app Y) ((E.flip.obj Y').map f) (η.naturality f))
    have hCorner : IsWeaklySaturated.{u} Corner := isWeaklySaturated_leibniz.{u} η W
    have hEq : F = Corner := by
      ext U V i
      constructor
      · intro h V' l r sq
        exact h ⟨V', l, r, sq, _, sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩
      · intro h P
        -- Both corner maps have the defining composites of the pushout-product.
        have hι : P.ι = P.isPushout.desc ((E.obj V).map g) ((E.map i).app Y')
            ((E.flip.map g).naturality i) := by
          apply P.hom_ext
          · rw [P.inl_ι, P.isPushout.inl_desc]
          · rw [P.inr_ι, P.isPushout.inr_desc]
        rw [hι]
        exact h P.isPushout
    exact hEq.symm ▸ hCorner
  suffices H : F f from H P
  apply weakSaturation_le (W := F) _ f hf
  intro U V i hi
  have := preservesColimits_productLeft hq.const_mem hpq.const_mem U
  have := preservesColimits_productLeft hq.const_mem hpq.const_mem V
  let G : MorphismProperty (MarkedOver M') := fun _ _ j ↦
    ∀ Q : E.PushoutObjObj i j, W Q.ι
  have hG : IsWeaklySaturated.{u} G := by
    let η := E.map i
    let Corner : MorphismProperty _ := fun X Y f ↦
      ∀ ⦃P⦄ {l : _ ⟶ P} {r : _ ⟶ P}
        (sq : IsPushout ((E.obj U).map f) (η.app X) l r),
        W (sq.desc (η.app Y) ((E.obj V).map f) (η.naturality f))
    have hCorner : IsWeaklySaturated.{u} Corner := isWeaklySaturated_leibniz.{u} η W
    have hEq : G = Corner := by
      ext U' V' j
      constructor
      · intro h V'' l r sq
        exact h ⟨V'', r, l, sq.flip, _, sq.inr_desc _ _ _, sq.inl_desc _ _ _⟩
      · intro h Q
        have hι : Q.ι = Q.isPushout.flip.desc ((E.map i).app V') ((E.obj V).map j)
            ((E.map i).naturality j) := by
          apply Q.hom_ext
          · rw [Q.inl_ι, Q.isPushout.flip.inr_desc]
          · rw [Q.inr_ι, Q.isPushout.flip.inl_desc]
        rw [hι]
        exact h Q.isPushout.flip
    exact hEq.symm ▸ hCorner
  exact weakSaturation_le (W := G) (fun _ _ j hj ↦ hgen i j hi hj)
    g (cofibration_mem_weakSaturation hq.const_mem g hg)


/-- Adding only long edges of admissible triangles with marked horns is a pushout
of a coproduct of triangle generators. -/
private theorem anodyne_of_triangle_markings
    (hp : IsCategoricalPattern S M T K p)
    {X Y : MarkedOver M} (f : X ⟶ Y) [IsIso f.hom.left.hom]
    (hmark : ∀ (e : Δ[1] ⟶ Y.obj.left.obj), e ∈ Y.obj.left.marked →
      (¬ ∃ d ∈ X.obj.left.marked, d ≫ f.hom.left.hom = e) →
      ∃ σ : Δ[2] ⟶ X.obj.left.obj,
        σ ≫ X.obj.hom.hom ∈ T ∧
        (∀ d ∈ (markSubcomplex Λ[2, 1]).marked, d ≫ σ ∈ X.obj.left.marked) ∧
        (∀ d : Δ[1] ⟶ Δ[2], d ≫ σ ≫ f.hom.left.hom ∈ Y.obj.left.marked) ∧
        stdSimplex.δ (1 : Fin 3) ≫ σ ≫ f.hom.left.hom = e) :
    patternAnodyne M T p f := by
  classical
  have := MarkedOver.isLocallyPresentable hp.const_mem
  let J := {e : Δ[1] ⟶ Y.obj.left.obj //
    e ∈ Y.obj.left.marked ∧ ¬ ∃ d ∈ X.obj.left.marked, d ≫ f.hom.left.hom = e}
  have hex (j : J) := hmark j.val j.property.1 j.property.2
  choose σ hT hhorn hsharp hlong using hex
  have base_eq : f.hom.left.hom ≫ Y.obj.hom.hom = X.obj.hom.hom :=
    congrArg MarkedSSet.Hom.hom (Over.w f.hom)
  let b (j : J) := σ j ≫ X.obj.hom.hom
  have hb (j : J) (d : Δ[1] ⟶ Δ[2]) : d ∈ (sharp.obj Δ[2]).marked → d ≫ b j ∈ M := by
    intro _
    simpa only [b, Category.assoc, base_eq] using Y.property _ (hsharp j d)
  let cell (j : J) := MarkedOver.cell (markSubcomplexToSharp Λ[2, 1]) (b j) (hb j)
  let U (j : J) : MarkedOver M := (Arrow.mk (cell j)).left
  let V (j : J) : MarkedOver M := (Arrow.mk (cell j)).right
  let l (j : J) : U j ⟶ X := ObjectProperty.homMk (Over.homMk
    (⟨σ j, fun hd ↦ hhorn j _ hd⟩ : markSubcomplex Λ[2, 1] ⟶ X.obj.left)
    (MarkedSSet.hom_ext (Category.id_comp _).symm))
  let r (j : J) : V j ⟶ Y := ObjectProperty.homMk (Over.homMk
    (⟨σ j ≫ f.hom.left.hom, fun {_} _ ↦ hsharp j _⟩ :
      sharp.obj Δ[2] ⟶ Y.obj.left)
    (MarkedSSet.hom_ext (show (σ j ≫ f.hom.left.hom) ≫ Y.obj.hom.hom = b j by
      rw [Category.assoc, base_eq])))
  let t : ∐ U ⟶ ∐ V := Limits.Sigma.map cell
  let L : ∐ U ⟶ X := Sigma.desc l
  let R : ∐ V ⟶ Y := Sigma.desc r
  have comm : L ≫ f = t ≫ R := by
    apply Sigma.hom_ext
    intro j
    simp only [L, t, R, Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_comp_desc]
    apply MarkedOver.hom_ext
    exact (Category.id_comp _).symm
  have ht : patternAnodyne M T p t := by
    let η : Discrete.functor U ⟶ Discrete.functor V := Discrete.natTrans (fun j ↦ cell j.as)
    change patternAnodyne M T p (colimMap η)
    exact MorphismProperty.colimMap _ (fun j ↦ patternAnodyneGenerators_le (cell j.as)
      (patternAnodyneGenerators.triangle (b j.as) (hT j.as) (hb j.as)))
  refine (patternAnodyne M T p).of_isPushout ⟨⟨comm⟩, ⟨?_⟩⟩ ht
  have descComm (c : PushoutCocone L t) (j : J) :
      (l j ≫ c.inl).hom.left.hom = (cell j ≫ Sigma.ι V j ≫ c.inr).hom.left.hom := by
    have hj := congrArg (fun k ↦ Sigma.ι U j ≫ k) c.condition
    have hj' : l j ≫ c.inl = cell j ≫ Sigma.ι V j ≫ c.inr := by
      simpa only [L, t, Category.assoc, Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc] using hj
    exact congrArg (fun k ↦ k.hom.left.hom) hj'
  let desc (c : PushoutCocone L t) : Y ⟶ c.pt := ObjectProperty.homMk (Over.homMk
    (⟨inv f.hom.left.hom ≫ c.inl.hom.left.hom, fun {e} he ↦ by
      by_cases he' : ∃ d ∈ X.obj.left.marked, d ≫ f.hom.left.hom = e
      · obtain ⟨d, hd, rfl⟩ := he'
        rw [Category.assoc, IsIso.hom_inv_id_assoc]
        exact c.inl.hom.left.map_mem hd
      · let j : J := ⟨e, he, he'⟩
        have hj : stdSimplex.δ (1 : Fin 3) ≫ σ j ≫ f.hom.left.hom = e := hlong j
        rw [← hj, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc]
        rw [← Category.assoc]
        change stdSimplex.δ (1 : Fin 3) ≫ (l j ≫ c.inl).hom.left.hom ∈ c.pt.obj.left.marked
        rw [descComm c j]
        change stdSimplex.δ (1 : Fin 3) ≫ 𝟙 _ ≫ (Sigma.ι V j ≫ c.inr).hom.left.hom ∈ _
        rw [Category.id_comp]
        exact (Sigma.ι V j ≫ c.inr).hom.left.map_mem (mem_sharp_marked _ _)⟩ :
      Y.obj.left ⟶ c.pt.obj.left)
    (MarkedSSet.hom_ext (by
      have hw : c.inl.hom.left.hom ≫ c.pt.obj.hom.hom = X.obj.hom.hom :=
        congrArg MarkedSSet.Hom.hom (Over.w c.inl.hom)
      change inv f.hom.left.hom ≫ c.inl.hom.left.hom ≫ c.pt.obj.hom.hom = _
      rw [hw, ← base_eq, IsIso.inv_hom_id_assoc])))
  have left (c : PushoutCocone L t) : f ≫ desc c = c.inl := by
    apply MarkedOver.hom_ext
    exact IsIso.hom_inv_id_assoc _ _
  refine PushoutCocone.IsColimit.mk comm desc left (fun c ↦ ?_) (fun c m hm _ ↦ ?_)
  · apply Sigma.hom_ext
    intro j
    rw [Sigma.ι_comp_desc_assoc]
    apply MarkedOver.hom_ext
    change (σ j ≫ f.hom.left.hom) ≫ inv f.hom.left.hom ≫ c.inl.hom.left.hom =
      (Sigma.ι V j ≫ c.inr).hom.left.hom
    rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact (descComm c j).trans (Category.id_comp _)
  · apply MarkedOver.hom_ext
    apply (cancel_epi f.hom.left.hom).1
    exact congrArg (fun k ↦ k.hom.left.hom) (hm.trans (left c).symm)

/-- Taking the product with a change of marking does not change the underlying
simplicial set of the pushout-product. -/
private theorem pushoutProduct_underlying_isIso_right
    (hpq : IsCategoricalPattern (S ⨯ S') (prodSimplices M M') (prodSimplices T T')
      (prodPatternShape S S' K L) (prodPatternDiagram p q))
    {X Y : MarkedOver M} (f : X ⟶ Y) {X' Y' : MarkedOver M'} (g : X' ⟶ Y')
    [IsIso g.hom.left.hom] (P : externalProduct.PushoutObjObj f g) :
    IsIso P.ι.hom.left.hom := by
  let F := MarkedOver.underlying (prodSimplices M M')
  have := MarkedOver.underlying_isLeftAdjoint hpq.const_mem
  have H := P.isPushout.map F
  have key (Z : MarkedOver M) : IsIso (F.map (productMap (𝟙 Z) g)) := by
    change IsIso (((𝟙 Z.obj.left) ⊗ₘ g.hom.left).hom)
    rw [MarkedSSet.tensorHom_hom, MarkedSSet.id_hom]
    exact (tensorIso (Iso.refl _) (asIso g.hom.left.hom)).isIso_hom
  have : IsIso (F.map ((externalProduct.obj X).map g)) := key X
  have : IsIso (F.map P.inl) := H.isIso_inl_of_isIso
  have : IsIso (F.map ((externalProduct.obj Y).map g)) := key Y
  have h := congrArg F.map P.inl_ι
  rw [Functor.map_comp] at h
  have : IsIso (F.map P.inl ≫ F.map P.ι) := h.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left (F.map P.inl) (F.map P.ι)

/-- The two nonconstant edges marked in the source of a triangle generator. -/
private theorem markSubcomplex_innerHorn_edge
    (d : (Δ[1] : SSet.{u}) ⟶ Δ[2]) (hd : d ∈ (markSubcomplex Λ[2, 1]).marked) :
    (∃ x, d = SSet.const x) ∨ d = stdSimplex.δ 0 ∨ d = stdSimplex.δ 2 := by
  rcases hd with ⟨a, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨i, hi, hr⟩ :=
      (SSet.mem_horn_iff_notMem_range (SSet.yonedaEquiv (a ≫ Λ[2, 1].ι)) 1).1
        (SSet.yonedaEquiv a).property
    let b := SSet.yonedaEquiv (a ≫ Λ[2, 1].ι)
    generalize h₀ : b 0 = v₀
    generalize h₁ : b 1 = v₁
    have hle : v₀ ≤ v₁ := h₀ ▸ h₁ ▸ SSet.stdSimplex.monotone_apply b (by decide)
    have hn₀ : v₀ ≠ i := fun h ↦ hr ⟨0, h₀.trans h⟩
    have hn₁ : v₁ ≠ i := fun h ↦ hr ⟨1, h₁.trans h⟩
    by_cases hv : v₀ = v₁
    · exact .inl ⟨SSet.stdSimplex.obj₀Equiv.symm v₀, stdSimplex_edge_ext h₀ (h₁.trans hv.symm)⟩
    · have finite : ∀ i a b : Fin 3, a ≤ b → a ≠ i → b ≠ i → a ≠ b →
          i.succAbove 0 = a ∧ i.succAbove 1 = b := by decide
      have hf := finite i v₀ v₁ hle hn₀ hn₁ hv
      have he : a ≫ Λ[2, 1].ι = stdSimplex.δ i :=
        stdSimplex_edge_ext (h₀.trans hf.1.symm) (h₁.trans hf.2.symm)
      fin_cases i
      · exact .inr (.inl he)
      · exact (hi rfl).elim
      · exact .inr (.inr he)
  · exact .inl ⟨x, rfl⟩

/-- In A0 and A1 the new markings are attached by the triangles that first move
in the left factor and then in the right factor. -/
private theorem pushoutProduct_sharp_of_isIso
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) [IsIso f.hom.left.hom]
    (hY : ∀ e, e ∈ Y.obj.left.marked)
    (b : (Δ[1] : SSet.{u}) ⟶ S') (hb : ∀ e ∈ (sharp.obj Δ[1]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj f (MarkedOver.cell (flatToSharp.app Δ[1]) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  let g := MarkedOver.cell (flatToSharp.app Δ[1]) b hb
  have : IsIso g.hom.left.hom := inferInstanceAs (IsIso (𝟙 _))
  have hι : IsIso P.ι.hom.left.hom := pushoutProduct_underlying_isIso_right (hp.prod hq) f g P
  let eIso : P.pt.obj.left.obj ≅ Y.obj.left.obj ⊗ Δ[1] :=
    @asIso _ _ _ _ P.ι.hom.left.hom hι
  have hForward : eIso.hom ≫ prod.lift (fst Y.obj.left.obj Δ[1] ≫ Y.obj.hom.hom)
      (snd Y.obj.left.obj Δ[1] ≫ b) = P.pt.obj.hom.hom :=
    congrArg MarkedSSet.Hom.hom (Over.w P.ι.hom)
  have hinl : P.inl.hom.left.hom ≫ eIso.hom = 𝟙 (Y.obj.left.obj ⊗ Δ[1]) := by
    have hh := congrArg (fun k ↦ k.hom.left.hom) P.inl_ι
    change _ = ((𝟙 Y.obj.left) ⊗ₘ g.hom.left).hom at hh
    rw [MarkedSSet.tensorHom_hom, MarkedSSet.id_hom] at hh
    change P.inl.hom.left.hom ≫ eIso.hom = 𝟙 Y.obj.left.obj ⊗ₘ 𝟙 (Δ[1] : SSet.{u}) at hh
    exact hh.trans (tensorHom_id _ _)
  have hinr : P.inr.hom.left.hom ≫ eIso.hom = f.hom.left.hom ⊗ₘ 𝟙 _ := by
    have hh := congrArg (fun k ↦ k.hom.left.hom) P.inr_ι
    change _ = (f.hom.left ⊗ₘ 𝟙 (sharp.obj Δ[1])).hom at hh
    rw [MarkedSSet.tensorHom_hom, MarkedSSet.id_hom] at hh
    exact hh
  refine anodyne_of_triangle_markings (hp.prod hq) P.ι ?_
  intro e _ _
  let e₀ := e ≫ fst Y.obj.left.obj (Δ[1] : SSet.{u})
  let e₁ := e ≫ snd Y.obj.left.obj (Δ[1] : SSet.{u})
  let tri := lift (stdSimplex.σ (1 : Fin 2) ≫ e₀) (stdSimplex.σ (0 : Fin 2) ≫ e₁)
  have tri_fst : tri ≫ fst _ _ = stdSimplex.σ (1 : Fin 2) ≫ e₀ :=
    lift_fst _ _
  have tri_snd : tri ≫ snd _ _ = stdSimplex.σ (0 : Fin 2) ≫ e₁ :=
    lift_snd _ _
  have side_long : stdSimplex.δ (1 : Fin 3) ≫ tri = e := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tri_fst, ← Category.assoc]
      have h : (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) :
        (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ := by
        apply stdSimplex_edge_ext <;> rfl
      rw [h, Category.id_comp]
      rfl
    · rw [Category.assoc, tri_snd, ← Category.assoc]
      have h : (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) :
        (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ := by
        apply stdSimplex_edge_ext <;> rfl
      rw [h, Category.id_comp]
      rfl
  refine ⟨tri ≫ eIso.inv, ?_, ?_, ?_, ?_⟩
  · have key : (tri ≫ eIso.inv) ≫ P.pt.obj.hom.hom =
        tri ≫ prod.lift (fst Y.obj.left.obj Δ[1] ≫ Y.obj.hom.hom)
          (snd Y.obj.left.obj Δ[1] ≫ b) := by
      rw [Category.assoc, ← hForward, Iso.inv_hom_id_assoc]
    rw [key]
    refine (comp_lift_mem_prodSimplices_iff tri _ _).2 ⟨?_, ?_⟩
    · apply hp.2.1
      rw [← Category.assoc, tri_fst, Category.assoc, stdSimplex.yonedaEquiv_σ_comp]
      exact SSet.σ_mem_degenerate _ _ _
    · apply hq.2.1
      rw [← Category.assoc, tri_snd, Category.assoc, stdSimplex.yonedaEquiv_σ_comp]
      exact SSet.σ_mem_degenerate _ _ _
  · intro d hd
    obtain ⟨x, rfl⟩ | rfl | rfl := markSubcomplex_innerHorn_edge d hd
    · exact P.pt.obj.left.const_comp_mem x _
    · let edge := stdSimplex.δ (0 : Fin 3) ≫ tri
      let liftEdge := edge ≫ (inv f.hom.left.hom ⊗ₘ 𝟙 (Δ[1] : SSet.{u}))
      have marked : liftEdge ∈ (X.obj.left ⊗ sharp.obj Δ[1]).marked := by
        refine ⟨?_, trivial⟩
        have h : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) :
            (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
            SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
          apply stdSimplex_edge_ext <;> rfl
        have he₀ : edge ≫ fst _ _ = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ e₀ := by
          dsimp only [edge]
          rw [Category.assoc, tri_fst, ← Category.assoc, h]
        change liftEdge ≫ fst _ _ ∈ X.obj.left.marked
        dsimp only [liftEdge]
        rw [Category.assoc, tensorHom_fst, ← Category.assoc, he₀, Category.assoc]
        exact X.obj.left.const_comp_mem _ _
      have retract :
          (inv f.hom.left.hom ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
            (f.hom.left.hom ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) = 𝟙 _ := by
        rw [tensorHom_comp_tensorHom, IsIso.inv_hom_id, Category.id_comp, tensorHom_id,
          MonoidalCategory.id_whiskerRight]
      have eq : liftEdge ≫ P.inr.hom.left.hom = edge ≫ eIso.inv := by
        apply (cancel_mono eIso.hom).1
        calc
          _ = edge ≫ ((inv f.hom.left.hom ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
              (P.inr.hom.left.hom ≫ eIso.hom)) :=
            (Category.assoc _ _ _).trans (Category.assoc _ _ _)
          _ = edge := (congrArg (fun k ↦ edge ≫
            (inv f.hom.left.hom ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ k) hinr).trans
              ((congrArg (edge ≫ ·) retract).trans (Category.comp_id _))
          _ = _ := ((Category.assoc _ _ _).trans
            ((congrArg (edge ≫ ·) eIso.inv_hom_id).trans (Category.comp_id _))).symm
      exact (congrArg (· ∈ P.pt.obj.left.marked) (eq.trans (Category.assoc _ _ _))).mp
        (P.inr.hom.left.map_mem marked)
    · let edge := stdSimplex.δ (2 : Fin 3) ≫ tri
      have marked : edge ∈ (Y.obj.left ⊗ flat.obj Δ[1]).marked := by
        refine ⟨hY _, ?_⟩
        change (stdSimplex.δ (2 : Fin 3) ≫ tri) ≫ snd _ _ ∈ (flat.obj Δ[1]).marked
        rw [Category.assoc, tri_snd, ← Category.assoc]
        have h : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) :
            (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
            SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
          apply stdSimplex_edge_ext <;> rfl
        rw [h]
        exact (flat.obj Δ[1]).const_comp_mem _ _
      have eq : P.inl.hom.left.hom = eIso.inv := by
        apply (cancel_mono eIso.hom).1
        exact hinl.trans eIso.inv_hom_id.symm
      exact (congrArg (· ∈ P.pt.obj.left.marked)
        ((congrArg (edge ≫ ·) eq).trans (Category.assoc _ _ _))).mp (P.inl.hom.left.map_mem marked)
  · exact fun d ↦ ⟨hY _, trivial⟩
  · change stdSimplex.δ (1 : Fin 3) ≫ (tri ≫ eIso.inv) ≫ eIso.hom = e
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact side_long

/-- Case A0 against the interval marking. -/
private theorem pushoutProduct_triangle_sharp
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (a : (Δ[2] : SSet.{u}) ⟶ S) (ha : ∀ e ∈ (sharp.obj Δ[2]).marked, e ≫ a ∈ M)
    (b : (Δ[1] : SSet.{u}) ⟶ S') (hb : ∀ e ∈ (sharp.obj Δ[1]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj
      (MarkedOver.cell (markSubcomplexToSharp Λ[2, 1]) a ha)
      (MarkedOver.cell (flatToSharp.app Δ[1]) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  let f := MarkedOver.cell (markSubcomplexToSharp Λ[2, 1]) a ha
  have : IsIso f.hom.left.hom := inferInstanceAs (IsIso (𝟙 _))
  exact pushoutProduct_sharp_of_isIso hp hq f (fun _ ↦ trivial) b hb P

/-- Case A1 against the interval marking. -/
private theorem pushoutProduct_tetrahedron_sharp
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (a : collapsedTetrahedron.{u} ⟶ S)
    (ha : ∀ e ∈ (sharp.obj collapsedTetrahedron).marked, e ≫ a ∈ M)
    (b : (Δ[1] : SSet.{u}) ⟶ S') (hb : ∀ e ∈ (sharp.obj Δ[1]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj
      (MarkedOver.cell (flatToSharp.app collapsedTetrahedron) a ha)
      (MarkedOver.cell (flatToSharp.app Δ[1]) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  let f := MarkedOver.cell (flatToSharp.app collapsedTetrahedron) a ha
  have : IsIso f.hom.left.hom := inferInstanceAs (IsIso (𝟙 _))
  exact pushoutProduct_sharp_of_isIso hp hq f (fun _ ↦ trivial) b hb P


private def initialSquareSides (x y : Fin 2 × Fin 2) : Prop :=
  x.2 = y.2 ∨ (x.1 = 0 ∧ y.1 = 0)

private def initialSquareDiagonal (x y : Fin 2 × Fin 2) : Prop :=
  x.2 = y.2 ∨ x.1 = 0

private instance : DecidableRel initialSquareSides :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private instance : DecidableRel initialSquareDiagonal :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private abbrev initialSquareAddDiagonal : squareMarked.{u} initialSquareSides ⟶
    squareMarked initialSquareDiagonal :=
  squareMarkedHom fun _ _ h ↦ h.elim Or.inl (fun h ↦ Or.inr h.1)

/-- The first attachment for B0 marks the diagonal using the upper triangle of
the square. The second attachment uses the other triangle. -/
private theorem initialSquareAddDiagonal_anodyne
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (a : (Δ[1] : SSet.{u}) ⟶ S) (b : (Δ[1] : SSet.{u}) ⟶ S')
    (h : ∀ e ∈ (squareMarked.{u} initialSquareDiagonal).marked,
      e ≫ prod.lift (fst Δ[1] Δ[1] ≫ a) (snd Δ[1] Δ[1] ≫ b) ∈ prodSimplices M M') :
    productAnodyne (T := T) (T' := T') p q
      (MarkedOver.cell initialSquareAddDiagonal _ h) := by
  let c := prod.lift (fst Δ[1] Δ[1] ≫ a) (snd Δ[1] Δ[1] ≫ b)
  let f := MarkedOver.cell initialSquareAddDiagonal c h
  have : IsIso f.hom.left.hom := inferInstanceAs (IsIso (𝟙 _))
  refine anodyne_of_triangle_markings (hp.prod hq) f ?_
  intro e he he'
  have hs : ¬ initialSquareSides (squareVertex e 0) (squareVertex e 1) :=
    fun h ↦ he' ⟨e, Or.inl h, Category.comp_id _⟩
  have hm : initialSquareDiagonal (squareVertex e 0) (squareVertex e 1) := by
    rcases he with he | ⟨x, hx⟩
    · exact he
    · exact (he' ⟨e, Or.inr ⟨x, hx⟩, Category.comp_id _⟩).elim
  have finite : ∀ x y, x ≤ y → initialSquareDiagonal x y → ¬ initialSquareSides x y →
      x = (0, 0) ∧ y = (1, 1) := by decide
  obtain ⟨h₀, h₁⟩ := finite _ _ (squareVertex_le e) hm hs
  let σ := squareTriangle.{u} squareUpper
  have long : stdSimplex.δ (1 : Fin 3) ≫ σ = e := square_edge_ext h₀.symm h₁.symm
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · change σ ≫ 𝟙 _ ≫ c ∈ prodSimplices T T'
    rw [Category.id_comp]
    refine (comp_lift_mem_prodSimplices_iff σ _ _).2 ⟨?_, ?_⟩
    · have key : σ ≫ fst Δ[1] Δ[1] = stdSimplex.σ (0 : Fin 2) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro i
        fin_cases i <;> rfl
      apply hp.2.1
      rw [← Category.assoc, key, stdSimplex.yonedaEquiv_σ_comp]
      exact SSet.σ_mem_degenerate _ _ _
    · have key : σ ≫ snd Δ[1] Δ[1] = stdSimplex.σ (1 : Fin 2) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro i
        fin_cases i <;> rfl
      apply hq.2.1
      rw [← Category.assoc, key, stdSimplex.yonedaEquiv_σ_comp]
      exact SSet.σ_mem_degenerate _ _ _
  · intro d hd
    obtain ⟨x, rfl⟩ | rfl | rfl := markSubcomplex_innerHorn_edge d hd
    · exact (squareMarked initialSquareSides).const_comp_mem x σ
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
  · intro d
    change d ≫ σ ≫ 𝟙 _ ∈ (squareMarked initialSquareDiagonal).marked
    rw [Category.comp_id]
    refine Or.inl ?_
    change initialSquareDiagonal (squareUpper (SSet.yonedaEquiv d 0))
      (squareUpper (SSet.yonedaEquiv d 1))
    have finite : ∀ i j : Fin 3, i ≤ j → initialSquareDiagonal (squareUpper i) (squareUpper j) :=
      by decide
    exact finite _ _ (stdSimplex.monotone_apply _ (Fin.zero_le _))
  · change stdSimplex.δ (1 : Fin 3) ≫ σ ≫ 𝟙 _ = e
    simpa only [Category.comp_id] using long


/-- Before the first B1 attachment, edges come from the flat interval product
or the product of the cone base with the sharp interval. -/
private abbrev sharpProductSource {U V : SSet.{u}} (j : U ⟶ V) : MarkedSSet.{u} :=
  ofEdges (V ⊗ Δ[1]) {e | (e ≫ snd V Δ[1] ∈ (flat.obj Δ[1]).marked) ∨
    ∃ d : Δ[1] ⟶ U ⊗ Δ[1], d ≫ (j ⊗ₘ 𝟙 Δ[1]) = e}

/-- After the first B1 attachment every edge ending over the cone base is marked. -/
private abbrev sharpProductIntermediate {U V : SSet.{u}} (j : U ⟶ V) : MarkedSSet.{u} :=
  ofEdges (V ⊗ Δ[1]) {e | (e ≫ snd V Δ[1] ∈ (flat.obj Δ[1]).marked) ∨
    ∃ x : Δ[0] ⟶ U, x ≫ j = stdSimplex.δ (0 : Fin 2) ≫ e ≫ fst V Δ[1]}

private def sharpProductMarking {U V : SSet.{u}} (j : U ⟶ V) :
    sharpProductSource j ⟶ sharpProductIntermediate j :=
  ofEdgesLift _ _ (𝟙 _) (by
    intro e h
    rw [Category.comp_id]
    rcases h with he | ⟨d, rfl⟩
    · exact Or.inl (Or.inl he)
    · refine Or.inl (Or.inr ⟨stdSimplex.δ (0 : Fin 2) ≫ d ≫ fst U Δ[1], ?_⟩)
      simp only [Category.assoc, tensorHom_fst])

private theorem triangle_edge_cases (d : (Δ[1] : SSet.{u}) ⟶ Δ[2]) :
    (∃ x, d = SSet.const x) ∨ ∃ i : Fin 3, d = stdSimplex.δ i := by
  let x := SSet.yonedaEquiv d 0
  let y := SSet.yonedaEquiv d 1
  have hle : x ≤ y := SSet.stdSimplex.monotone_apply _ (Fin.zero_le _)
  by_cases h : x = y
  · exact Or.inl ⟨stdSimplex.obj₀Equiv.symm x, stdSimplex_edge_ext rfl h.symm⟩
  · have finite : ∀ x y : Fin 3, x ≤ y → x ≠ y →
        ∃ i : Fin 3, i.succAbove 0 = x ∧ i.succAbove 1 = y := by decide
    obtain ⟨i, hx, hy⟩ := finite x y hle h
    exact Or.inr ⟨i, stdSimplex_edge_ext hx.symm hy.symm⟩

/-- The first attachment for B1 applies to the cone inclusion, with a triangle
for each newly marked edge ending over the cone base. -/
private theorem sharpProductMarking_anodyne
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {U V : SSet.{u}} (j : U ⟶ V) (a : V ⟶ S) (b : (Δ[1] : SSet.{u}) ⟶ S')
    (h : ∀ e ∈ (sharpProductIntermediate j).marked,
      e ≫ prod.lift (fst V Δ[1] ≫ a) (snd V Δ[1] ≫ b) ∈ prodSimplices M M') :
    productAnodyne (T := T) (T' := T') p q (MarkedOver.cell (sharpProductMarking j) _ h) := by
  let c := prod.lift (fst V Δ[1] ≫ a) (snd V Δ[1] ≫ b)
  let f := MarkedOver.cell (sharpProductMarking j) c h
  have : IsIso f.hom.left.hom := inferInstanceAs (IsIso (𝟙 _))
  refine anodyne_of_triangle_markings (hp.prod hq) f ?_
  intro e he he'
  have not_original : ¬ e ∈ (sharpProductSource j).marked :=
    fun h ↦ he' ⟨e, h, Category.comp_id _⟩
  have covers : ∃ x : Δ[0] ⟶ U, x ≫ j = stdSimplex.δ (0 : Fin 2) ≫ e ≫ fst V Δ[1] := by
    rcases he with (h | h) | h
    · exact (not_original (Or.inl (Or.inl h))).elim
    · exact h
    · exact (not_original (Or.inr h)).elim
  obtain ⟨x, hx⟩ := covers
  let e₀ := e ≫ fst V Δ[1]
  let e₁ := e ≫ snd V Δ[1]
  let σ := lift (stdSimplex.σ (1 : Fin 2) ≫ e₀) (stdSimplex.σ (0 : Fin 2) ≫ e₁)
  have σ₀ : σ ≫ fst _ _ = stdSimplex.σ (1 : Fin 2) ≫ e₀ := lift_fst _ _
  have σ₁ : σ ≫ snd _ _ = stdSimplex.σ (0 : Fin 2) ≫ e₁ := lift_snd _ _
  have identityEdge (i : Fin 2) :
      (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ i : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      𝟙 _ := by
    fin_cases i <;> exact stdSimplex_edge_ext rfl rfl
  have long : stdSimplex.δ (1 : Fin 3) ≫ σ = e := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, σ₀, ← Category.assoc, identityEdge, Category.id_comp]
    · rw [Category.assoc, σ₁, ← Category.assoc, identityEdge, Category.id_comp]
  have short₂ : stdSimplex.δ (2 : Fin 3) ≫ σ ∈ (sharpProductSource j).marked := by
    refine Or.inl (Or.inl ?_)
    rw [Category.assoc, σ₁, ← Category.assoc]
    have key : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) :
        (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := stdSimplex_edge_ext rfl rfl
    rw [key]
    exact (flat.obj Δ[1]).const_comp_mem _ _
  have short₀ : stdSimplex.δ (0 : Fin 3) ≫ σ ∈ (sharpProductSource j).marked := by
    refine Or.inl (Or.inr ⟨lift (stdSimplex.σ (0 : Fin 1) ≫ x) e₁, ?_⟩)
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst]
      rw [← Category.assoc (lift _ _), lift_fst, Category.assoc, hx, σ₀]
      have key : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) :
          (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := stdSimplex_edge_ext rfl rfl
      change stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ e₀ =
        stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫ e₀
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ e₀) key.symm).trans (Category.assoc _ _ _))
    · simp only [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd, σ₁]
      have key : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) :
          (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ := stdSimplex_edge_ext rfl rfl
      rw [← Category.assoc, key, Category.id_comp]
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · change σ ≫ 𝟙 _ ≫ c ∈ prodSimplices T T'
    rw [Category.id_comp]
    refine (comp_lift_mem_prodSimplices_iff σ _ _).2 ⟨?_, ?_⟩
    · apply hp.2.1
      rw [← Category.assoc, σ₀, Category.assoc, stdSimplex.yonedaEquiv_σ_comp]
      exact SSet.σ_mem_degenerate _ _ _
    · apply hq.2.1
      rw [← Category.assoc, σ₁, Category.assoc, stdSimplex.yonedaEquiv_σ_comp]
      exact SSet.σ_mem_degenerate _ _ _
  · intro d hd
    obtain ⟨x, rfl⟩ | rfl | rfl := markSubcomplex_innerHorn_edge d hd
    · exact (sharpProductSource j).const_comp_mem x _
    · exact short₀
    · exact short₂
  · intro d
    change d ≫ σ ≫ 𝟙 _ ∈ (sharpProductIntermediate j).marked
    rw [Category.comp_id]
    obtain ⟨x, rfl⟩ | ⟨i, rfl⟩ := triangle_edge_cases d
    · exact (sharpProductIntermediate j).const_comp_mem x _
    · have pass (e : Δ[1] ⟶ V ⊗ Δ[1]) (he : e ∈ (sharpProductSource j).marked) :
          e ∈ (sharpProductIntermediate j).marked := by
        have hh := (sharpProductMarking j).map_mem he
        change e ≫ 𝟙 _ ∈ (sharpProductIntermediate j).marked at hh
        simpa only [Category.comp_id] using hh
      fin_cases i
      · exact pass _ short₀
      · exact long.symm ▸ he
      · exact pass _ short₂
  · change stdSimplex.δ (1 : Fin 3) ≫ σ ≫ 𝟙 _ = e
    simpa only [Category.comp_id] using long


private abbrev SurjectiveOnMarkedEdges {X Y : MarkedSSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ e ∈ Y.marked, ∃ d ∈ X.marked, d ≫ f.hom = e

private theorem markedOver_isIso_of_marked_surjective {X Y : MarkedOver M}
    (f : X ⟶ Y) [IsIso f.hom.left.hom] (h : SurjectiveOnMarkedEdges f.hom.left) :
    IsIso f := by
  let F := MarkedOver.forgetBase M
  let e := asIso f.hom.left.hom
  let g : Y.obj.left ⟶ X.obj.left := ⟨e.inv, fun {d} hd ↦ by
    obtain ⟨c, hc, rfl⟩ := h d hd
    change (c ≫ e.hom) ≫ e.inv ∈ X.obj.left.marked
    rw [Category.assoc, e.hom_inv_id, Category.comp_id]
    exact hc⟩
  have : IsIso (F.map f) := ⟨⟨g, MarkedSSet.hom_ext e.hom_inv_id,
    MarkedSSet.hom_ext e.inv_hom_id⟩⟩
  exact isIso_of_reflects_iso f F

private theorem surjectiveOnMarkedEdges_tensorHom {U V X Y : MarkedSSet.{u}}
    {f : U ⟶ V} {g : X ⟶ Y} (hf : SurjectiveOnMarkedEdges f) (hg : SurjectiveOnMarkedEdges g) :
    SurjectiveOnMarkedEdges (f ⊗ₘ g) := by
  intro e he
  obtain ⟨d₀, hd₀, h₀⟩ := hf _ he.1
  obtain ⟨d₁, hd₁, h₁⟩ := hg _ he.2
  let d := lift d₀ d₁
  have hd : d ∈ (U ⊗ X).marked := ⟨(lift_fst d₀ d₁).symm ▸ hd₀, (lift_snd d₀ d₁).symm ▸ hd₁⟩
  refine ⟨d, hd, (congrArg (d ≫ ·) (MarkedSSet.tensorHom_hom f g)).trans ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · change (d ≫ (f.hom ⊗ₘ g.hom)) ≫ fst V.obj Y.obj = _
    dsimp only [d]
    rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, h₀]
  · change (d ≫ (f.hom ⊗ₘ g.hom)) ≫ snd V.obj Y.obj = _
    dsimp only [d]
    rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, h₁]

private theorem surjectiveOnMarkedEdges_comp {U V W : MarkedSSet.{u}}
    {f : U ⟶ V} {g : V ⟶ W} (hf : SurjectiveOnMarkedEdges (f ≫ g)) :
    SurjectiveOnMarkedEdges g := by
  intro e he
  obtain ⟨d, hd, h⟩ := hf e he
  exact ⟨d ≫ f.hom, f.map_mem hd, (Category.assoc _ _ _).trans h⟩

private theorem surjectiveOnMarkedEdges_id (X : MarkedSSet.{u}) :
    SurjectiveOnMarkedEdges (𝟙 X) :=
  fun e he ↦ ⟨e, he, Category.comp_id _⟩

/-- Case C uses surjectivity on the marked edges in the left factor.
The right injection of the pushout supplies a marked preimage of each target edge. -/
private theorem pushoutProduct_isIso_of_right_marking
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) (hf : SurjectiveOnMarkedEdges f.hom.left)
    {X' Y' : MarkedOver M'} (g : X' ⟶ Y') [IsIso g.hom.left.hom]
    (P : externalProduct.PushoutObjObj f g) : IsIso P.ι := by
  have : IsIso P.ι.hom.left.hom :=
    pushoutProduct_underlying_isIso_right (hp.prod hq) f g P
  apply markedOver_isIso_of_marked_surjective
  apply surjectiveOnMarkedEdges_comp (f := P.inr.hom.left)
  have h := congrArg (fun k ↦ k.hom.left) P.inr_ι
  change P.inr.hom.left ≫ P.ι.hom.left = f.hom.left ⊗ₘ 𝟙 Y'.obj.left at h
  exact h.symm ▸ surjectiveOnMarkedEdges_tensorHom hf (surjectiveOnMarkedEdges_id _)

/-- After applying the forgetful functor, an isomorphism on the left variable
also induces an isomorphism on the underlying pushout-product. -/
private theorem pushoutProduct_underlying_isIso_left
    (hpq : IsCategoricalPattern (S ⨯ S') (prodSimplices M M') (prodSimplices T T')
      (prodPatternShape S S' K L) (prodPatternDiagram p q))
    {X Y : MarkedOver M} (f : X ⟶ Y) [IsIso f.hom.left.hom]
    {X' Y' : MarkedOver M'} (g : X' ⟶ Y') (P : externalProduct.PushoutObjObj f g) :
    IsIso P.ι.hom.left.hom := by
  let F := MarkedOver.underlying (prodSimplices M M')
  have := MarkedOver.underlying_isLeftAdjoint hpq.const_mem
  have H := P.isPushout.map F
  have key (Z : MarkedOver M') : IsIso (F.map (productMap f (𝟙 Z))) := by
    change IsIso ((f.hom.left ⊗ₘ 𝟙 Z.obj.left).hom)
    rw [MarkedSSet.tensorHom_hom, MarkedSSet.id_hom]
    exact (tensorIso (asIso f.hom.left.hom) (Iso.refl _)).isIso_hom
  have : IsIso (F.map ((externalProduct.map f).app X')) := key X'
  have : IsIso (F.map P.inr) := H.isIso_inr_of_isIso
  have : IsIso (F.map ((externalProduct.map f).app Y')) := key Y'
  have h := congrArg F.map P.inr_ι
  rw [Functor.map_comp] at h
  have : IsIso (F.map P.inr ≫ F.map P.ι) := h.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left (F.map P.inr) (F.map P.ι)

/-- The positive-dimensional cases A′0 and A′1 have a surjective marked
boundary inclusion in the second factor. -/
private theorem pushoutProduct_isIso_of_left_marking
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) [IsIso f.hom.left.hom]
    {X' Y' : MarkedOver M'} (g : X' ⟶ Y') (hg : SurjectiveOnMarkedEdges g.hom.left)
    (P : externalProduct.PushoutObjObj f g) : IsIso P.ι := by
  have : IsIso P.ι.hom.left.hom :=
    pushoutProduct_underlying_isIso_left (hp.prod hq) f g P
  apply markedOver_isIso_of_marked_surjective
  apply surjectiveOnMarkedEdges_comp (f := P.inl.hom.left)
  have h := congrArg (fun k ↦ k.hom.left) P.inl_ι
  change P.inl.hom.left ≫ P.ι.hom.left = 𝟙 Y.obj.left ⊗ₘ g.hom.left at h
  exact h.symm ▸ surjectiveOnMarkedEdges_tensorHom (surjectiveOnMarkedEdges_id _) hg

private theorem flatMap_surjectiveOnMarkedEdges_of_vertices {U V : SSet.{u}}
    (j : U ⟶ V) (hj : Function.Surjective (j.app (Opposite.op ⦋0⦌))) :
    SurjectiveOnMarkedEdges (flat.map j) := by
  intro e he
  obtain ⟨x, rfl⟩ := he
  obtain ⟨y, rfl⟩ := hj x
  exact ⟨SSet.const y, (flat.obj U).const_mem y, SSet.const_comp _ _⟩

private theorem surjectiveOnMarkedEdges_flatBoundarySucc (m : ℕ) :
    SurjectiveOnMarkedEdges (flat.map (SSet.boundary.{u} (m + 1)).ι) :=
  flatMap_surjectiveOnMarkedEdges_of_vertices _ (exists_boundary_ι_app_eq m)

private theorem comapHom_surjectiveOnMarkedEdges {U : SSet.{u}} (V : MarkedSSet.{u})
    (j : U ⟶ V.obj) (lift : ∀ e ∈ V.marked, ∃ d, d ≫ j = e) :
    SurjectiveOnMarkedEdges (V.comapHom j) := by
  intro e he
  obtain ⟨d, rfl⟩ := lift e he
  exact ⟨d, he, rfl⟩

private theorem outerHorn_surjectiveOnMarkedEdges (n : ℕ) :
    SurjectiveOnMarkedEdges
      ((ofEdges (Δ[n + 2] : SSet.{u}) {stdSimplexInitialEdge (n + 1)}).comapHom Λ[n + 2, 0].ι) := by
  apply comapHom_surjectiveOnMarkedEdges
  intro e he
  rcases he with he | ⟨x, rfl⟩
  · obtain rfl : e = stdSimplexInitialEdge (n + 1) := he
    exact HigherAlgebra.exists_horn_initialEdge n
  · obtain ⟨y, rfl⟩ := exists_horn_ι_app_eq (0 : Fin (n + 3)) x
    exact ⟨SSet.const y, SSet.const_comp _ _⟩

private theorem joinBoundary_surjectiveOnMarkedEdges (n : ℕ) (U : SSet.{u}) :
    SurjectiveOnMarkedEdges
      ((ofEdges _ (Set.range fun e : Δ[1] ⟶ simplicialLeftCone U ↦
        e ≫ lastVertexCone (n + 1) U)).comapHom
          ((simplicialJoinFixedRight U).map ∂Δ[n + 1].ι)) := by
  apply comapHom_surjectiveOnMarkedEdges
  intro e he
  rcases he with ⟨d, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨d ≫ HigherAlgebra.boundaryCone n U,
      (Category.assoc _ _ _).trans (congrArg (d ≫ ·) (HigherAlgebra.boundaryCone_map_ι n U))⟩
  · let i : (∂Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 1] := (∂Δ[n + 1]).ι
    let j := (simplicialJoinFixedRight U).map i
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := simplicialJoin_vertex_mem_range _ _ x
    · obtain ⟨y, hy⟩ := exists_boundary_ι_app_eq n x
      let z := (simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) U).app _ y
      refine ⟨SSet.const z, (SSet.const_comp z j).trans (congrArg SSet.const ?_)⟩
      have hn := simplicialJoinInl_naturality i (𝟙 U)
      have hh := ConcreteCategory.congr_hom (NatTrans.congr_app hn (Opposite.op ⦋0⦌)) y
      change j.app _ z = (simplicialJoinInl Δ[n + 1] U).app _ (i.app _ y) at hh
      rw [show i.app _ y = x from hy] at hh
      exact hh
    · let z := (simplicialJoinInr (∂Δ[n + 1] : SSet.{u}) U).app _ x
      refine ⟨SSet.const z, (SSet.const_comp z j).trans (congrArg SSet.const ?_)⟩
      have hn := simplicialJoinInr_naturality i (𝟙 U)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hn (Opposite.op ⦋0⦌)) x

private theorem pushoutProduct_C_sharp
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) (hf : SurjectiveOnMarkedEdges f.hom.left)
    (b : (Δ[1] : SSet.{u}) ⟶ S') (hb : ∀ e ∈ (sharp.obj Δ[1]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj f (MarkedOver.cell (flatToSharp.app Δ[1]) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  let g := MarkedOver.cell (flatToSharp.app Δ[1]) b hb
  have : IsIso g.hom.left.hom := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso P.ι := pushoutProduct_isIso_of_right_marking hp hq f hf g P
  exact (productAnodyne (T := T) (T' := T') p q).of_isIso P.ι

/-- Case C0 against the interval marking. -/
private theorem pushoutProduct_outerHorn_sharp
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (n : ℕ) (a : Δ[n + 2] ⟶ S)
    (ha : ∀ e ∈ (ofEdges (Δ[n + 2] : SSet.{u}) {stdSimplexInitialEdge (n + 1)}).marked,
      e ≫ a ∈ M)
    (b : (Δ[1] : SSet.{u}) ⟶ S') (hb : ∀ e ∈ (sharp.obj Δ[1]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj
      (MarkedOver.cell ((ofEdges _ {stdSimplexInitialEdge (n + 1)}).comapHom Λ[n + 2, 0].ι) a ha)
      (MarkedOver.cell (flatToSharp.app Δ[1]) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι :=
  pushoutProduct_C_sharp hp hq _ (outerHorn_surjectiveOnMarkedEdges n) b hb P

/-- Case C1 against the interval marking. -/
private theorem pushoutProduct_innerHorn_sharp
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (n : ℕ) (k : Fin (n + 1)) (h₀ : 0 < k) (hn : k < Fin.last n)
    (a : Δ[n] ⟶ S) (ha : ∀ e ∈ (flat.obj Δ[n]).marked, e ≫ a ∈ M)
    (b : (Δ[1] : SSet.{u}) ⟶ S') (hb : ∀ e ∈ (sharp.obj Δ[1]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj (MarkedOver.cell (flat.map Λ[n, k].ι) a ha)
      (MarkedOver.cell (flatToSharp.app Δ[1]) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
    have h₀' : 0 < k.val := h₀
    have hn' : k.val < n := hn
    exact ⟨n - 2, by omega⟩
  exact pushoutProduct_C_sharp hp hq _ (flatMap_surjectiveOnMarkedEdges_of_vertices _
    (exists_horn_ι_app_eq k)) b hb P

/-- Case C2 against the interval marking. -/
private theorem pushoutProduct_join_sharp
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (n : ℕ) (α : A) (a : simplicialJoin Δ[n + 1] (K α) ⟶ S)
    (ha : ∀ e ∈ (ofEdges _ (Set.range fun d : Δ[1] ⟶ simplicialLeftCone (K α) ↦
      d ≫ lastVertexCone (n + 1) (K α))).marked, e ≫ a ∈ M)
    (b : (Δ[1] : SSet.{u}) ⟶ S') (hb : ∀ e ∈ (sharp.obj Δ[1]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj
      (MarkedOver.cell ((ofEdges _ (Set.range fun d : Δ[1] ⟶ simplicialLeftCone (K α) ↦
        d ≫ lastVertexCone (n + 1) (K α))).comapHom
          ((simplicialJoinFixedRight (K α)).map ∂Δ[n + 1].ι)) a ha)
      (MarkedOver.cell (flatToSharp.app Δ[1]) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι :=
  pushoutProduct_C_sharp hp hq _ (joinBoundary_surjectiveOnMarkedEdges n (K α)) b hb P

/-- Cases A′0 and A′1 against a positive-dimensional boundary inclusion. -/
private theorem pushoutProduct_marking_boundary_succ
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) [IsIso f.hom.left.hom]
    (m : ℕ) (b : (Δ[m + 1] : SSet.{u}) ⟶ S')
    (hb : ∀ e ∈ (flat.obj Δ[m + 1]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj f (MarkedOver.cell (flat.map ∂Δ[m + 1].ι) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  have : IsIso P.ι := pushoutProduct_isIso_of_left_marking hp hq f _
    (surjectiveOnMarkedEdges_flatBoundarySucc m) P
  exact (productAnodyne (T := T) (T' := T') p q).of_isIso P.ι


private def markedOverIsoOfUnderlying {X Y : MarkedOver M}
    (e : X.obj.left ≅ Y.obj.left)
    (h : e.hom.hom ≫ Y.obj.hom.hom = X.obj.hom.hom) : X ≅ Y :=
  ObjectProperty.isoMk _ (Over.isoMk e (MarkedSSet.hom_ext h))

private def arrowIsoOfMarkedIso {X Y X' Y' : MarkedOver M}
    {f : X ⟶ Y} {g : X' ⟶ Y'}
    (e : Arrow.mk f.hom.left ≅ Arrow.mk g.hom.left)
    (h : e.hom.right.hom ≫ Y'.obj.hom.hom = Y.obj.hom.hom) :
    Arrow.mk f ≅ Arrow.mk g := by
  have hw := congrArg MarkedSSet.Hom.hom e.hom.w
  have hX : (Arrow.leftFunc.mapIso e).hom.hom ≫ X'.obj.hom.hom = X.obj.hom.hom := by
    have hf : f.hom.left.hom ≫ Y.obj.hom.hom = X.obj.hom.hom :=
      congrArg MarkedSSet.Hom.hom (Over.w f.hom)
    have hg : g.hom.left.hom ≫ Y'.obj.hom.hom = X'.obj.hom.hom :=
      congrArg MarkedSSet.Hom.hom (Over.w g.hom)
    change e.hom.left.hom ≫ X'.obj.hom.hom = _
    change e.hom.left.hom ≫ g.hom.left.hom = f.hom.left.hom ≫ e.hom.right.hom at hw
    rw [← hg, ← Category.assoc, hw, Category.assoc, h, hf]
  refine Arrow.isoMk (markedOverIsoOfUnderlying (Arrow.leftFunc.mapIso e) hX)
    (markedOverIsoOfUnderlying (Arrow.rightFunc.mapIso e) h) ?_
  exact MarkedOver.hom_ext hw

private theorem pushoutProduct_iff_of_choice
    {X Y : MarkedOver M} (f : X ⟶ Y) {X' Y' : MarkedOver M'} (g : X' ⟶ Y')
    (P Q : externalProduct.PushoutObjObj f g) :
    productAnodyne (T := T) (T' := T') p q P.ι ↔
      productAnodyne (T := T) (T' := T') p q Q.ι := by
  let e := P.isPushout.isoIsPushout _ _ Q.isPushout
  refine (productAnodyne (T := T) (T' := T') p q).arrow_mk_iso_iff
    (Arrow.isoMk e (Iso.refl _) ?_)
  change e.hom ≫ Q.ι = P.ι ≫ 𝟙 _
  apply P.hom_ext
  · rw [← Category.assoc, P.isPushout.inl_isoIsPushout_hom, Q.inl_ι]
    simp only [Category.comp_id, P.inl_ι]
  · rw [← Category.assoc, P.isPushout.inr_isoIsPushout_hom, Q.inr_ι]
    simp only [Category.comp_id, P.inr_ι]

private theorem markBaseConstant {D : SSet.{u}} (b : D ⟶ S) (c : S' _⦋0⦌)
    (e : Δ[1] ⟶ D) (he : e ≫ b ∈ M)
    (hq : IsCategoricalPattern S' M' T' L q) :
    e ≫ prod.lift b (SSet.const c) ∈ prodSimplices M M' :=
  (comp_lift_mem_prodSimplices_iff _ _ _).2 ⟨he, by rw [SSet.comp_const]; exact hq.const_mem _⟩

private theorem triangleBaseConstant {D : SSet.{u}} (b : D ⟶ S) (c : S' _⦋0⦌)
    (σ : Δ[2] ⟶ D) (hσ : σ ≫ b ∈ T)
    (hq : IsCategoricalPattern S' M' T' L q) :
    σ ≫ prod.lift b (SSet.const c) ∈ prodSimplices T T' := by
  refine (comp_lift_mem_prodSimplices_iff _ _ _).2 ⟨hσ, ?_⟩
  rw [SSet.comp_const]
  exact hq.2.1 _ ⟨0, by decide, SimplexCategory.const _ _ 0, c, rfl⟩

private abbrev markedPoint (hq : IsCategoricalPattern S' M' T' L q) (x : S' _⦋0⦌) :
    MarkedOver M' :=
  ⟨MarkedSSetOver.mk (flat.obj Δ[0]) (SSet.const x), fun e _ ↦ by
    change e ≫ SSet.const x ∈ M'
    rw [SSet.comp_const]
    exact hq.const_mem _⟩

private def prodTerminalIso (X Y : MarkedSSet.{u}) (h : IsTerminal Y) : X ⊗ Y ≅ X where
  hom := fst X Y
  inv := lift (𝟙 X) (h.from X)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
    · exact h.hom_ext _ _
  inv_hom_id := lift_fst _ _

private theorem productPoint_cell_anodyne
    (hq : IsCategoricalPattern S' M' T' L q)
    {U V : MarkedSSet.{u}} (j : U ⟶ V) (a : V.obj ⟶ S) (ha : ∀ e ∈ V.marked, e ≫ a ∈ M)
    (x : S' _⦋0⦌)
    (hj : productAnodyne (T := T) (T' := T') p q
      (MarkedOver.cell j (prod.lift a (SSet.const x))
        (fun e he ↦ markBaseConstant a x e (ha e he) hq))) :
    productAnodyne (T := T) (T' := T') p q (productMap (MarkedOver.cell j a ha) (𝟙 (markedPoint hq x))) := by
  let f := productMap (MarkedOver.cell j a ha) (𝟙 (markedPoint hq x))
  let g := MarkedOver.cell j (prod.lift a (SSet.const x))
    (fun e he ↦ markBaseConstant a x e (ha e he) hq)
  let e : Arrow.mk f.hom.left ≅ Arrow.mk g.hom.left := Arrow.isoMk
    (prodTerminalIso U (flat.obj Δ[0]) isTerminalFlatStdSimplexZero)
    (prodTerminalIso V (flat.obj Δ[0]) isTerminalFlatStdSimplexZero)
    (tensorHom_fst j (𝟙 (flat.obj Δ[0]))).symm
  refine ((productAnodyne (T := T) (T' := T') p q).arrow_mk_iso_iff
    (arrowIsoOfMarkedIso e ?_)).2 hj
  change (fst V (flat.obj Δ[0])).hom ≫ prod.lift a (SSet.const x) =
    prod.lift ((fst V (flat.obj Δ[0])).hom ≫ a)
      ((snd V (flat.obj Δ[0])).hom ≫ SSet.const x)
  apply prod.hom_ext
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst]
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd, SSet.comp_const, SSet.comp_const]

private theorem productPoint_generator
    (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) (hf : patternAnodyneGenerators M T p f)
    (x : S' _⦋0⦌) :
    productAnodyne (T := T) (T' := T') p q (productMap f (𝟙 (markedPoint hq x))) := by
  cases hf with
  | triangle a ht ha =>
    apply productPoint_cell_anodyne
    apply patternAnodyneGenerators_le
    refine .triangle _ ?_ _
    have key := triangleBaseConstant a x (𝟙 (Δ[2] : SSet.{u}))
      (by simpa only [Category.id_comp] using ht) hq
    simpa only [Category.id_comp] using key
  | tetrahedron a ht ha =>
    apply productPoint_cell_anodyne
    apply patternAnodyneGenerators_le
    exact .tetrahedron _ (fun σ ↦ triangleBaseConstant a x σ (ht σ) hq) _
  | edge a ha =>
    apply productPoint_cell_anodyne
    exact patternAnodyneGenerators_le _ (.edge _ _)
  | cone α ha =>
    apply productPoint_cell_anodyne
    apply patternAnodyneGenerators_le
    let i : (A × S' _⦋0⦌) ⊕ (S _⦋0⦌ × B) := Sum.inl (α, x)
    exact patternAnodyneGenerators.cone i _
  | outerHorn n a ht ha =>
    apply productPoint_cell_anodyne
    apply patternAnodyneGenerators_le
    exact .outerHorn n _ (triangleBaseConstant a x _ ht hq) _
  | innerHorn n k h₀ hn a ha =>
    apply productPoint_cell_anodyne
    exact patternAnodyneGenerators_le _ (.innerHorn n k h₀ hn _ _)
  | join n α a he ha =>
    apply productPoint_cell_anodyne
    apply patternAnodyneGenerators_le
    let i : (A × S' _⦋0⦌) ⊕ (S _⦋0⦌ × B) := Sum.inl (α, x)
    let d : simplicialJoin Δ[n + 1] (K α) ⟶ S ⨯ S' := prod.lift a (SSet.const x)
    have hh : lastVertexCone (n + 1) (K α) ≫ d = prod.lift (p α) (SSet.const x) := by
      apply prod.hom_ext
      · dsimp only [d]
        rw [Category.assoc, prod.lift_fst, prod.lift_fst]
        exact he
      · dsimp only [d]
        rw [Category.assoc, prod.lift_snd, prod.lift_snd, SSet.comp_const]
    exact @patternAnodyneGenerators.join (S ⨯ S') (prodSimplices M M') (prodSimplices T T') _
      (prodPatternShape S S' K L) (prodPatternDiagram p q) n i d hh _

/-- A zero-dimensional boundary gives the original generator over the product
with the selected vertex. -/
private theorem pushoutProduct_generator_boundary_zero
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) (hf : patternAnodyneGenerators M T p f)
    (b : (Δ[0] : SSet.{u}) ⟶ S') (hb : ∀ e ∈ (flat.obj Δ[0]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj f (MarkedOver.cell (flat.map ∂Δ[0].ι) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  obtain ⟨x, rfl⟩ : ∃ x : S' _⦋0⦌, SSet.const x = b :=
    ⟨SSet.yonedaEquiv b, SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)⟩
  let g := MarkedOver.cell (flat.map ∂Δ[0].ι) (SSet.const x) hb
  have hinit : IsInitial (Arrow.mk g).left :=
    IsInitial.isInitialOfObj (MarkedOver.forgetBase M') _ isInitialFlatBoundaryZero
  have hprod := hp.prod hq
  have := preservesColimits_productLeft hq.const_mem hprod.const_mem X
  have := preservesColimits_productLeft hq.const_mem hprod.const_mem Y
  let Q := Functor.PushoutObjObj.ofIsInitialRight externalProduct f g hinit
  exact (pushoutProduct_iff_of_choice f g P Q).2 (productPoint_generator hq f hf x)


/-- A span of marked inclusions with induced markings has the induced marking
on the union product. -/
private noncomputable def markedUnionCorner {U V X Y : MarkedSSet.{u}}
    (f : U ⟶ V) (g : X ⟶ Y) [Mono f.hom] [Mono g.hom]
    (hf : ∀ e : Δ[1] ⟶ U.obj, e ≫ f.hom ∈ V.marked → e ∈ U.marked)
    (hg : ∀ e : Δ[1] ⟶ X.obj, e ≫ g.hom ∈ Y.marked → e ∈ X.marked) :
    (curriedTensor MarkedSSet.{u}).PushoutObjObj f g := by
  let A := Subcomplex.range f.hom
  let B := Subcomplex.range g.hom
  let D := A.unionProd B
  let l := V.obj ◁ Subcomplex.toRange g.hom ≫ Subcomplex.unionProd.ι₁ A B
  let r := Subcomplex.toRange f.hom ▷ Y.obj ≫ Subcomplex.unionProd.ι₂ A B
  have hl : l ≫ D.ι = (V ◁ g).hom := by rw [whiskerLeft_hom]; rfl
  have hr : r ≫ D.ι = (f ▷ Y).hom := by rw [whiskerRight_hom]; rfl
  let l' : V ⊗ X ⟶ (V ⊗ Y).comap D.ι :=
    ⟨l, fun {d} hd ↦ by
      change (d ≫ l) ≫ D.ι ∈ (V ⊗ Y).marked
      exact (congrArg (· ∈ (V ⊗ Y).marked) ((Category.assoc _ _ _).trans
        (congrArg (d ≫ ·) hl))).mpr ((V ◁ g).map_mem hd)⟩
  let r' : U ⊗ Y ⟶ (V ⊗ Y).comap D.ι :=
    ⟨r, fun {d} hd ↦ by
      change (d ≫ r) ≫ D.ι ∈ (V ⊗ Y).marked
      exact (congrArg (· ∈ (V ⊗ Y).marked) ((Category.assoc _ _ _).trans
        (congrArg (d ≫ ·) hr))).mpr ((f ▷ Y).map_mem hd)⟩
  refine ⟨_, l', r', ?_, (V ⊗ Y).comapHom D.ι, MarkedSSet.hom_ext hl, MarkedSSet.hom_ext hr⟩
  change IsPushout (f ▷ X) (U ◁ g) l' r'
  apply MarkedSSet.isPushout_of_isPushout_hom
  · rw [whiskerRight_hom, whiskerLeft_hom]
    exact (Subcomplex.unionProd.isPushout A B).of_iso'
      (tensorIso (asIso (Subcomplex.toRange f.hom)) (asIso (Subcomplex.toRange g.hom)))
      (whiskerLeftIso V.obj (asIso (Subcomplex.toRange g.hom)))
      (whiskerRightIso (asIso (Subcomplex.toRange f.hom)) Y.obj) (Iso.refl _) rfl rfl rfl rfl
  · intro e he
    let t := e ≫ D.ι
    have ht : SSet.yonedaEquiv t ∈ D.obj (Opposite.op ⦋1⦌) := by
      rw [SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv e).property
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 ht with hx | hx
    · change SSet.yonedaEquiv (t ≫ snd V.obj Y.obj) ∈ B.obj _ at hx
      obtain ⟨z, hz⟩ := hx
      let d₁ := SSet.yonedaEquiv.symm z
      have h₁ : d₁ ≫ g.hom = t ≫ snd V.obj Y.obj :=
        SSet.yonedaEquiv.injective (by
          rw [SSet.yonedaEquiv_comp]
          simpa only [d₁, Equiv.apply_symm_apply] using hz)
      let d := lift (t ≫ fst V.obj Y.obj) d₁
      have hd : d ∈ (V ⊗ X).marked := by
        refine ⟨?_, ?_⟩
        · change d ≫ fst _ _ ∈ V.marked
          rw [lift_fst]
          exact he.1
        · change d ≫ snd _ _ ∈ X.marked
          rw [lift_snd]
          exact hg _ (h₁.symm ▸ he.2)
      refine Or.inl ⟨d, hd, (cancel_mono D.ι).1 ?_⟩
      change (d ≫ l) ≫ D.ι = t
      rw [Category.assoc, hl, whiskerLeft_hom]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd, h₁]
    · change SSet.yonedaEquiv (t ≫ fst V.obj Y.obj) ∈ A.obj _ at hx
      obtain ⟨z, hz⟩ := hx
      let d₀ := SSet.yonedaEquiv.symm z
      have h₀ : d₀ ≫ f.hom = t ≫ fst V.obj Y.obj :=
        SSet.yonedaEquiv.injective (by
          rw [SSet.yonedaEquiv_comp]
          simpa only [d₀, Equiv.apply_symm_apply] using hz)
      let d := lift d₀ (t ≫ snd V.obj Y.obj)
      have hd : d ∈ (U ⊗ Y).marked := by
        refine ⟨?_, ?_⟩
        · change d ≫ fst _ _ ∈ U.marked
          rw [lift_fst]
          exact hf _ (h₀.symm ▸ he.1)
        · change d ≫ snd _ _ ∈ Y.marked
          rw [lift_snd]
          exact he.2
      refine Or.inr (Or.inl ⟨d, hd, (cancel_mono D.ι).1 ?_⟩)
      change (d ≫ r) ≫ D.ι = t
      rw [Category.assoc, hr, whiskerRight_hom]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst, h₀]
      · rw [Category.assoc, whiskerRight_snd, lift_snd]

private theorem flatMap_reflectsMarks {U V : SSet.{u}} (i : U ⟶ V) [Mono i]
    (e : Δ[1] ⟶ U) (h : e ≫ i ∈ (flat.obj V).marked) : e ∈ (flat.obj U).marked := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, (eq_const_of_comp_eq_const i hx.symm).symm⟩

/-- Compare any marked pushout choice with the one used in the patterned slice. -/
private theorem markedCorner_anodyne_iff
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) {X' Y' : MarkedOver M'} (g : X' ⟶ Y')
    (P : externalProduct.PushoutObjObj f g)
    (Q : (curriedTensor MarkedSSet.{u}).PushoutObjObj f.hom.left g.hom.left)    : productAnodyne (T := T) (T' := T') p q P.ι ↔
      productAnodyne (T := T) (T' := T') p q
        (MarkedOver.cell Q.ι (productBase Y Y') (productObj Y Y').property) := by
  let F := MarkedOver.forgetBase (prodSimplices M M')
  have := MarkedOver.forgetBase_isLeftAdjoint (hp.prod hq).const_mem
  let Q' : (curriedTensor MarkedSSet.{u}).PushoutObjObj f.hom.left g.hom.left := by
    refine ⟨F.obj P.pt, F.map P.inl, F.map P.inr, ?_, F.map P.ι, ?_, ?_⟩
    · have H := P.isPushout.map F
      change IsPushout (f.hom.left ⊗ₘ 𝟙 X'.obj.left) (𝟙 X.obj.left ⊗ₘ g.hom.left) _ _ at H
      exact H
    · have H := congrArg F.map P.inl_ι
      rw [Functor.map_comp] at H
      exact H
    · have H := congrArg F.map P.inr_ι
      rw [Functor.map_comp] at H
      exact H
  let e := Q'.isPushout.isoIsPushout _ _ Q.isPushout
  have hc : e.hom ≫ Q.ι = F.map P.ι := by
    apply Q'.hom_ext
    · rw [← Category.assoc, Q'.isPushout.inl_isoIsPushout_hom, Q.inl_ι, Q'.inl_ι]
    · rw [← Category.assoc, Q'.isPushout.inr_isoIsPushout_hom, Q.inr_ι, Q'.inr_ι]
  let i := MarkedOver.cell Q.ι (productBase Y Y') (productObj Y Y').property
  let e' : Arrow.mk P.ι.hom.left ≅ Arrow.mk i.hom.left := Arrow.isoMk e (Iso.refl _) (by
    change e.hom ≫ Q.ι = F.map P.ι ≫ 𝟙 _
    exact hc.trans (Category.comp_id _).symm)
  exact (productAnodyne (T := T) (T' := T') p q).arrow_mk_iso_iff
    (arrowIsoOfMarkedIso e' (Category.id_comp _))

private theorem anodyne_of_markedCorner
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) {X' Y' : MarkedOver M'} (g : X' ⟶ Y')
    (P : externalProduct.PushoutObjObj f g)
    (Q : (curriedTensor MarkedSSet.{u}).PushoutObjObj f.hom.left g.hom.left)
    (h : productAnodyne (T := T) (T' := T') p q
      (MarkedOver.cell Q.ι (productBase Y Y') (productObj Y Y').property)) :
    productAnodyne (T := T) (T' := T') p q P.ι :=
  (markedCorner_anodyne_iff hp hq f g P Q).2 h

private theorem range_initialVertex :
    Subcomplex.range (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      initialEndpoint := by
  rw [stdSimplex.range_δ, initialEndpoint]
  congr 1

private abbrev prismLongEdge (m : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[m + 1] :=
  SSet.yonedaEquiv.symm (stdSimplex.edge (m + 1) 0 (Fin.last _) (Fin.zero_le _))

private theorem patternPrism_triangle_fst (m : ℕ) :
    PatternPrism.triangle.{u} m ≫ fst Δ[m + 1] Δ[1] = stdSimplex.σ (0 : Fin 2) ≫ prismLongEdge m := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

private theorem patternPrism_triangle_snd (m : ℕ) :
    PatternPrism.triangle.{u} m ≫ snd Δ[m + 1] Δ[1] = stdSimplex.σ (1 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

/-- Case B′0, using the initial prism over the flat boundary pair. -/
private theorem pushoutProduct_edge_boundary
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (a : (Δ[1] : SSet.{u}) ⟶ S) (ha : ∀ e ∈ (sharp.obj Δ[1]).marked, e ≫ a ∈ M)
    (m : ℕ) (b : (Δ[m] : SSet.{u}) ⟶ S') (hb : ∀ e ∈ (flat.obj Δ[m]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj
      (MarkedOver.cell (sharp.map (stdSimplex.δ (1 : Fin 2))) a ha)
      (MarkedOver.cell (flat.map ∂Δ[m].ι) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  let f := MarkedOver.cell (sharp.map (stdSimplex.δ (1 : Fin 2))) a ha
  let g := MarkedOver.cell (flat.map ∂Δ[m].ι) b hb
  let c := prod.lift (fst Δ[1] Δ[m] ≫ a) (snd Δ[1] Δ[m] ≫ b)
  have : Mono f.hom.left.hom := inferInstanceAs (Mono (stdSimplex.δ (1 : Fin 2)))
  have : Mono g.hom.left.hom := inferInstanceAs (Mono ∂Δ[m].ι)
  apply anodyne_of_markedCorner hp hq f g P
    (markedUnionCorner f.hom.left g.hom.left (fun _ _ ↦ trivial) (flatMap_reflectsMarks _))
  have hv (x : (Δ[m] : SSet.{u}) _⦋0⦌) :
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ c ∈ prodSimplices M M' := by
    refine (comp_lift_mem_prodSimplices_iff _ _ _).2 ⟨?_, ?_⟩
    · rw [← Category.assoc, lift_fst, Category.id_comp]
      exact (Category.id_comp a) ▸ ha (𝟙 _) trivial
    · rw [← Category.assoc, lift_snd, SSet.const_comp]
      exact hq.const_mem _
  have ht : PatternPrism.Triangles (∂Δ[m]) ((β_ Δ[m] Δ[1]).hom ≫ c) (prodSimplices T T') := by
    intro n σ _
    have h₀ : (PatternPrism.triangle n ≫ σ ▷ Δ[1] ≫ (β_ Δ[m] Δ[1]).hom) ≫ fst Δ[1] Δ[m] =
        stdSimplex.σ (1 : Fin 2) := by
      simp only [Category.assoc, braiding_hom_fst, whiskerRight_snd]
      exact patternPrism_triangle_snd n
    have h₁ : (PatternPrism.triangle n ≫ σ ▷ Δ[1] ≫ (β_ Δ[m] Δ[1]).hom) ≫ snd Δ[1] Δ[m] =
        stdSimplex.σ (0 : Fin 2) ≫ prismLongEdge n ≫ σ := by
      simp only [Category.assoc, braiding_hom_snd, whiskerRight_fst]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ σ) (patternPrism_triangle_fst n)).trans (Category.assoc _ _ _))
    rw [← Category.assoc (σ ▷ Δ[1]), ← Category.assoc (PatternPrism.triangle n)]
    refine (comp_lift_mem_prodSimplices_iff _ _ _).2 ⟨?_, ?_⟩
    · apply hp.2.1
      rw [← Category.assoc, h₀, stdSimplex.yonedaEquiv_σ_comp]
      exact SSet.σ_mem_degenerate _ _ _
    · apply hq.2.1
      rw [← Category.assoc, h₁, Category.assoc, stdSimplex.yonedaEquiv_σ_comp]
      exact SSet.σ_mem_degenerate _ _ _
  have H := PatternPrism.flatPrismLeft (p := prodPatternDiagram p q) (hp.prod hq) ∂Δ[m] c hv ht
  change productAnodyne (T := T) (T' := T') p q
    (MarkedOver.cell ((sharp.obj Δ[1] ⊗ flat.obj Δ[m]).comapHom
      ((Subcomplex.range (stdSimplex.δ (1 : Fin 2))).unionProd
        (Subcomplex.range ∂Δ[m].ι)).ι) c _)
  have hm : Subcomplex.range (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι = ∂Δ[m] :=
    Subfunctor.range_ι _
  erw [range_initialVertex, hm]
  exact H


private abbrev firstEdgeMarked (n : ℕ) : MarkedSSet.{u} :=
  ofEdges (Δ[n + 2] : SSet.{u}) {stdSimplexInitialEdge (n + 1)}

private abbrev firstHornFold (n : ℕ) : (Δ[n + 2] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 2] :=
  HornPrism.retraction (HornPrism.leftHornFold (0 : Fin (n + 2)))

private abbrev firstHornSection (n : ℕ) : (Δ[n + 2] : SSet.{u}) ⟶ Δ[n + 2] ⊗ Δ[1] :=
  HornPrism.section_ (OrderHom.const (Fin (n + 3)) (1 : Fin 2))

private theorem firstHornFold_vertex (n : ℕ) (d : ℕ)
    (z : (Δ[d] : SSet.{u}) ⟶ Δ[n + 2] ⊗ Δ[1]) (i : Fin (d + 1)) :
    SSet.yonedaEquiv (z ≫ firstHornFold n) i =
      if SSet.yonedaEquiv (z ≫ snd Δ[n + 2] Δ[1]) i = 0 ∧
          SSet.yonedaEquiv (z ≫ fst Δ[n + 2] Δ[1]) i = 1 then 0
      else SSet.yonedaEquiv (z ≫ fst Δ[n + 2] Δ[1]) i := by
  rw [SSet.yonedaEquiv_comp, HornPrism.retraction_app, HornPrism.leftHornFold_apply]
  rfl

private theorem firstHornFold_preservesMarks (n : ℕ)
    (e : (Δ[1] : SSet.{u}) ⟶ Δ[n + 2] ⊗ Δ[1])
    (he : e ∈ (firstEdgeMarked n ⊗ sharp.obj Δ[1]).marked) :
    e ≫ firstHornFold n ∈ (firstEdgeMarked n).marked := by
  let a := e ≫ fst (Δ[n + 2] : SSet.{u}) Δ[1]
  let r := e ≫ firstHornFold n
  have vert (i : Fin 2) : SSet.yonedaEquiv r i = 0 ∨
      SSet.yonedaEquiv r i = SSet.yonedaEquiv a i := by
    rw [firstHornFold_vertex]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have markedIfSmall (h₀ : (SSet.yonedaEquiv r 0).val ≤ 1)
      (h₁ : (SSet.yonedaEquiv r 1).val ≤ 1) : r ∈ (firstEdgeMarked n).marked := by
    let a₀ := SSet.yonedaEquiv r 0
    let a₁ := SSet.yonedaEquiv r 1
    have hle : a₀.val ≤ a₁.val := stdSimplex.monotone_apply _ (Fin.zero_le _)
    by_cases h : a₀ = a₁
    · exact Or.inr ⟨stdSimplex.obj₀Equiv.symm a₀, stdSimplex_edge_ext rfl h⟩
    · have hn : a₀.val ≠ a₁.val := fun e ↦ h (Fin.ext e)
      have he₀ : a₀ = 0 := Fin.ext (by
        dsimp only [a₀, a₁] at hle hn ⊢
        simp only [Fin.val_zero]
        omega)
      have he₁ : a₁ = 1 := Fin.ext (by
        dsimp only [a₀, a₁] at hle hn ⊢
        simp only [Fin.val_one]
        omega)
      refine Or.inl ?_
      change r = stdSimplexInitialEdge (n + 1)
      rw [stdSimplexInitialEdge_eq]
      exact stdSimplex_edge_ext he₀ he₁
  have ha' : a ∈ (firstEdgeMarked n).marked := he.1
  rcases ha' with h | ⟨x, hx⟩
  · have ha : a = stdSimplexInitialEdge (n + 1) := h
    have hSmall (i : Fin 2) : (SSet.yonedaEquiv a i).val ≤ 1 := by
      rw [ha, stdSimplexInitialEdge_eq, Equiv.apply_symm_apply]
      fin_cases i
      · change (0 : Fin (n + 3)).val ≤ 1
        simp
      · change (1 : Fin (n + 3)).val ≤ 1
        simp
    exact markedIfSmall ((vert 0).elim (fun h ↦ h ▸ Nat.zero_le 1) (fun h ↦ h.symm ▸ hSmall 0))
      ((vert 1).elim (fun h ↦ h ▸ Nat.zero_le 1) (fun h ↦ h.symm ▸ hSmall 1))
  · by_cases h : x 0 = 1
    · have ha (i : Fin 2) : SSet.yonedaEquiv a i = 1 := by rw [← hx]; exact h
      exact markedIfSmall ((vert 0).elim (fun h ↦ h ▸ Nat.zero_le 1)
        (fun q ↦ q.trans (ha 0) ▸ le_rfl)) ((vert 1).elim (fun h ↦ h ▸ Nat.zero_le 1)
          (fun q ↦ q.trans (ha 1) ▸ le_rfl))
    · have eq (i : Fin 2) : SSet.yonedaEquiv r i = x 0 := by
        rw [firstHornFold_vertex]
        change (if _ ∧ SSet.yonedaEquiv a i = 1 then 0 else SSet.yonedaEquiv a i) = _
        simp only [← hx]
        change (if _ ∧ x 0 = 1 then 0 else x 0) = _
        simp [h]
      exact Or.inr ⟨x, stdSimplex_edge_ext (eq 0).symm (eq 1).symm⟩

/-- The printed C′0 retraction with the first simplex edge marked in both
its original simplex and the prism. -/
private noncomputable def outerMarkedPrismRetract (n : ℕ) :
    RetractArrow ((firstEdgeMarked n).comapHom Λ[n + 2, 0].ι)
      (((firstEdgeMarked n) ⊗ sharp.obj Δ[1]).comapHom
        ((Λ[n + 2, 0]).unionProd initialEndpoint).ι) := by
  let s : firstEdgeMarked n ⟶ firstEdgeMarked n ⊗ sharp.obj Δ[1] :=
    ⟨firstHornSection n, fun {e} he ↦ ⟨by
      change (e ≫ firstHornSection n) ≫ fst _ _ ∈ (firstEdgeMarked n).marked
      rw [Category.assoc, HornPrism.section_fst, Category.comp_id]
      exact he, trivial⟩⟩
  let r : firstEdgeMarked n ⊗ sharp.obj Δ[1] ⟶ firstEdgeMarked n :=
    ⟨firstHornFold n, fun {e} he ↦ firstHornFold_preservesMarks n e he⟩
  refine MarkedSSet.comapRetractArrowOfSection
    (s := s) (r := r) (MarkedSSet.hom_ext (HornPrism.section_retraction_leftHornFold 0)) ?_ ?_
  · exact HornPrism.range_le_unionProd _ _ (HornPrism.section_fst _)
  · exact HornPrism.range_retraction_leftHornFold_le (0 : Fin (n + 2))

private def cellSquare {U V X Y : MarkedSSet.{u}} {i : U ⟶ V} {j : X ⟶ Y}
    (sq : Arrow.mk i ⟶ Arrow.mk j)
    {a : V.obj ⟶ S} {b : Y.obj ⟶ S} (h : sq.right.hom ≫ b = a)
    (ha : ∀ e ∈ V.marked, e ≫ a ∈ M) (hb : ∀ e ∈ Y.marked, e ≫ b ∈ M) :
    Arrow.mk (MarkedOver.cell i a ha) ⟶ Arrow.mk (MarkedOver.cell j b hb) := by
  have hl : sq.left.hom ≫ j.hom = i.hom ≫ sq.right.hom :=
    congrArg MarkedSSet.Hom.hom sq.w
  exact Arrow.homMk
    (ObjectProperty.homMk (Over.homMk sq.left (MarkedSSet.hom_ext (by
      change sq.left.hom ≫ j.hom ≫ b = i.hom ≫ a
      rw [← Category.assoc, hl, Category.assoc, h]))))
    (ObjectProperty.homMk (Over.homMk sq.right (MarkedSSet.hom_ext h)))
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w))

private def cellRetract {U V X Y : MarkedSSet.{u}} {i : U ⟶ V} {j : X ⟶ Y}
    (R : RetractArrow i j)
    {a : V.obj ⟶ S} {b : Y.obj ⟶ S} (h : R.r.right.hom ≫ a = b)
    (ha : ∀ e ∈ V.marked, e ≫ a ∈ M) (hb : ∀ e ∈ Y.marked, e ≫ b ∈ M) :
    RetractArrow (MarkedOver.cell i a ha) (MarkedOver.cell j b hb) := by
  have hRight := congrArg (fun k ↦ k.right.hom) R.retract
  have hLeft := congrArg (fun k ↦ k.left.hom) R.retract
  have h' : R.i.right.hom ≫ b = a := by
    change R.i.right.hom ≫ R.r.right.hom = 𝟙 V.obj at hRight
    rw [← h, ← Category.assoc, hRight]
    exact Category.id_comp _
  refine ⟨cellSquare R.i h' ha hb, cellSquare R.r h hb ha, ?_⟩
  apply Arrow.hom_ext
  · exact MarkedOver.hom_ext hLeft
  · exact MarkedOver.hom_ext hRight

private theorem productAnodyne_of_retract_left
    {X₀ Y₀ X₁ Y₁ : MarkedOver M} {f₀ : X₀ ⟶ Y₀} {f₁ : X₁ ⟶ Y₁}
    (r : RetractArrow f₀ f₁) {X' Y' : MarkedOver M'} (g : X' ⟶ Y')
    (P₀ : externalProduct.PushoutObjObj f₀ g) (P₁ : externalProduct.PushoutObjObj f₁ g)
    (h : productAnodyne (T := T) (T' := T') p q P₁.ι) :
    productAnodyne (T := T) (T' := T') p q P₀.ι := by
  let i : Arrow.mk P₀.ι ⟶ Arrow.mk P₁.ι :=
    Functor.PushoutObjObj.mapArrowLeft (f₁ := Arrow.mk f₀) (f₁' := Arrow.mk f₁)
      (f₂ := Arrow.mk g) P₀ P₁ r.i
  let s : Arrow.mk P₁.ι ⟶ Arrow.mk P₀.ι :=
    Functor.PushoutObjObj.mapArrowLeft (f₁ := Arrow.mk f₁) (f₁' := Arrow.mk f₀)
      (f₂ := Arrow.mk g) P₁ P₀ r.r
  refine (productAnodyne (T := T) (T' := T') p q).of_retract ⟨i, s, ?_⟩ h
  dsimp only [i, s]
  rw [Functor.PushoutObjObj.mapArrowLeft_comp, r.retract, Functor.PushoutObjObj.mapArrowLeft_id]

private def markShuffle (X Y Z : MarkedSSet.{u}) : (X ⊗ Y) ⊗ Z ≅ (X ⊗ Z) ⊗ Y where
  hom := ⟨{
    app := fun _ ↦ ↾fun x ↦ ((x.1.1, x.2), x.1.2)
    naturality := fun _ _ _ ↦ rfl },
    fun he ↦ ⟨⟨he.1.1, he.2⟩, he.1.2⟩⟩
  inv := ⟨{
    app := fun _ ↦ ↾fun x ↦ ((x.1.1, x.2), x.1.2)
    naturality := fun _ _ _ ↦ rfl },
    fun he ↦ ⟨⟨he.1.1, he.2⟩, he.1.2⟩⟩
  hom_inv_id := MarkedSSet.hom_ext (by ext _ : 1; exact ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl))
  inv_hom_id := MarkedSSet.hom_ext (by ext _ : 1; exact ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl))

private noncomputable def restrictMarkedIso {X Y : MarkedSSet.{u}}
    (e : X ≅ Y) (A : X.obj.Subcomplex) (B : Y.obj.Subcomplex)
    (h : Subcomplex.range (A.ι ≫ e.hom.hom) ≤ B)
    (h' : Subcomplex.range (B.ι ≫ e.inv.hom) ≤ A) :
    Arrow.mk (X.comapHom A.ι) ≅ Arrow.mk (Y.comapHom B.ι) := by
  let f : X.comap A.ι ⟶ Y.comap B.ι := ⟨B.lift _ h, fun {d} hd ↦ by
    change (d ≫ B.lift _ h) ≫ B.ι ∈ Y.marked
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc]
    exact e.hom.map_mem hd⟩
  let g : Y.comap B.ι ⟶ X.comap A.ι := ⟨A.lift _ h', fun {d} hd ↦ by
    change (d ≫ A.lift _ h') ≫ A.ι ∈ X.marked
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc]
    exact e.inv.map_mem hd⟩
  have he : e.hom.hom ≫ e.inv.hom = 𝟙 _ := congrArg MarkedSSet.Hom.hom e.hom_inv_id
  have he' : e.inv.hom ≫ e.hom.hom = 𝟙 _ := congrArg MarkedSSet.Hom.hom e.inv_hom_id
  let i : X.comap A.ι ≅ Y.comap B.ι :=
    ⟨f, g, MarkedSSet.hom_ext ((cancel_mono A.ι).1 (by
      change (B.lift _ h ≫ A.lift _ h') ≫ A.ι = 𝟙 _ ≫ A.ι
      rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
        Category.assoc, he, Category.comp_id, Category.id_comp])),
      MarkedSSet.hom_ext ((cancel_mono B.ι).1 (by
      change (A.lift _ h' ≫ B.lift _ h) ≫ B.ι = 𝟙 _ ≫ B.ι
      rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
        Category.assoc, he', Category.comp_id, Category.id_comp]))⟩
  exact Arrow.isoMk i e (MarkedSSet.hom_ext (Subcomplex.lift_ι _ h))

/-- Reassociate and exchange the interval and parameter in the marked prism. -/
private noncomputable def markShufflePrism (X Y : MarkedSSet.{u})
    (A : X.obj.Subcomplex) (B : Y.obj.Subcomplex) :
    Arrow.mk (((X ⊗ sharp.obj Δ[1]) ⊗ Y).comapHom
        (((A.unionProd initialEndpoint).unionProd B).ι)) ≅
      Arrow.mk (((X ⊗ Y) ⊗ sharp.obj Δ[1]).comapHom
        (((A.unionProd B).unionProd initialEndpoint).ι)) := by
  refine restrictMarkedIso (markShuffle X (sharp.obj Δ[1]) Y) _ _ ?_ ?_
  · rintro d _ ⟨x, rfl⟩
    obtain ⟨n⟩ := d
    obtain ⟨⟨⟨a, i⟩, b⟩, h⟩ := x
    change ((a, b), i) ∈ ((A.unionProd B).unionProd initialEndpoint).obj _
    change ((a, i), b) ∈ ((A.unionProd initialEndpoint).unionProd B).obj _ at h
    refine (Subcomplex.mem_unionProd_iff (A.unionProd B) initialEndpoint ((a, b), i)).2 ?_
    rcases (Subcomplex.mem_unionProd_iff (A.unionProd initialEndpoint) B ((a, i), b)).1 h with
      hb | hai
    · exact Or.inr ((Subcomplex.mem_unionProd_iff A B (a, b)).2 (Or.inl hb))
    · rcases (Subcomplex.mem_unionProd_iff A initialEndpoint (a, i)).1 hai with hi | ha
      · exact Or.inl hi
      · exact Or.inr ((Subcomplex.mem_unionProd_iff A B (a, b)).2 (Or.inr ha))
  · rintro d _ ⟨x, rfl⟩
    obtain ⟨n⟩ := d
    obtain ⟨⟨⟨a, b⟩, i⟩, h⟩ := x
    change ((a, i), b) ∈ ((A.unionProd initialEndpoint).unionProd B).obj _
    change ((a, b), i) ∈ ((A.unionProd B).unionProd initialEndpoint).obj _ at h
    refine (Subcomplex.mem_unionProd_iff (A.unionProd initialEndpoint) B ((a, i), b)).2 ?_
    rcases (Subcomplex.mem_unionProd_iff (A.unionProd B) initialEndpoint ((a, b), i)).1 h with
      hi | hab
    · exact Or.inr ((Subcomplex.mem_unionProd_iff A initialEndpoint (a, i)).2 (Or.inl hi))
    · rcases (Subcomplex.mem_unionProd_iff A B (a, b)).1 hab with hb | ha
      · exact Or.inl hb
      · exact Or.inr ((Subcomplex.mem_unionProd_iff A initialEndpoint (a, i)).2 (Or.inr ha))


private theorem foldTriangle_mem
    (hp : IsCategoricalPattern S M T K p)
    (n : ℕ) (a : (Δ[n + 2] : SSet.{u}) ⟶ S)
    (ha : stdSimplexOuterTriangle n ≫ a ∈ T)
    (z : (Δ[2] : SSet.{u}) ⟶ Δ[n + 2] ⊗ Δ[1])
    (d : (Δ[1] : SSet.{u}) ⟶ Δ[n + 2])
    (hfst : z ≫ fst _ _ = stdSimplex.σ (0 : Fin 2) ≫ d)
    (hsnd : z ≫ snd _ _ = stdSimplex.σ (1 : Fin 2))
    (h₀ : (SSet.yonedaEquiv d 0).val ≤ 1)
    (h₁ : SSet.yonedaEquiv d 1 = Fin.last _) :
    z ≫ firstHornFold n ≫ a ∈ T := by
  have value (i : Fin 3) := firstHornFold_vertex n 2 z i
  rw [hfst, hsnd, stdSimplex.yonedaEquiv_σ_comp] at value
  have f0 : SSet.yonedaEquiv (z ≫ firstHornFold n) 0 = 0 := by
    have h : SSet.yonedaEquiv d 0 = 0 ∨ SSet.yonedaEquiv d 0 = 1 := by
      have h := show (SSet.yonedaEquiv d 0).val = 0 ∨
          (SSet.yonedaEquiv d 0).val = 1 by omega
      exact h.elim (fun h ↦ Or.inl (Fin.ext h)) (fun h ↦ Or.inr (Fin.ext h))
    change _ = 0
    rw [value]
    change (if (0 : Fin 2) = 0 ∧ SSet.yonedaEquiv d 0 = 1 then 0 else
      SSet.yonedaEquiv d 0) = _
    rcases h with h | h <;> simp [h]
  have f1 : SSet.yonedaEquiv (z ≫ firstHornFold n) 1 = SSet.yonedaEquiv d 0 := by
    rw [value]
    change (if (1 : Fin 2) = 0 ∧ SSet.yonedaEquiv d 0 = 1 then 0 else
      SSet.yonedaEquiv d 0) = _
    simp
  have f2 : SSet.yonedaEquiv (z ≫ firstHornFold n) 2 = Fin.last _ := by
    rw [value]
    change (if (1 : Fin 2) = 0 ∧ SSet.yonedaEquiv d 1 = 1 then 0 else
      SSet.yonedaEquiv d 1) = _
    simpa using h₁
  by_cases hv : SSet.yonedaEquiv d 0 = 0
  · have hEqual : z ≫ firstHornFold n = stdSimplex.σ (0 : Fin 2) ≫ prismLongEdge (n + 1) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i
      · exact f0
      · exact f1.trans hv
      · exact f2
    rw [← Category.assoc, hEqual, Category.assoc]
    apply hp.2.1
    rw [stdSimplex.yonedaEquiv_σ_comp]
    exact SSet.σ_mem_degenerate _ _ _
  · have hu : SSet.yonedaEquiv d 0 = 1 := by
      apply Fin.ext
      have hn : (SSet.yonedaEquiv d 0).val ≠ 0 := fun h ↦ hv (Fin.ext h)
      simp only [Fin.val_one]
      omega
    have hEqual : z ≫ firstHornFold n = stdSimplexOuterTriangle n := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      fin_cases i
      · exact f0
      · exact f1.trans hu
      · exact f2
    rw [← Category.assoc, hEqual]
    exact ha

private theorem outsideOuterHorn_vertices (n d : ℕ)
    (σ : (Δ[d + 1] : SSet.{u}) ⟶ Δ[n + 2])
    (h : SSet.yonedaEquiv σ ∉ Λ[n + 2, 0].obj (Opposite.op ⦋d + 1⦌)) :
    (SSet.yonedaEquiv (prismLongEdge d ≫ σ) 0).val ≤ 1 ∧
      SSet.yonedaEquiv (prismLongEdge d ≫ σ) 1 = Fin.last _ := by
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
  let σ₀ := v
  have hs (i : Fin (n + 3)) (hi : i ≠ 0) : i ∈ Set.range σ₀ := by
    by_contra hn
    apply h
    rw [Equiv.apply_symm_apply]
    exact (SSet.mem_horn_iff_notMem_range _ _).2 ⟨i, hi, hn⟩
  obtain ⟨i, hi⟩ := hs 1 (by
    intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_one, Fin.val_zero] at h'
    omega)
  obtain ⟨j, hj⟩ := hs (Fin.last (n + 2)) (by
    intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_zero] at h'
    omega)
  have h₀' : σ₀ 0 ≤ 1 :=
    (stdSimplex.monotone_apply σ₀ (Fin.zero_le i)).trans hi.le
  have h₁' : σ₀ (Fin.last _) = Fin.last _ :=
    le_antisymm (Fin.le_last _) (hj ▸ stdSimplex.monotone_apply σ₀ (Fin.le_last j))
  have proj₀ : SSet.yonedaEquiv (prismLongEdge d ≫ SSet.yonedaEquiv.symm v) 0 = v 0 := rfl
  have proj₁ : SSet.yonedaEquiv (prismLongEdge d ≫ SSet.yonedaEquiv.symm v) 1 = v (Fin.last _) := rfl
  rw [proj₀, proj₁]
  exact ⟨h₀', h₁'⟩

private theorem outerPrismTriangles
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (n m : ℕ) (a : (Δ[n + 2] : SSet.{u}) ⟶ S) (b : (Δ[m] : SSet.{u}) ⟶ S')
    (ha : stdSimplexOuterTriangle n ≫ a ∈ T) :
    let D := firstEdgeMarked.{u} n
    let I := sharp.obj (Δ[1] : SSet.{u})
    let F := flat.obj (Δ[m] : SSet.{u})
    let c := prod.lift
      (fst (Δ[n + 2] ⊗ Δ[1]) Δ[m] ≫ firstHornFold n ≫ a)
      (snd (Δ[n + 2] ⊗ Δ[1]) Δ[m] ≫ b)
    PatternPrism.Triangles (Λ[n + 2, 0].unionProd ∂Δ[m])
      ((markShuffle D I F).inv.hom ≫ c) (prodSimplices T T') := by
  intro D I F c d σ hσ
  let t : (Δ[2] : SSet.{u}) ⟶ ((D ⊗ F) ⊗ I).obj := PatternPrism.triangle d ≫ σ ▷ Δ[1]
  let z : (Δ[2] : SSet.{u}) ⟶ (Δ[n + 2] ⊗ Δ[1]) ⊗ Δ[m] :=
    t ≫ (markShuffle D I F).inv.hom
  let σ₀ := σ ≫ fst Δ[n + 2] Δ[m]
  let σ₁ := σ ≫ snd Δ[n + 2] Δ[m]
  have notHorn : SSet.yonedaEquiv σ₀ ∉ Λ[n + 2, 0].obj (Opposite.op ⦋d + 1⦌) := by
    intro h
    exact hσ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
  have hf : t ≫ fst (Δ[n + 2] ⊗ Δ[m]) Δ[1] =
      stdSimplex.σ (0 : Fin 2) ≫ prismLongEdge d ≫ σ := by
    change (PatternPrism.triangle d ≫ σ ▷ Δ[1]) ≫ fst _ _ = _
    rw [Category.assoc, whiskerRight_fst]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ σ) (patternPrism_triangle_fst d)).trans (Category.assoc _ _ _))
  have hs : t ≫ snd (Δ[n + 2] ⊗ Δ[m]) Δ[1] = stdSimplex.σ (1 : Fin 2) := by
    change (PatternPrism.triangle d ≫ σ ▷ Δ[1]) ≫ snd _ _ = _
    rw [Category.assoc, whiskerRight_snd]
    exact patternPrism_triangle_snd d
  let z₀ := z ≫ fst (Δ[n + 2] ⊗ Δ[1]) Δ[m]
  have h₀ : z₀ ≫ fst Δ[n + 2] Δ[1] =
      stdSimplex.σ (0 : Fin 2) ≫ prismLongEdge d ≫ σ₀ := by
    have hh : z₀ ≫ fst Δ[n + 2] Δ[1] =
        (t ≫ fst (Δ[n + 2] ⊗ Δ[m]) Δ[1]) ≫ fst Δ[n + 2] Δ[m] := by
      ext _ : 1
      exact ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl)
    rw [hh, hf]
    simp only [Category.assoc, σ₀]
  have h₁ : z₀ ≫ snd Δ[n + 2] Δ[1] = stdSimplex.σ (1 : Fin 2) :=
    (show z₀ ≫ snd Δ[n + 2] Δ[1] = t ≫ snd (Δ[n + 2] ⊗ Δ[m]) Δ[1] by
      ext _ : 1; exact ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl)).trans hs
  have h₂ : z ≫ snd (Δ[n + 2] ⊗ Δ[1]) Δ[m] =
      stdSimplex.σ (0 : Fin 2) ≫ prismLongEdge d ≫ σ₁ := by
    have hh : z ≫ snd (Δ[n + 2] ⊗ Δ[1]) Δ[m] =
        (t ≫ fst (Δ[n + 2] ⊗ Δ[m]) Δ[1]) ≫ snd Δ[n + 2] Δ[m] := by
      ext _ : 1
      exact ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl)
    rw [hh, hf]
    simp only [Category.assoc, σ₁]
  change t ≫ (markShuffle D I F).inv.hom ≫ c ∈ prodSimplices T T'
  apply (congrArg (· ∈ prodSimplices T T') (Category.assoc t (markShuffle D I F).inv.hom c)).mp
  refine (comp_lift_mem_prodSimplices_iff z _ _).2 ⟨?_, ?_⟩
  · obtain ⟨hx, hy⟩ := outsideOuterHorn_vertices n d σ₀ notHorn
    change z ≫ fst (Δ[n + 2] ⊗ Δ[1]) Δ[m] ≫ firstHornFold n ≫ a ∈ T
    rw [← Category.assoc z]
    exact foldTriangle_mem hp n a ha z₀ (prismLongEdge d ≫ σ₀) h₀ h₁ hx hy
  · apply hq.2.1
    rw [← Category.assoc, h₂, Category.assoc, stdSimplex.yonedaEquiv_σ_comp]
    exact SSet.σ_mem_degenerate _ _ _

/-- Case C′0 follows by applying B.1.10 to the repaired marked prism and
passing to the zeroth horn retract. -/
private theorem pushoutProduct_outerHorn_boundary
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (n : ℕ) (a : (Δ[n + 2] : SSet.{u}) ⟶ S)
    (ht : stdSimplexOuterTriangle n ≫ a ∈ T)
    (ha : ∀ e ∈ (firstEdgeMarked n).marked, e ≫ a ∈ M)
    (m : ℕ) (b : (Δ[m] : SSet.{u}) ⟶ S') (hb : ∀ e ∈ (flat.obj Δ[m]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj (MarkedOver.cell ((firstEdgeMarked n).comapHom Λ[n + 2, 0].ι) a ha)
      (MarkedOver.cell (flat.map ∂Δ[m].ι) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  let D := firstEdgeMarked.{u} n
  let I := sharp.obj (Δ[1] : SSet.{u})
  let F := flat.obj (Δ[m] : SSet.{u})
  let H := (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex)
  let B₀ := (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex)
  let Z := H.unionProd initialEndpoint
  let d := firstHornFold n ≫ a
  have hd (e : Δ[1] ⟶ (D ⊗ I).obj) (he : e ∈ (D ⊗ I).marked) : e ≫ d ∈ M := by
    change e ≫ firstHornFold n ≫ a ∈ M
    exact (congrArg (· ∈ M) (Category.assoc e (firstHornFold n) a)).mp
      (ha _ (firstHornFold_preservesMarks n e he))
  let f := MarkedOver.cell (D.comapHom H.ι) a ha
  let f' := MarkedOver.cell ((D ⊗ I).comapHom Z.ι) d hd
  let g := MarkedOver.cell (flat.map B₀.ι) b hb
  have hpq := hp.prod hq
  have := MarkedOver.isLocallyPresentable hpq.const_mem
  have r : RetractArrow f f' := cellRetract (outerMarkedPrismRetract n) rfl ha hd
  let P' := Functor.PushoutObjObj.ofHasPushout externalProduct f' g
  apply productAnodyne_of_retract_left r g P P'
  have : Mono f'.hom.left.hom := inferInstanceAs (Mono Z.ι)
  have : Mono g.hom.left.hom := inferInstanceAs (Mono B₀.ι)
  let Q := markedUnionCorner f'.hom.left g.hom.left (fun _ h ↦ h) (flatMap_reflectsMarks B₀.ι)
  apply anodyne_of_markedCorner hp hq f' g P' Q
  let W := D ⊗ F
  let A := H.unionProd B₀
  let e := markShuffle D I F
  let c := productBase (Arrow.mk f').right (Arrow.mk g).right
  let c' := e.inv.hom ≫ c
  have hc (d' : Δ[1] ⟶ (W ⊗ I).obj) (h' : d' ∈ (W ⊗ I).marked) :
      d' ≫ c' ∈ prodSimplices M M' := by
    change d' ≫ e.inv.hom ≫ c ∈ _
    rw [← Category.assoc]
    exact (productObj (Arrow.mk f').right (Arrow.mk g).right).property _ (e.inv.map_mem h')
  have hA (k : Δ[1] ⟶ W.obj) (hk : k ∈ W.marked) :
      SSet.yonedaEquiv k ∈ A.obj (Opposite.op ⦋1⦌) := by
    have hD : k ≫ fst D.obj F.obj ∈ D.marked := hk.1
    obtain ⟨k', -, h'⟩ := outerHorn_surjectiveOnMarkedEdges n _ hD
    refine (Subcomplex.mem_unionProd_iff H B₀ _).2 (Or.inr ?_)
    change SSet.yonedaEquiv (k ≫ fst D.obj F.obj) ∈ H.obj _
    change k' ≫ H.ι = _ at h'
    rw [← h', SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv k').property
  have hTri : PatternPrism.Triangles A c' (prodSimplices T T') :=
    outerPrismTriangles hp hq n m a b ht
  have H' := PatternPrism.markedPrism (p := prodPatternDiagram p q) W A hA c' hc hTri
  let i := MarkedOver.cell Q.ι c (productObj (Arrow.mk f').right (Arrow.mk g).right).property
  let i' := MarkedOver.cell ((W ⊗ I).comapHom (A.unionProd initialEndpoint).ι) c' hc
  have hIso : ∃ iso : Arrow.mk i.hom.left ≅ Arrow.mk i'.hom.left, iso.hom.right = e.hom := by
    change ∃ iso : Arrow.mk (((D ⊗ I) ⊗ F).comapHom
      ((Subcomplex.range Z.ι).unionProd (Subcomplex.range B₀.ι)).ι) ≅
        Arrow.mk ((W ⊗ I).comapHom (A.unionProd initialEndpoint).ι), iso.hom.right = e.hom
    have hz : Subcomplex.range Z.ι = Z := Subfunctor.range_ι _
    have hB : Subcomplex.range B₀.ι = B₀ := Subfunctor.range_ι _
    erw [hz, hB]
    exact ⟨markShufflePrism D F H B₀, rfl⟩
  obtain ⟨iso, hiso⟩ := hIso
  refine ((productAnodyne (T := T) (T' := T') p q).arrow_mk_iso_iff
    (arrowIsoOfMarkedIso iso ?_)).2 H'
  rw [hiso]
  change e.hom.hom ≫ e.inv.hom ≫ c = c
  have he : e.hom.hom ≫ e.inv.hom = 𝟙 _ := congrArg MarkedSSet.Hom.hom e.hom_inv_id
  rw [← Category.assoc, he, Category.id_comp]


/-- HA B.1.2: the flat cell of an inner anodyne map is pattern-anodyne. -/
private theorem patternAnodyne_flat_cell
    (hp : IsCategoricalPattern S M T K p) {U V : SSet.{u}}
    (i : U ⟶ V) (hi : SSet.innerAnodyneExtensions i)
    (b : V ⟶ S) (hb : ∀ e ∈ (flat.obj V).marked, e ≫ b ∈ M) :
    patternAnodyne M T p (MarkedOver.cell (flat.map i) b hb) := by
  refine MarkedOver.patternAnodyne_cell_of_extension hp (I := PEmpty.{u+1}) PEmpty.elim
    (flat.map i) b hb ?_
  intro X Y F hm _ b' _ _ a _ hcomm
  change a ≫ F.hom.left.hom = i ≫ b' at hcomm
  let : InnerFibration F.hom.left.hom := hm.1
  have : HasLiftingProperty i F.hom.left.hom := hi _ (SSet.mem_innerFibrations _)
  let sq : CommSq a i F.hom.left.hom b' := ⟨hcomm⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right, fun _ he ↦
    ((flatHomEquiv V X.obj.left).symm sq.lift).map_mem he⟩

/-- Case C′1 against a flat boundary. -/
private theorem pushoutProduct_innerHorn_boundary
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (n : ℕ) (k : Fin (n + 1)) (h₀ : 0 < k) (hn : k < Fin.last n)
    (a : Δ[n] ⟶ S) (ha : ∀ e ∈ (flat.obj Δ[n]).marked, e ≫ a ∈ M)
    (m : ℕ) (b : (Δ[m] : SSet.{u}) ⟶ S') (hb : ∀ e ∈ (flat.obj Δ[m]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj (MarkedOver.cell (flat.map Λ[n, k].ι) a ha)
      (MarkedOver.cell (flat.map ∂Δ[m].ι) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  let f := MarkedOver.cell (flat.map Λ[n, k].ι) a ha
  let g := MarkedOver.cell (flat.map ∂Δ[m].ι) b hb
  let b₀ := productBase (Arrow.mk f).right (Arrow.mk g).right
  let R := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) Λ[n, k].ι ∂Δ[m].ι
  let k₀ := R.ι
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{u}) f.hom.left g.hom.left
  apply anodyne_of_markedCorner hp hq f g P Q
  let E := pushoutObjObjιIso Q ≪≫ flatPushoutProductIso R
  have hi : SSet.innerAnodyneExtensions Λ[n, k].ι :=
    SSet.innerAnodyneExtensions.horn_ι h₀ hn
  have hk : SSet.innerAnodyneExtensions k₀ :=
    SSet.innerAnodyneExtensions_pushoutObjObjι' R hi
  -- Use the marked flat comparison, and keep the structure map of the product target.
  let c := E.inv.right.hom ≫ b₀
  have hc (e : Δ[1] ⟶ _) (he : e ∈ (flat.obj _).marked) : e ≫ c ∈ prodSimplices M M' := by
    rw [← Category.assoc]
    exact (productObj (Arrow.mk f).right (Arrow.mk g).right).property _
      (E.inv.right.map_mem he)
  have H := patternAnodyne_flat_cell (hp.prod hq) k₀ hk c hc
  let i := MarkedOver.cell Q.ι b₀ (productObj (Arrow.mk f).right (Arrow.mk g).right).property
  let i' := MarkedOver.cell (flat.map k₀) c hc
  let iso : Arrow.mk i.hom.left ≅ Arrow.mk i'.hom.left := E
  refine ((productAnodyne (T := T) (T' := T') p q).arrow_mk_iso_iff
    (arrowIsoOfMarkedIso iso ?_)).2 H
  change iso.hom.right.hom ≫ iso.inv.right.hom ≫ b₀ = b₀
  have hh := congrArg (fun k ↦ k.right.hom) iso.hom_inv_id
  change iso.hom.right.hom ≫ iso.inv.right.hom = 𝟙 _ at hh
  rw [← Category.assoc, hh, Category.id_comp]


section JoinedPrism

open HigherAlgebra.SimplicialSet.JoinPrism (atTip boundaryLast vertex fill_iso)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped CategoryTheory.Prod

/-- The joined-prism lifting proof applies to both marked cone families. The
cone used in the last cut runs along the last vertex of the parameter simplex. -/
private theorem pushoutProduct_joinPrism_boundary
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (α : A) (n m : ℕ) (hm : 0 < m)
    {U V : MarkedSSet.{u}} (i : U ⟶ V)
    (d : simplicialJoin (∂Δ[n] : SSet.{u}) (K α) ≅ U.obj)
    (e : simplicialJoin Δ[n] (K α) ≅ V.obj)
    (he : d.hom ≫ i.hom = simplicialJoinBifunctor.map ((∂Δ[n]).ι ×ₘ 𝟙 (K α)) ≫ e.hom)
    (hmark : ∀ edge : Δ[1] ⟶ simplicialLeftCone (K α),
      edge ≫ atTip n (K α) ≫ e.hom ∈ V.marked)
    (a₀ : V.obj ⟶ S) (ha₀ : ∀ edge ∈ V.marked, edge ≫ a₀ ∈ M)
    (htip : atTip n (K α) ≫ e.hom ≫ a₀ = p α)
    (b₀ : (Δ[m] : SSet.{u}) ⟶ S') (hb₀ : ∀ edge ∈ (flat.obj Δ[m]).marked, edge ≫ b₀ ∈ M')
    (P : externalProduct.PushoutObjObj (MarkedOver.cell i a₀ ha₀)
      (MarkedOver.cell (flat.map ∂Δ[m].ι) b₀ hb₀)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  let f := MarkedOver.cell i a₀ ha₀
  let j := flat.map (∂Δ[m]).ι
  let g := MarkedOver.cell j b₀ hb₀
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{u}) i j
  apply anodyne_of_markedCorner hp hq f g P Q
  let c : V.obj ⊗ (Δ[m] : SSet.{u}) ⟶ S ⨯ S' := productBase (Arrow.mk f).right (Arrow.mk g).right
  have hc := (productObj (Arrow.mk f).right (Arrow.mk g).right).property
  let β : (A × S' _⦋0⦌) ⊕ (S _⦋0⦌ × B) := Sum.inl (α, b₀.app (Opposite.op ⦋0⦌) (vertex m))
  refine MarkedOver.patternAnodyne_cell_of_extension (hp.prod hq) (I := PUnit.{u+1})
    (fun _ ↦ β) Q.ι c hc ?_
  intro X Y F hF hLim b hb hbc a ha hab
  change V.obj ⊗ (Δ[m] : SSet.{u}) ⟶ Y.obj.left.obj at b
  let G := F.hom.left.hom
  let : InnerFibration G := hF.1
  let f' : V.obj ⊗ (∂Δ[m] : SSet.{u}) ⟶ X.obj.left.obj := Q.inl.hom ≫ a
  let g' : U.obj ⊗ Δ[m] ⟶ X.obj.left.obj := Q.inr.hom ≫ a
  let t₀ : simplicialLeftCone (K α) ⟶ simplicialJoin Δ[n] (K α) := atTip n (K α)
  let t : simplicialLeftCone (K α) ⟶ V.obj := t₀ ≫ e.hom
  let s : simplicialLeftCone (K α) ⟶ V.obj ⊗ (∂Δ[m] : SSet.{u}) :=
    lift t (SSet.const (boundaryLast hm))
  have hs : s ≫ (V.obj ◁ (∂Δ[m]).ι) = lift t (SSet.const (vertex m)) := by
    dsimp only [s]
    rw [lift_whiskerLeft, SSet.const_comp]; rfl
  have hι₁ : Q.inl.hom ≫ Q.ι.hom = V.obj ◁ (∂Δ[m]).ι := by
    exact congrArg MarkedSSet.Hom.hom Q.inl_ι
  have hι₂ : Q.inr.hom ≫ Q.ι.hom = i.hom ▷ Δ[m] := by
    exact congrArg MarkedSSet.Hom.hom Q.inr_ι
  have hf' : f' ≫ G = (V.obj ◁ (∂Δ[m]).ι) ≫ b := by
    change (Q.inl.hom ≫ a) ≫ G = _
    rw [Category.assoc, hab]
    exact (Category.assoc Q.inl.hom Q.ι.hom b).symm.trans
      (congrArg (· ≫ b) hι₁)
  have hg' : g' ≫ G = (i.hom ▷ Δ[m]) ≫ b := by
    change (Q.inr.hom ≫ a) ≫ G = _
    rw [Category.assoc, hab]
    exact (Category.assoc Q.inr.hom Q.ι.hom b).symm.trans
      (congrArg (· ≫ b) hι₂)
  have hfg : (i.hom ▷ (∂Δ[m] : SSet.{u})) ≫ f' = (U.obj ◁ (∂Δ[m]).ι) ≫ g' := by
    exact congrArg (fun k : U ⊗ flat.obj (∂Δ[m] : SSet.{u}) ⟶ Q.pt ↦ k.hom ≫ a)
      Q.isPushout.w
  let coneX : simplicialLeftCone (K α) ⟶ X.obj.left.obj := s ≫ f'
  let coneY : simplicialLeftCone (K α) ⟶ Y.obj.left.obj := lift t (SSet.const (vertex m)) ≫ b
  have hCone : coneX ≫ G = coneY := by
    change (s ≫ f') ≫ G = _
    rw [Category.assoc, hf', ← Category.assoc, hs]
  have hbas : lift t (SSet.const (vertex m)) ≫ c = prodPatternDiagram p q β := by
    apply Limits.prod.hom_ext
    · have hc₁ : c ≫ prod.fst = fst V.obj (Δ[m] : SSet.{u}) ≫ a₀ := Limits.prod.lift_fst _ _
      rw [Category.assoc, hc₁, ← Category.assoc, lift_fst]
      exact (Category.assoc t₀ e.hom a₀).trans (htip.trans (Limits.prod.lift_fst _ _).symm)
    · have hc₂ : c ≫ prod.snd = snd V.obj (Δ[m] : SSet.{u}) ≫ b₀ := Limits.prod.lift_snd _ _
      rw [Category.assoc, hc₂, ← Category.assoc, lift_snd, SSet.const_comp]
      exact (Limits.prod.lift_snd _ _).symm
  have hConeY : coneY ≫ Y.obj.hom.hom = prodPatternDiagram p q β := by
    change (lift t (SSet.const (vertex m)) ≫ b) ≫ Y.obj.hom.hom = _
    exact (Category.assoc (lift t (SSet.const (vertex m))) b Y.obj.hom.hom).trans
      ((congrArg (lift t (SSet.const (vertex m)) ≫ ·) hbc).trans hbas)
  have markedCone (z : Δ[1] ⟶ simplicialLeftCone (K α)) :
      z ≫ s ∈ (V ⊗ flat.obj (∂Δ[m] : SSet.{u})).marked := by
    refine ⟨?_, ?_⟩
    · change (z ≫ s) ≫ fst V.obj _ ∈ V.marked
      rw [Category.assoc, show s ≫ fst V.obj _ = t from lift_fst _ _]
      exact hmark z
    · change (z ≫ s) ≫ snd V.obj _ ∈ (flat.obj (∂Δ[m] : SSet.{u})).marked
      rw [Category.assoc, show s ≫ snd V.obj _ = SSet.const (boundaryLast hm) from lift_snd _ _,
        SSet.comp_const]
      exact ⟨_, rfl⟩
  have hXm (z : Δ[1] ⟶ simplicialLeftCone (K α)) : z ≫ coneX ∈ X.obj.left.marked := by
    change z ≫ s ≫ Q.inl.hom ≫ a ∈ _
    exact (congrArg (· ∈ X.obj.left.marked)
      ((Category.assoc (z ≫ s) Q.inl.hom a).trans
        (Category.assoc z s (Q.inl.hom ≫ a)))).mp (ha _ (Q.inl.map_mem (markedCone z)))
  have hYm (z : Δ[1] ⟶ simplicialLeftCone (K α)) : z ≫ coneY ∈ Y.obj.left.marked := by
    have he' : z ≫ coneY = (z ≫ coneX) ≫ G := by
      exact (congrArg (z ≫ ·) hCone.symm).trans (Category.assoc z coneX G).symm
    rw [he']
    exact F.hom.left.map_mem (hXm z)
  have hYt (z : Δ[2] ⟶ simplicialLeftCone (K α)) :
      z ≫ coneY ∈ {σ | σ ≫ Y.obj.hom.hom ∈ prodSimplices T T'} := by
    change (z ≫ coneY) ≫ Y.obj.hom.hom ∈ prodSimplices T T'
    rw [Category.assoc, hConeY]
    exact ((hp.prod hq).2.2 β).2 z
  have hRelative : IsRelativeLimitDiagram G coneX :=
    hLim PUnit.unit coneY hYm hConeY coneX hCone
      ((forall_marked_iff hF hYm hYt hCone).1 hXm)
  have hTip : IsRelativeLimitDiagram G
      (t₀ ≫ e.hom ≫ lift (𝟙 V.obj) (SSet.const (boundaryLast hm)) ≫ f') := by
    have hh : t ≫ lift (𝟙 V.obj) (SSet.const (boundaryLast hm)) = s := by
      rw [comp_lift, Category.comp_id, SSet.comp_const]
    rw [← Category.assoc t₀, ← Category.assoc t, hh]
    exact hRelative
  obtain ⟨l, hl, hl₁, hl₂⟩ := fill_iso (K α) n m hm i.hom d e he G b f' g'
    hf' hg' hfg hTip
  have hlm (z : Δ[1] ⟶ V.obj ⊗ (Δ[m] : SSet.{u}))
      (hz : z ∈ (V ⊗ flat.obj Δ[m]).marked) : z ≫ l ∈ X.obj.left.marked := by
    obtain ⟨x, hx⟩ := hz.2
    change SSet.const x = z ≫ snd V.obj (Δ[m] : SSet.{u}) at hx
    let x' : (∂Δ[m] : SSet.{u}) _⦋0⦌ := ⟨x, by
      rw [boundary_obj_eq_univ 0 m hm]
      trivial⟩
    let z' := lift (z ≫ fst V.obj (Δ[m] : SSet.{u})) (SSet.const x')
    have hz' : z' ≫ (V.obj ◁ (∂Δ[m]).ι) = z := by
      dsimp only [z']
      rw [lift_whiskerLeft, SSet.const_comp]
      apply CartesianMonoidalCategory.hom_ext
      · exact lift_fst _ _
      · exact (lift_snd _ _).trans hx
    have hm' : z' ∈ (V ⊗ flat.obj (∂Δ[m] : SSet.{u})).marked := by
      refine ⟨?_, ?_⟩
      · change z' ≫ fst V.obj _ ∈ V.marked
        rw [show z' ≫ fst V.obj _ = z ≫ fst V.obj Δ[m] from lift_fst _ _]
        exact hz.1
      · change z' ≫ snd V.obj _ ∈ (flat.obj (∂Δ[m] : SSet.{u})).marked
        rw [show z' ≫ snd V.obj _ = SSet.const x' from lift_snd _ _]
        exact ⟨_, rfl⟩
    rw [← hz', Category.assoc, hl₁]
    change z' ≫ Q.inl.hom ≫ a ∈ _
    exact (congrArg (· ∈ X.obj.left.marked) (Category.assoc z' Q.inl.hom a)).mp
      (ha _ (Q.inl.map_mem hm'))
  let l' : V ⊗ flat.obj Δ[m] ⟶ X.obj.left := ⟨l, fun hz ↦ hlm _ hz⟩
  let a' : Q.pt ⟶ X.obj.left := ⟨a, fun hz ↦ ha _ hz⟩
  have h : Q.ι ≫ l' = a' := by
    apply Q.isPushout.hom_ext
    · rw [← Category.assoc, Q.inl_ι]
      exact MarkedSSet.hom_ext hl₁
    · rw [← Category.assoc, Q.inr_ι]
      exact MarkedSSet.hom_ext hl₂
  exact ⟨l, congrArg MarkedSSet.Hom.hom h, hl, hlm⟩

end JoinedPrism

section JoinProductCases

open HigherAlgebra.SimplicialSet.JoinPrism (atTip vertex)
open scoped CategoryTheory.Prod

private theorem atTip_eq_lastVertexCone (n : ℕ) (D : SSet.{u}) :
    atTip n D = lastVertexCone n D := by
  change (simplicialJoinFixedRight D).map (SSet.const (vertex n)) =
    (simplicialJoinFixedRight D).map (yonedaEquiv.symm (vertex n))
  exact congrArg ((simplicialJoinFixedRight D).map) (SSet.yonedaEquiv_symm_zero _).symm

/-- Case C′2 against a positive-dimensional flat boundary. -/
private theorem pushoutProduct_join_boundary_succ
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (n : ℕ) (α : A) (a : simplicialJoin Δ[n + 1] (K α) ⟶ S)
    (he : lastVertexCone (n + 1) (K α) ≫ a = p α)
    (ha : ∀ e ∈ (ofEdges _ (Set.range fun e : Δ[1] ⟶ simplicialLeftCone (K α) ↦
      e ≫ lastVertexCone (n + 1) (K α))).marked, e ≫ a ∈ M)
    (m : ℕ) (b : (Δ[m + 1] : SSet.{u}) ⟶ S')
    (hb : ∀ e ∈ (flat.obj Δ[m + 1]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj (MarkedOver.cell
      ((ofEdges _ (Set.range fun e : Δ[1] ⟶ simplicialLeftCone (K α) ↦
        e ≫ lastVertexCone (n + 1) (K α))).comapHom
        ((simplicialJoinFixedRight (K α)).map ∂Δ[n + 1].ι)) a ha)
      (MarkedOver.cell (flat.map ∂Δ[m + 1].ι) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  refine pushoutProduct_joinPrism_boundary hp hq α (n + 1) (m + 1) (by omega)
    ((ofEdges _ (Set.range fun e : Δ[1] ⟶ simplicialLeftCone (K α) ↦
        e ≫ lastVertexCone (n + 1) (K α))).comapHom
      ((simplicialJoinFixedRight (K α)).map ∂Δ[n + 1].ι))
    (Iso.refl _) (Iso.refl _) ?_ ?_ a ha ?_ b hb P
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · intro e
    exact Or.inl ⟨e, by simp only [Iso.refl_hom, Category.comp_id, atTip_eq_lastVertexCone]⟩
  · erw [Iso.refl_hom, Category.id_comp, atTip_eq_lastVertexCone]
    exact he

/-- Case B′1 is the same joined prism at n = 0. -/
private theorem pushoutProduct_cone_boundary_succ
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (α : A) (ha : ∀ e ∈ (sharp.obj (simplicialLeftCone (K α))).marked, e ≫ p α ∈ M)
    (m : ℕ) (b : (Δ[m + 1] : SSet.{u}) ⟶ S')
    (hb : ∀ e ∈ (flat.obj Δ[m + 1]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj
      (MarkedOver.cell (sharp.map (simplicialLeftConeDiagram.app (K α))) (p α) ha)
      (MarkedOver.cell (flat.map ∂Δ[m + 1].ι) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  let D := K α
  let h₀ : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  have ht : atTip 0 D = 𝟙 (simplicialLeftCone D) := by
    unfold atTip
    rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const (vertex 0)) (𝟙 Δ[0])]
    exact simplicialJoinBifunctor.map_id _
  refine pushoutProduct_joinPrism_boundary hp hq α 0 (m + 1) (by omega)
    (sharp.map (simplicialLeftConeDiagram.app (K α)))
    (simplicialJoinLeftUnitIso h₀ D).symm (Iso.refl _) ?_ (fun _ ↦ trivial) (p α) ha ?_ b hb P
  · change (simplicialJoinLeftUnitIso h₀ D).inv ≫ simplicialJoinInr Δ[0] D =
      simplicialJoinBifunctor.map ((∂Δ[0]).ι ×ₘ 𝟙 D) ≫ 𝟙 _
    rw [Category.comp_id, Iso.inv_comp_eq, simplicialJoinLeftUnitIso_hom,
      simplicialJoinInr_naturality, Category.id_comp]
  · erw [ht, Iso.refl_hom, Category.id_comp, Category.id_comp]

end JoinProductCases


/-- The product against the interval marking is obtained by taking the union
of the two markings on its pushout source. -/
private noncomputable def sharpProductCorner {U V : SSet.{u}} (j : U ⟶ V) :
    (curriedTensor MarkedSSet.{u}).PushoutObjObj (sharp.map j) (flatToSharp.app Δ[1]) where
  pt := sharpProductSource j
  inl := ⟨𝟙 _, fun {_} h ↦ Or.inl (Or.inl h.2)⟩
  inr := ⟨j ⊗ₘ 𝟙 Δ[1], fun {e} _ ↦ Or.inl (Or.inr ⟨e, rfl⟩)⟩
  isPushout := by
    refine isPushout_of_isPushout_hom ?_ ?_
    · change IsPushout ((sharp.map j) ▷ flat.obj Δ[1]).hom
        ((sharp.obj U) ◁ flatToSharp.app Δ[1]).hom (𝟙 (V ⊗ Δ[1])) (j ⊗ₘ 𝟙 Δ[1])
      rw [whiskerRight_hom, whiskerLeft_hom]
      change IsPushout (j ▷ Δ[1]) (U ◁ 𝟙 (Δ[1] : SSet.{u})) (𝟙 _) (j ⊗ₘ 𝟙 Δ[1])
      rw [whiskerLeft_id, tensorHom_id]
      exact IsPushout.id_vert _
    · rintro e ((he | ⟨e', rfl⟩) | ⟨x,rfl⟩)
      · exact Or.inl ⟨e, ⟨trivial, he⟩, Category.comp_id _⟩
      · exact Or.inr (Or.inl ⟨e', ⟨trivial, trivial⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨x,rfl⟩)
  ι := ⟨𝟙 _, fun _ ↦ ⟨trivial, trivial⟩⟩
  inl_ι := MarkedSSet.hom_ext (by
    change 𝟙 _ ≫ 𝟙 _ = (sharp.obj V ◁ flatToSharp.app (Δ[1] : SSet.{u})).hom
    rw [whiskerLeft_hom]
    exact (Category.comp_id _).trans (whiskerLeft_id _ _).symm)
  inr_ι := MarkedSSet.hom_ext (by
    change (j ⊗ₘ 𝟙 Δ[1]) ≫ 𝟙 _ = ((sharp.map j) ▷ sharp.obj Δ[1]).hom
    rw [Category.comp_id, whiskerRight_hom]
    exact tensorHom_id _ _)

/-- A sharp square has all its edges over the product pattern when its
two coordinate edges are in the respective patterns. -/
private theorem sharpSquare_respectsPattern
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (a : (Δ[1] : SSet.{u}) ⟶ S) (b : (Δ[1] : SSet.{u}) ⟶ S')
    (ha : a ∈ M) (hb : b ∈ M') (k : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) :
    k ≫ prod.lift (fst Δ[1] Δ[1] ≫ a) (snd Δ[1] Δ[1] ≫ b) ∈ prodSimplices M M' := by
  have H {Z : SSet.{u}} {E : Set ((Δ[1] : SSet.{u}) ⟶ Z)}
      (hc : ∀ x : Z _⦋0⦌, SSet.const x ∈ E) (c : Δ[1] ⟶ Z) (he : c ∈ E)
      (d : (Δ[1] : SSet.{u}) ⟶ Δ[1]) : d ≫ c ∈ E := by
    rcases stdSimplex_one_edge_cases d with h | rfl
    · obtain ⟨x, rfl⟩ := (mem_flat_stdSimplex_one_marked_iff d).2 h
      rw [SSet.const_comp]
      exact hc _
    · simpa only [Category.id_comp] using he
  exact (comp_lift_mem_prodSimplices_iff _ _ _).2
    ⟨(congrArg (· ∈ M) (Category.assoc k (fst Δ[1] Δ[1]) a)).mp
      (H hp.const_mem a ha _),
      (congrArg (· ∈ M') (Category.assoc k (snd Δ[1] Δ[1]) b)).mp
      (H hq.const_mem b hb _)⟩

/-- Compose two cells over the same slice, using the displayed structure map
of the final target. -/
private theorem anodyne_cell_comp {U V W : MarkedSSet.{u}}
    (i : U ⟶ V) (j : V ⟶ W)
    (c : W.obj ⟶ S) (hc : ∀ d ∈ W.marked, d ≫ c ∈ M)
    (hi : patternAnodyne M T p (MarkedOver.cell i (j.hom ≫ c)
      (fun e he ↦ by rw [← Category.assoc]; exact hc _ (j.map_mem he))))
    (hj : patternAnodyne M T p (MarkedOver.cell j c hc)) :
    patternAnodyne M T p (MarkedOver.cell (i ≫ j) c hc) := by
  let a : V.obj ⟶ S := j.hom ≫ c
  have ha : ∀ e ∈ V.marked, e ≫ a ∈ M := by
    intro e he
    rw [← Category.assoc]
    exact hc _ (j.map_mem he)
  let I := MarkedOver.cell i a ha
  let J := MarkedOver.cell j c hc
  let H := MarkedOver.cell (i ≫ j) c hc
  have hA : patternAnodyne M T p (I ≫ J) := (patternAnodyne M T p).comp_mem _ _ hi hj
  let e : Arrow.mk (I ≫ J).hom.left ≅ Arrow.mk H.hom.left := Iso.refl _
  exact ((patternAnodyne M T p).arrow_mk_iso_iff
    (arrowIsoOfMarkedIso e (Category.id_comp _))).1 hA

/-- A marked pushout square can be taken over the structure map of its target. -/
private theorem cell_cobase {U V X Y : MarkedSSet.{u}} {i : U ⟶ V} {j : X ⟶ Y}
    {a : U ⟶ X} {b : V ⟶ Y} (sq : IsPushout i a b j)
    (c : Y.obj ⟶ S) (hc : ∀ e ∈ Y.marked, e ≫ c ∈ M)
    (hi : patternAnodyne M T p (MarkedOver.cell i (b.hom ≫ c)
      (fun e he ↦ by rw [← Category.assoc]; exact hc _ (b.map_mem he)))) :
    patternAnodyne M T p (MarkedOver.cell j c hc) := by
  let c' := b.hom ≫ c
  have hc' : ∀ e ∈ V.marked, e ≫ c' ∈ M := by
    intro e he
    rw [← Category.assoc]
    exact hc _ (b.map_mem he)
  let h := cellSquare (Arrow.homMk a b sq.w.symm) rfl hc' hc
  have H : IsPushout (MarkedOver.cell i c' hc') h.left h.right (MarkedOver.cell j c hc) :=
    IsPushout.of_map_of_faithful (MarkedOver.forgetBase M) sq
  exact (patternAnodyne M T p).of_isPushout H.flip hi

/-- Attach a marked cell to a subcomplex containing all marked edges of the resulting union. -/

private abbrev initialSquareFinish : squareMarked.{u} initialSquareDiagonal ⟶
    sharp.obj Δ[1] ⊗ sharp.obj Δ[1] :=
  ⟨𝟙 _, fun _ ↦ ⟨trivial, trivial⟩⟩

private theorem initialSquareFinish_anodyne
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (a : (Δ[1] : SSet.{u}) ⟶ S) (b : (Δ[1] : SSet.{u}) ⟶ S')
    (ha : a ∈ M) (hb : b ∈ M') :
    productAnodyne (T := T) (T' := T') p q
      (MarkedOver.cell initialSquareFinish
        (prod.lift (fst Δ[1] Δ[1] ≫ a) (snd Δ[1] Δ[1] ≫ b))
        (fun e _ ↦ sharpSquare_respectsPattern hp hq a b ha hb e)) := by
  let c := prod.lift (fst Δ[1] Δ[1] ≫ a) (snd Δ[1] Δ[1] ≫ b)
  let σ := squareTriangle.{u} squareLower
  let i := markSubcomplexToSharp (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex)
  let f : markSubcomplex (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex) ⟶
      squareMarked.{u} initialSquareDiagonal :=
    ofEdgesLift _ _ σ (by
      rintro _ ⟨d, rfl⟩
      refine Or.inl ?_
      obtain ⟨j, hj, hr⟩ := (SSet.mem_horn_iff_notMem_range
        (SSet.yonedaEquiv (d ≫ Λ[2, 0].ι)) 0).1 (SSet.yonedaEquiv d).property
      have fin : ∀ x y j : Fin 3, x ≤ y → j ≠ 0 → x ≠ j → y ≠ j →
          initialSquareDiagonal (squareLower x) (squareLower y) := by decide
      exact fin _ _ j (SSet.stdSimplex.monotone_apply _ (Fin.zero_le _)) hj
        (fun h ↦ hr ⟨0, h⟩) (fun h ↦ hr ⟨1, h⟩))
  let g : sharp.obj (Δ[2] : SSet.{u}) ⟶ sharp.obj Δ[1] ⊗ sharp.obj Δ[1] :=
    ⟨σ, fun _ ↦ ⟨trivial, trivial⟩⟩
  have sq : IsPushout i f g initialSquareFinish := by
    apply isPushout_of_isPushout_hom
    · have : IsIso i.hom := inferInstanceAs (IsIso (𝟙 _))
      have : IsIso initialSquareFinish.{u}.hom := inferInstanceAs (IsIso (𝟙 _))
      apply IsPushout.of_horiz_isIso
      exact ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩
    · intro k _
      by_cases h : initialSquareDiagonal (squareVertex k 0) (squareVertex k 1)
      · exact Or.inr (Or.inl ⟨k, Or.inl h, Category.comp_id _⟩)
      · have finite : ∀ x y : Fin 2 × Fin 2, x ≤ y → ¬ initialSquareDiagonal x y →
            x = (1, 0) ∧ y = (1, 1) := by decide
        obtain ⟨h₀, h₁⟩ := finite _ _ (squareVertex_le k) h
        exact Or.inl ⟨stdSimplex.δ 0, trivial, square_edge_ext h₀.symm h₁.symm⟩
  have hT : σ ≫ c ∈ prodSimplices T T' := by
    refine (comp_lift_mem_prodSimplices_iff σ _ _).2 ⟨?_, ?_⟩
    · have hσ : σ ≫ fst Δ[1] Δ[1] = stdSimplex.σ (1 : Fin 2) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro i
        fin_cases i <;> rfl
      apply hp.2.1
      rw [← Category.assoc, hσ, stdSimplex.yonedaEquiv_σ_comp]
      exact SSet.σ_mem_degenerate _ _ _
    · have hσ : σ ≫ snd Δ[1] Δ[1] = stdSimplex.σ (0 : Fin 2) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro i
        fin_cases i <;> rfl
      apply hq.2.1
      rw [← Category.assoc, hσ, stdSimplex.yonedaEquiv_σ_comp]
      exact SSet.σ_mem_degenerate _ _ _
  apply cell_cobase sq c
  exact MarkedOver.patternAnodyne_markSubcomplexToSharp_horn_two_zero (hp.prod hq) (σ ≫ c)
    hT (fun e ↦ (congrArg (· ∈ prodSimplices M M') (Category.assoc e σ c)).mp
      (sharpSquare_respectsPattern hp hq a b ha hb (e ≫ σ)))

private theorem initialSquare_sourceMarks
    (k : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) :
    k ∈ (sharpProductSource (stdSimplex.δ (1 : Fin 2))).marked ↔
      k ∈ (squareMarked.{u} initialSquareSides).marked := by
  have hfirst (d : (Δ[1] : SSet.{u}) ⟶ Δ[0]) :
      d ≫ stdSimplex.δ (1 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext d (stdSimplex.σ (0 : Fin 1))]
    exact stdSimplex_edge_ext rfl rfl
  constructor
  · rintro ((he | ⟨d, rfl⟩) | h)
    · exact Or.inl (Or.inl ((mem_flat_snd_marked_iff _).1 he))
    · have hh : (d ≫ (stdSimplex.δ (1 : Fin 2) ⊗ₘ 𝟙 Δ[1])) ≫ fst Δ[1] Δ[1] =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        rw [Category.assoc, tensorHom_fst, ← Category.assoc, hfirst]
      exact Or.inl (Or.inr
        ⟨congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 0) hh,
          congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv f 1) hh⟩)
    · exact Or.inr h
  · rintro ((he | ⟨he₀, he₁⟩) | h)
    · exact Or.inl (Or.inl ((mem_flat_snd_marked_iff _).2 he))
    · let d := lift (stdSimplex.σ (0 : Fin 1)) (k ≫ snd Δ[1] Δ[1])
      refine Or.inl (Or.inr ⟨d, ?_⟩)
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, hfirst]
        exact stdSimplex_edge_ext he₀.symm he₁.symm
      · rw [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd]
    · exact Or.inr h

/-- Case B0 against the edge-marking cofibration. -/
private theorem pushoutProduct_edge_sharp
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (a : (Δ[1] : SSet.{u}) ⟶ S) (b : (Δ[1] : SSet.{u}) ⟶ S')
    (ha : ∀ e ∈ (sharp.obj Δ[1]).marked, e ≫ a ∈ M)
    (hb : ∀ e ∈ (sharp.obj Δ[1]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj
      (MarkedOver.cell (sharp.map (stdSimplex.δ (1 : Fin 2))) a ha)
      (MarkedOver.cell (flatToSharp.app Δ[1]) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  let f := MarkedOver.cell (sharp.map (stdSimplex.δ (1 : Fin 2))) a ha
  let g := MarkedOver.cell (flatToSharp.app Δ[1]) b hb
  let Q := sharpProductCorner (stdSimplex.δ (1 : Fin 2))
  apply anodyne_of_markedCorner hp hq f g P Q
  have ha' : a ∈ M := (Category.id_comp a) ▸ ha (𝟙 _) trivial
  have hb' : b ∈ M' := (Category.id_comp b) ▸ hb (𝟙 _) trivial
  let c : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ S ⨯ S' := productBase (Arrow.mk f).right (Arrow.mk g).right
  have hc := (productObj (Arrow.mk f).right (Arrow.mk g).right).property
  let j := initialSquareFinish.{u}
  have H₂ := initialSquareFinish_anodyne hp hq a b ha' hb'
  have H₁ := initialSquareAddDiagonal_anodyne hp hq a b
    (fun k _ ↦ sharpSquare_respectsPattern hp hq a b ha' hb' k)
  let i := initialSquareAddDiagonal.{u}
  have hj : j.hom ≫ c = c := Category.id_comp _
  have H₁' : productAnodyne (T := T) (T' := T') p q (MarkedOver.cell i (j.hom ≫ c)
      (fun k hk ↦ by rw [← Category.assoc]; exact hc _ (j.map_mem hk))) := by
    exact ((productAnodyne (T := T) (T' := T') p q).arrow_mk_iso_iff
      (arrowIsoOfMarkedIso (Iso.refl (Arrow.mk i)) ((Category.id_comp c).trans hj.symm))).2 H₁
  have H := anodyne_cell_comp i j c hc H₁' H₂
  let iso : Q.pt ≅ squareMarked initialSquareSides :=
    { hom := ⟨𝟙 _, fun {e} h ↦ (Category.comp_id e).symm ▸ (initialSquare_sourceMarks e).1 h⟩
      inv := ⟨𝟙 _, fun {e} h ↦ (Category.comp_id e).symm ▸ (initialSquare_sourceMarks e).2 h⟩
      hom_inv_id := MarkedSSet.hom_ext (Category.comp_id _)
      inv_hom_id := MarkedSSet.hom_ext (Category.comp_id _) }
  let E : Arrow.mk Q.ι ≅ Arrow.mk (i ≫ j) := Arrow.isoMk iso (Iso.refl _)
    (MarkedSSet.hom_ext (by change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) = 𝟙 _ ≫ 𝟙 _; simp))
  exact ((productAnodyne (T := T) (T' := T') p q).arrow_mk_iso_iff
    (arrowIsoOfMarkedIso E (Category.id_comp c))).2 H


section ConeProductFinish

open scoped CategoryTheory.Prod
open LeanFormalizations.Quasicategories
  (simplicialJoinColor simplicialJoinColor_naturality simplicialJoinInl_color
    isPullback_simplicialJoinInl_color)

private noncomputable abbrev coneProjection (D : SSet.{u}) :
    simplicialJoin (Δ[1] : SSet.{u}) D ⟶ simplicialLeftCone D :=
  simplicialJoinBifunctor.map (stdSimplex.σ (0 : Fin 1) ×ₘ 𝟙 D)

private noncomputable abbrev intervalProjection (D : SSet.{u}) :
    simplicialJoin (Δ[1] : SSet.{u}) D ⟶ Δ[1] :=
  simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from D) ≫
    (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2)

private theorem inl_intervalProjection (D : SSet.{u}) :
    simplicialJoinInl (Δ[1] : SSet.{u}) D ≫ intervalProjection D = 𝟙 _ := by
  unfold intervalProjection
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
    ← Category.assoc, simplicialJoinStdIso_inl]
  change SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 (Δ[1] : SSet.{u})
  rw [← Functor.map_comp, show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫
      SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ by decide]
  exact SSet.stdSimplex.map_id _

/-- An edge ending in the left factor of a join lies entirely in that factor. -/
private theorem joinEdge_end_cases {X Y : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin X Y) :
    (∃ d : Δ[1] ⟶ X, d ≫ simplicialJoinInl X Y = e) ∨
      ∃ v : Δ[0] ⟶ Y, v ≫ simplicialJoinInr X Y = stdSimplex.δ (0 : Fin 2) ≫ e := by
  let v := stdSimplex.δ (0 : Fin 2) ≫ e
  obtain ⟨x, hx⟩ | ⟨y, hy⟩ := simplicialJoin_vertex_mem_range X Y (SSet.yonedaEquiv v)
  · left
    have hv : yonedaEquiv.symm x ≫ simplicialJoinInl X Y = v := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hx
    let c := e ≫ simplicialJoinColor X Y
    have hc : stdSimplex.δ (0 : Fin 2) ≫ c = stdSimplex.δ (1 : Fin 2) := by
      change stdSimplex.δ (0 : Fin 2) ≫ e ≫ simplicialJoinColor X Y = _
      erw [← Category.assoc]
      change v ≫ simplicialJoinColor X Y = _
      erw [← hv, Category.assoc, simplicialJoinInl_color, ← Category.assoc]
      rw [stdSimplex.isTerminalObj₀.hom_ext (yonedaEquiv.symm x ≫
        stdSimplex.isTerminalObj₀.from X) (𝟙 Δ[0]), Category.id_comp]
    have hd : c = stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2) := by
      rcases stdSimplex_one_edge_cases c with h | h
      · rw [stdSimplex_edge_eq_of_apply_eq _ h, hc]
        exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      · rw [h, Category.comp_id] at hc
        have h01 : (1 : Fin 2) = 0 :=
          congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ SSet.yonedaEquiv g 0) hc
        exact (by decide : (1 : Fin 2) ≠ 0).elim h01
    let sq := isPullback_simplicialJoinInl_color X Y
    exact ⟨sq.lift e (stdSimplex.isTerminalObj₀.from Δ[1]) hd, sq.lift_fst _ _ _⟩
  · right
    refine ⟨yonedaEquiv.symm y, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hy

private noncomputable abbrev coneProductMap (D : SSet.{u}) :
    simplicialJoin (Δ[1] : SSet.{u}) D ⟶ simplicialLeftCone D ⊗ Δ[1] :=
  lift (coneProjection D) (intervalProjection D)

/-- The only edge not covered by the first marking attachment is the
interval above the cone point. The initial edge of the joined cell maps to it. -/
private theorem coneProduct_missingEdge (D : SSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone D ⊗ Δ[1])
    (he : e ∉ (sharpProductIntermediate (simplicialLeftConeDiagram.app D)).marked) :
    simplicialJoinInl Δ[1] D ≫ coneProductMap D = e := by
  let e₀ := e ≫ fst (simplicialLeftCone D) (Δ[1] : SSet.{u})
  let e₁ := e ≫ snd (simplicialLeftCone D) (Δ[1] : SSet.{u})
  have h₁ : e₁ = 𝟙 _ := by
    rcases stdSimplex_one_edge_cases e₁ with hv | hv
    · exact (he (Or.inl (Or.inl ((mem_flat_stdSimplex_one_marked_iff _).2 hv)))).elim
    · exact hv
  obtain ⟨d, hd⟩ | ⟨v, hv⟩ := joinEdge_end_cases e₀
  · apply CartesianMonoidalCategory.hom_ext
    · erw [Category.assoc, lift_fst, coneProjection, simplicialJoinInl_naturality]
      exact (congrArg (· ≫ simplicialJoinInl Δ[0] D)
        (stdSimplex.isTerminalObj₀.hom_ext _ d)).trans hd
    · rw [Category.assoc, lift_snd, inl_intervalProjection]
      exact h₁.symm
  · exact (he (Or.inl (Or.inr ⟨v, hv⟩))).elim

private theorem coneProduct_otherEdges (D : SSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin Δ[1] D) (he : e ≠ simplicialJoinInl Δ[1] D) :
    e ≫ coneProductMap D ∈ (sharpProductIntermediate (simplicialLeftConeDiagram.app D)).marked := by
  obtain ⟨d, hd⟩ | ⟨v, hv⟩ := joinEdge_end_cases e
  · rcases stdSimplex_one_edge_cases d with hd' | hd'
    · refine Or.inl (Or.inl ?_)
      change (e ≫ coneProductMap D) ≫ snd (simplicialLeftCone D) Δ[1] ∈ (flat.obj Δ[1]).marked
      rw [Category.assoc, lift_snd, ← hd, Category.assoc, inl_intervalProjection, Category.comp_id]
      exact (mem_flat_stdSimplex_one_marked_iff _).2 hd'
    · exact (he ((Category.id_comp _).symm.trans (hd' ▸ hd)).symm).elim
  · refine Or.inl (Or.inr ⟨v, ?_⟩)
    change v ≫ simplicialJoinInr Δ[0] D =
      stdSimplex.δ (0 : Fin 2) ≫ (e ≫ coneProductMap D) ≫ fst (simplicialLeftCone D) Δ[1]
    rw [Category.assoc e, lift_fst, ← Category.assoc (stdSimplex.δ (0 : Fin 2)), ← hv,
      Category.assoc]
    have h : simplicialJoinInr (Δ[1] : SSet.{u}) D ≫ coneProjection D =
        simplicialJoinInr Δ[0] D :=
      (simplicialJoinInr_naturality (stdSimplex.σ (0 : Fin 1)) (𝟙 D)).trans (Category.id_comp _)
    exact congrArg (v ≫ ·) h.symm

private noncomputable abbrev coneProductFinish (D : SSet.{u}) :
    sharpProductIntermediate (simplicialLeftConeDiagram.app D) ⟶
      sharp.obj (simplicialLeftCone D) ⊗ sharp.obj Δ[1] :=
  ⟨𝟙 _, fun _ ↦ ⟨trivial, trivial⟩⟩

private theorem coneProductFinish_pushout (D : SSet.{u}) :
    let j := simplicialLeftConeDiagram.app D
    let f : _ ⟶ sharpProductIntermediate j := ofEdgesLift _ _ (coneProductMap D)
      (fun e he ↦ coneProduct_otherEdges D e he)
    let g : sharp.obj (simplicialJoin (Δ[1] : SSet.{u}) D) ⟶
        sharp.obj (simplicialLeftCone D) ⊗ sharp.obj Δ[1] :=
      ⟨coneProductMap D, fun _ ↦ ⟨trivial, trivial⟩⟩
    IsPushout (markInitialJoinEdge D) f g (coneProductFinish D) := by
  dsimp only
  apply isPushout_of_isPushout_hom
  · change IsPushout (𝟙 _) (coneProductMap D) (coneProductMap D) (𝟙 _)
    exact IsPushout.id_horiz _
  · intro e _
    by_cases h : e ∈ (sharpProductIntermediate (simplicialLeftConeDiagram.app D)).marked
    · exact Or.inr (Or.inl ⟨e, h, Category.comp_id _⟩)
    · exact Or.inl ⟨simplicialJoinInl Δ[1] D, trivial, coneProduct_missingEdge D e h⟩

private noncomputable abbrev productConeMap {S S' K : SSet.{u}}
    (p : simplicialLeftCone K ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ S') :
    simplicialJoin (Δ[1] : SSet.{u}) K ⟶ S ⨯ S' :=
  prod.lift (coneProjection K ≫ p) (intervalProjection K ≫ e)

/-- The B.1.12 map for the last cone edge, over the two projected structure maps. -/
private theorem initialConeProduct_anodyne {S S' : SSet.{u}} {M : Set ((Δ[1] : SSet.{u}) ⟶ S)}
    {T : Set ((Δ[2] : SSet.{u}) ⟶ S)} {M' : Set ((Δ[1] : SSet.{u}) ⟶ S')}
    {T' : Set ((Δ[2] : SSet.{u}) ⟶ S')} {A : Type v} {B : Type w}
    {K : A → SSet.{u}} {L : B → SSet.{u}}
    {p : ∀ α, simplicialLeftCone (K α) ⟶ S} {r : ∀ β, simplicialLeftCone (L β) ⟶ S'}
    (hp : IsCategoricalPattern S M T K p) (hr : IsCategoricalPattern S' M' T' L r)
    (α : A) (e : (Δ[1] : SSet.{u}) ⟶ S') (he : e ∈ M') :
    ∃ hb, patternAnodyne (prodSimplices M M') (prodSimplices T T') (prodPatternDiagram p r)
      (MarkedOver.cell (markInitialJoinEdge (K α)) (productConeMap (p α) e) hb) := by
  let z := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)
  let j : simplicialJoin (Δ[0] : SSet.{u}) (K α) ⟶
      simplicialJoin (Δ[1] : SSet.{u}) (K α) := lastVertexCone 1 (K α)
  have hj : j = simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (K α)) := by
    change simplicialJoinBifunctor.map
      (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (Fin.last 1)) ×ₘ 𝟙 (K α)) = _
    rw [SSet.yonedaEquiv_symm_zero, stdSimplex.δ_zero_eq_const]
    rfl
  have hfirst : j ≫ coneProjection (K α) = 𝟙 _ := by
    change j ≫ simplicialJoinBifunctor.map (stdSimplex.σ (0 : Fin 1) ×ₘ 𝟙 (K α)) =
      𝟙 (simplicialJoin (Δ[0] : SSet.{u}) (K α))
    rw [hj, ← Functor.map_comp, prod_comp, Category.comp_id,
      show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) =
        𝟙 (Δ[0] : SSet.{u}) from stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact simplicialJoin_map_id _ _
  have hlast : j ≫ intervalProjection (K α) ≫ e = SSet.const z := by
    let t := stdSimplex.isTerminalObj₀.from (K α)
    have jmap := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    have hδ : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) =
        SimplexCategory.δ (0 : Fin 3) := by decide
    have hm : SSet.stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.map_id _
    rw [hm, hδ] at jmap
    change simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinStdIso 1 0).hom = (simplicialJoinStdIso 0 0).hom ≫
        stdSimplex.δ (0 : Fin 3) at jmap
    have hface : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
      change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
          SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
        SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
          SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      decide
    have h : j ≫ simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ t) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ t) ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      rw [hj, ← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp,
        Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]
    change j ≫ (simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ t) ≫
      (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2)) ≫ e = _
    rw [Category.assoc (simplicialJoinBifunctor.map _), Category.assoc (simplicialJoinStdIso 1 0).hom,
      reassoc_of% h, reassoc_of% jmap, reassoc_of% hface]
    have hz : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const z :=
      (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _)
    rw [hz, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  have hw : j ≫ productConeMap (p α) e = prodPatternDiagram p r (.inl (α, z)) := by
    apply prod.hom_ext
    · change (j ≫ productConeMap (p α) e) ≫ prod.fst =
        prod.lift (p α) (SSet.const z) ≫ prod.fst
      rw [Category.assoc, productConeMap, prod.lift_fst, prod.lift_fst, ← Category.assoc, hfirst]
      exact Category.id_comp (p α)
    · change (j ≫ productConeMap (p α) e) ≫ prod.snd =
        prod.lift (p α) (SSet.const z) ≫ prod.snd
      rw [Category.assoc, productConeMap, prod.lift_snd, prod.lift_snd]
      exact hlast
  have hb (k) : k ≫ productConeMap (p α) e ∈ prodSimplices M M' := by
    apply (comp_lift_mem_prodSimplices_iff _ _ _).2
    refine ⟨?_, ?_⟩
    · rw [← Category.assoc]
      exact (hp.2.2 α).1 _
    · rw [← Category.assoc]
      rcases stdSimplex_one_edge_cases (k ≫ intervalProjection (K α)) with h | h
      · rw [stdSimplex_edge_eq_of_apply_eq _ h, Category.assoc, Category.assoc]
        let v := stdSimplex.δ (0 : Fin 2) ≫ (k ≫ intervalProjection (K α)) ≫ e
        have hv : v = SSet.const (SSet.yonedaEquiv v) :=
          (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero _)
        rw [show stdSimplex.δ (0 : Fin 2) ≫ (k ≫ intervalProjection (K α)) ≫ e = v from rfl,
          hv, SSet.comp_const]
        exact hr.const_mem _
      · rwa [h, Category.id_comp]
  have ht (σ) : σ ≫ productConeMap (p α) e ∈ prodSimplices T T' := by
    apply (comp_lift_mem_prodSimplices_iff _ _ _).2
    refine ⟨?_, ?_⟩
    · rw [← Category.assoc]
      exact (hp.2.2 α).2 _
    · rw [← Category.assoc]
      apply hr.2.1
      rw [SSet.yonedaEquiv_comp]
      have hd : SSet.yonedaEquiv (σ ≫ intervalProjection (K α)) ∈
          (Δ[1] : SSet.{u}).degenerate 2 := by
        rw [SSet.degenerate_eq_univ_of_hasDimensionLT (Δ[1] : SSet.{u}) 2 2 le_rfl]
        trivial
      exact SSet.degenerate_app_apply hd e
  exact ⟨_, MarkedOver.patternAnodyne_markInitialJoinEdge (hp.prod hr) (.inl (α, z))
    (productConeMap (p α) e) hb ht hw⟩


/-- Case B1 against the edge-marking cofibration. -/
private theorem pushoutProduct_cone_sharp
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (α : A) (a : (Δ[1] : SSet.{u}) ⟶ S')
    (hpα : ∀ e ∈ (sharp.obj (simplicialLeftCone (K α))).marked, e ≫ p α ∈ M)
    (ha : ∀ e ∈ (sharp.obj Δ[1]).marked, e ≫ a ∈ M')
    (P : externalProduct.PushoutObjObj
      (MarkedOver.cell (sharp.map (simplicialLeftConeDiagram.app (K α))) (p α) hpα)
      (MarkedOver.cell (flatToSharp.app Δ[1]) a ha)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  let D := K α
  let C := simplicialLeftCone D
  let j := simplicialLeftConeDiagram.app D
  let f := MarkedOver.cell (sharp.map j) (p α) hpα
  let g := MarkedOver.cell (flatToSharp.app Δ[1]) a ha
  let Q := sharpProductCorner j
  apply anodyne_of_markedCorner hp hq f g P Q
  let c : C ⊗ (Δ[1] : SSet.{u}) ⟶ S ⨯ S' := productBase (Arrow.mk f).right (Arrow.mk g).right
  have hc := (productObj (Arrow.mk f).right (Arrow.mk g).right).property
  let i := sharpProductMarking j
  let k := coneProductFinish D
  have ha' : a ∈ M' := (Category.id_comp a) ▸ ha (𝟙 _) trivial
  have H₁ := sharpProductMarking_anodyne hp hq j (p α) a
    (fun e _ ↦ hc e ⟨trivial, trivial⟩)
  have H₁' : productAnodyne (T := T) (T' := T') p q (MarkedOver.cell i (k.hom ≫ c)
      (fun e he ↦ by rw [← Category.assoc]; exact hc _ (k.map_mem he))) := by
    have hk : k.hom ≫ c = c := Category.id_comp _
    exact ((productAnodyne (T := T) (T' := T') p q).arrow_mk_iso_iff
      (arrowIsoOfMarkedIso (Iso.refl (Arrow.mk i)) ((Category.id_comp c).trans hk.symm))).2 H₁
  have H₂ : productAnodyne (T := T) (T' := T') p q (MarkedOver.cell k c hc) := by
    apply cell_cobase (coneProductFinish_pushout D) c hc
    obtain ⟨hb, H⟩ := initialConeProduct_anodyne hp hq α a ha'
    have hbase : coneProductMap D ≫ c = productConeMap (p α) a := by
      change coneProductMap D ≫ prod.lift (fst C Δ[1] ≫ p α) (snd C Δ[1] ≫ a) = _
      rw [Limits.prod.comp_lift]
      simp only [← Category.assoc, coneProductMap, lift_fst]
      rfl
    exact ((productAnodyne (T := T) (T' := T') p q).arrow_mk_iso_iff
      (arrowIsoOfMarkedIso (Iso.refl (Arrow.mk (markInitialJoinEdge D)))
        ((Category.id_comp _).trans hbase.symm))).2 H
  have H := anodyne_cell_comp i k c hc H₁' H₂
  have hi : Q.ι = i ≫ k := MarkedSSet.hom_ext (Category.comp_id _).symm
  let E : Arrow.mk Q.ι ≅ Arrow.mk (i ≫ k) := Arrow.isoMk (Iso.refl _) (Iso.refl _)
    (by
      change 𝟙 _ ≫ (i ≫ k) = Q.ι ≫ 𝟙 _
      exact (Category.id_comp _).trans (hi.symm.trans (Category.comp_id _).symm))
  exact ((productAnodyne (T := T) (T' := T') p q).arrow_mk_iso_iff
    (arrowIsoOfMarkedIso E (Category.id_comp c))).2 H

end ConeProductFinish


/-- The two generating marked cofibrations, viewed as arrows. -/
private theorem cofibrationGenerator_arrow {U V : MarkedSSet.{u}} (j : U ⟶ V)
    (hj : cofibrationGenerators j) :
    (∃ m : ℕ, Arrow.mk j = Arrow.mk (flat.map (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι)) ∨
      Arrow.mk j = Arrow.mk (flatToSharp.app (Δ[1] : SSet.{u})) := by
  change flatBoundaryGenerators j ∨ edgeMarkingGenerator j at hj
  rcases hj with h | h
  · cases h with
    | mk n => exact Or.inl ⟨n, rfl⟩
  · cases h
    exact Or.inr rfl

private theorem pushoutProduct_generators_sharp
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) (hf : patternAnodyneGenerators M T p f)
    (b : (Δ[1] : SSet.{u}) ⟶ S') (hb : ∀ e ∈ (sharp.obj Δ[1]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj f (MarkedOver.cell (flatToSharp.app Δ[1]) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  cases hf with
  | triangle a _ ha => exact pushoutProduct_triangle_sharp hp hq a ha b hb P
  | tetrahedron a _ ha => exact pushoutProduct_tetrahedron_sharp hp hq a ha b hb P
  | edge a ha => exact pushoutProduct_edge_sharp hp hq a b ha hb P
  | cone α ha => exact pushoutProduct_cone_sharp hp hq α b ha hb P
  | outerHorn n a ht ha => exact pushoutProduct_outerHorn_sharp hp hq n a ha b hb P
  | innerHorn n k h₀ hn a ha => exact pushoutProduct_innerHorn_sharp hp hq n k h₀ hn a ha b hb P
  | join n α a he ha => exact pushoutProduct_join_sharp hp hq n α a ha b hb P

private theorem pushoutProduct_generators_boundary
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) (hf : patternAnodyneGenerators M T p f)
    (m : ℕ) (b : (Δ[m] : SSet.{u}) ⟶ S') (hb : ∀ e ∈ (flat.obj Δ[m]).marked, e ≫ b ∈ M')
    (P : externalProduct.PushoutObjObj f (MarkedOver.cell (flat.map ∂Δ[m].ι) b hb)) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  cases m with
  | zero => exact pushoutProduct_generator_boundary_zero hp hq f hf b hb P
  | succ m =>
    cases hf with
    | triangle a ht ha =>
      let f := MarkedOver.cell (markSubcomplexToSharp (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)) a ha
      have : IsIso f.hom.left.hom := inferInstanceAs (IsIso (𝟙 _))
      exact pushoutProduct_marking_boundary_succ hp hq f m b hb P
    | tetrahedron a ht ha =>
      let f := MarkedOver.cell (flatToSharp.app collapsedTetrahedron) a ha
      have : IsIso f.hom.left.hom := inferInstanceAs (IsIso (𝟙 _))
      exact pushoutProduct_marking_boundary_succ hp hq f m b hb P
    | edge a ha => exact pushoutProduct_edge_boundary hp hq a ha (m + 1) b hb P
    | cone α ha => exact pushoutProduct_cone_boundary_succ hp hq α ha m b hb P
    | outerHorn n a ht ha => exact pushoutProduct_outerHorn_boundary hp hq n a ht ha (m + 1) b hb P
    | innerHorn n k h₀ hn a ha =>
      exact pushoutProduct_innerHorn_boundary hp hq n k h₀ hn a ha (m + 1) b hb P
    | join n α a he ha => exact pushoutProduct_join_boundary_succ hp hq n α a he ha m b hb P

/-- Prove all generator pairs using the actual target structure map of the
cofibration. -/
private theorem pushoutProduct_generator_pairs
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) {X' Y' : MarkedOver M'} (g : X' ⟶ Y')
    (hf : patternAnodyneGenerators M T p f) (hg : sliceCofibrationGenerators g)
    (P : externalProduct.PushoutObjObj f g) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  have := MarkedOver.isLocallyPresentable (hp.prod hq).const_mem
  have transport {U V : MarkedSSet.{u}} (j : U ⟶ V)
      (h : Arrow.mk g.hom.left = Arrow.mk j)
      (lifted : ∀ (b : V.obj ⟶ S') (hb : ∀ e ∈ V.marked, e ≫ b ∈ M')
        (Q : externalProduct.PushoutObjObj f (MarkedOver.cell j b hb)),
        productAnodyne (T := T) (T' := T') p q Q.ι) :
      productAnodyne (T := T) (T' := T') p q P.ι := by
    let e := eqToIso h
    let b := e.inv.right.hom ≫ Y'.obj.hom.hom
    have hb (k : Δ[1] ⟶ V.obj) (hk : k ∈ V.marked) : k ≫ b ∈ M' := by
      rw [← Category.assoc]
      exact Y'.property _ (e.inv.right.map_mem hk)
    let g' := MarkedOver.cell j b hb
    let Q := Functor.PushoutObjObj.ofHasPushout externalProduct f g'
    have he : e.hom.right.hom ≫ b = Y'.obj.hom.hom := by
      have hh : e.hom.right.hom ≫ e.inv.right.hom = 𝟙 _ :=
        congrArg (fun m ↦ m.right.hom) e.hom_inv_id
      change e.hom.right.hom ≫ e.inv.right.hom ≫ Y'.obj.hom.hom = _
      rw [← Category.assoc, hh, Category.id_comp]
    let E : Arrow.mk g ≅ Arrow.mk g' := arrowIsoOfMarkedIso e he
    let E' : Arrow.mk P.ι ≅ Arrow.mk Q.ι :=
      Functor.PushoutObjObj.ι_iso_of_iso_right (f₁ := Arrow.mk f) P Q E
    exact ((productAnodyne (T := T) (T' := T') p q).arrow_mk_iso_iff E').2 (lifted b hb Q)
  rcases cofibrationGenerator_arrow g.hom.left hg with ⟨m, h⟩ | h
  · exact transport _ h (pushoutProduct_generators_boundary hp hq f hf m)
  · exact transport _ h (pushoutProduct_generators_sharp hp hq f hf)


section ProductSymmetry

/-- Postcompose a marked slice with a map between the marked bases. -/
private def markedOverPostcomp {C D : MarkedSSet.{u}} (j : C ⟶ D) :
    MarkedOver C.marked ⥤ MarkedOver D.marked where
  obj X := ⟨MarkedSSetOver.mk X.obj.left (X.obj.hom.hom ≫ j.hom), fun e he ↦ by
    change e ≫ X.obj.hom.hom ≫ j.hom ∈ D.marked
    rw [← Category.assoc]
    exact j.map_mem (X.property _ he)⟩
  map {X Y} f := ObjectProperty.homMk (Over.homMk f.hom.left (MarkedSSet.hom_ext (by
    change f.hom.left.hom ≫ Y.obj.hom.hom ≫ j.hom = X.obj.hom.hom ≫ j.hom
    rw [← Category.assoc]
    exact congrArg (· ≫ j.hom) (congrArg MarkedSSet.Hom.hom (Over.w f.hom)))))
  map_id _ := MarkedOver.hom_ext rfl
  map_comp _ _ := MarkedOver.hom_ext rfl

private theorem preservesColimits_markedOverPostcomp {C D : MarkedSSet.{u}} (j : C ⟶ D) :
    PreservesColimitsOfSize.{u, u} (markedOverPostcomp j) := by
  let : (MarkedOver.toOver C).IsEquivalence := MarkedOver.toOver_isEquivalence C
  let : (MarkedOver.toOver D).IsEquivalence := MarkedOver.toOver_isEquivalence D
  let e : (MarkedOver.toOver C ⋙ Over.map j) ≅ (markedOverPostcomp j ⋙ MarkedOver.toOver D) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)
  let : PreservesColimitsOfSize.{u, u} (markedOverPostcomp j ⋙ MarkedOver.toOver D) :=
    preservesColimits_of_natIso e
  exact preservesColimits_of_reflects_of_preserves (markedOverPostcomp j) (MarkedOver.toOver D)

/-- Change the target structure map of a cell along an equality. -/
private theorem cell_of_base_eq (W : MorphismProperty (MarkedOver M))
    {U V : MarkedSSet.{u}} (i : U ⟶ V) {a b : V.obj ⟶ S} (e : a = b)
    (ha : ∀ k ∈ V.marked, k ≫ a ∈ M) (hb : ∀ k ∈ V.marked, k ≫ b ∈ M)
    (h : W (MarkedOver.cell i b hb)) : W (MarkedOver.cell i a ha) := by
  subst a
  exact h

private noncomputable abbrev productSwap (S S' : SSet.{u}) : S' ⨯ S ⟶ S ⨯ S' :=
  prod.lift prod.snd prod.fst

private theorem productSwap_mem {Z : SSet.{u}} {U : Set (Z ⟶ S)} {V : Set (Z ⟶ S')}
    (f : Z ⟶ S' ⨯ S) (h : f ∈ prodSimplices V U) : f ≫ productSwap S S' ∈ prodSimplices U V := by
  exact (comp_lift_mem_prodSimplices_iff _ _ _).2 ⟨h.2, h.1⟩

private noncomputable abbrev productMarkedBase
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q) : MarkedSSet.{u} :=
  ⟨S ⨯ S', prodSimplices M M', (hp.prod hq).const_mem⟩

private noncomputable abbrev productSwapMarked
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q) :
    productMarkedBase hq hp ⟶ productMarkedBase hp hq :=
  ⟨productSwap S S', fun {e} he ↦ productSwap_mem e he⟩

private theorem swapDiagramLeft (α : A) (x : S' _⦋0⦌) :
    prodPatternDiagram q p (.inr (x, α)) ≫ productSwap S S' =
      prodPatternDiagram p q (.inl (α, x)) := by
  change prod.lift (SSet.const x) (p α) ≫ prod.lift prod.snd prod.fst =
    prod.lift (p α) (SSet.const x)
  simp only [Limits.prod.comp_lift, Limits.prod.lift_fst, Limits.prod.lift_snd]

private theorem swapDiagramRight (β : B) (x : S _⦋0⦌) :
    prodPatternDiagram q p (.inl (β, x)) ≫ productSwap S S' =
      prodPatternDiagram p q (.inr (x, β)) := by
  change prod.lift (q β) (SSet.const x) ≫ prod.lift prod.snd prod.fst =
    prod.lift (SSet.const x) (q β)
  simp only [Limits.prod.comp_lift, Limits.prod.lift_fst, Limits.prod.lift_snd]

/-- Swapping the base sends each of the seven reversed generators to the
corresponding generator over the product pattern. -/
private theorem productAnodyne_swap
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {U V : MarkedOver (prodSimplices M' M)} (f : U ⟶ V)
    (hf : productAnodyne (T := T') (T' := T) q p f) :
    productAnodyne (T := T) (T' := T') p q ((markedOverPostcomp (productSwapMarked hp hq)).map f) := by
  let j := productSwapMarked hp hq
  let F := markedOverPostcomp j
  let W := productAnodyne (M := M) (M' := M') (T := T) (T' := T') p q
  let Dp := prodPatternShape S S' K L
  let qp := prodPatternDiagram p q
  let G := patternAnodyneGenerators (prodSimplices M M') (prodSimplices T T') qp
  have G_le : G ≤ W := patternAnodyneGenerators_le (p := qp)
  have := (preservesColimits_markedOverPostcomp j)
  have : IsWeaklySaturated.{u} (W.inverseImage F) :=
    isWeaklySaturated_inverseImage_of_preservesColimits F W
  have go {X Y : MarkedSSet.{u}} (i : X ⟶ Y) (b : Y.obj ⟶ S' ⨯ S)
      (hb : ∀ e ∈ Y.marked, e ≫ b ∈ prodSimplices M' M)
      (h : ∀ h', W (MarkedOver.cell i (b ≫ j.hom) h')) :
      (W.inverseImage F) (MarkedOver.cell i b hb) := by
    have h' (e : Δ[1] ⟶ Y.obj) (he : e ∈ Y.marked) : e ≫ (b ≫ j.hom) ∈ prodSimplices M M' :=
      (congrArg (· ∈ prodSimplices M M') (Category.assoc e b j.hom)).mp
        (productSwap_mem _ (hb e he))
    exact (W.arrow_mk_iso_iff
      (arrowIsoOfMarkedIso (Iso.refl (Arrow.mk i)) (Category.id_comp _))).2 (h h')
  apply weakSaturation_le (W := W.inverseImage F) _ f hf
  intro X Y g hg
  cases hg with
  | triangle b ht hb =>
    exact go (markSubcomplexToSharp Λ[2, 1]) b hb
      (fun h' ↦ patternAnodyneGenerators_le _ (.triangle _ (productSwap_mem b ht) h'))
  | tetrahedron b ht hb =>
    refine go (flatToSharp.app collapsedTetrahedron) b hb (fun h' ↦ ?_)
    exact patternAnodyneGenerators_le _ (.tetrahedron _ (fun σ ↦
      (congrArg (· ∈ prodSimplices T T') (Category.assoc σ b j.hom)).mp
        (productSwap_mem _ (ht σ))) h')
  | edge b hb =>
    exact go (sharp.map (stdSimplex.δ (1 : Fin 2))) b hb
      (fun h' ↦ patternAnodyneGenerators_le _ (.edge _ h'))
  | cone α hb =>
    cases α with
    | inl x =>
      refine go (sharp.map (simplicialLeftConeDiagram.app (L x.1))) _ hb (fun h' ↦ ?_)
      let β : (A × S' _⦋0⦌) ⊕ (S _⦋0⦌ × B) := .inr (x.2, x.1)
      have hb' (e : Δ[1] ⟶ simplicialLeftCone (L x.1)) (_ : e ∈ (sharp.obj _).marked) :
          e ≫ prodPatternDiagram p q β ∈ prodSimplices M M' := ((hp.prod hq).2.2 β).1 e
      exact cell_of_base_eq W _ (swapDiagramRight x.1 x.2) h' hb'
        (G_le _ (@patternAnodyneGenerators.cone (S ⨯ S') (prodSimplices M M')
          (prodSimplices T T') _ Dp qp β hb'))
    | inr x =>
      refine go (sharp.map (simplicialLeftConeDiagram.app (K x.2))) _ hb (fun h' ↦ ?_)
      let β : (A × S' _⦋0⦌) ⊕ (S _⦋0⦌ × B) := .inl (x.2, x.1)
      have hb' (e : Δ[1] ⟶ simplicialLeftCone (K x.2)) (_ : e ∈ (sharp.obj _).marked) :
          e ≫ prodPatternDiagram p q β ∈ prodSimplices M M' := ((hp.prod hq).2.2 β).1 e
      exact cell_of_base_eq W _ (swapDiagramLeft x.2 x.1) h' hb'
        (G_le _ (@patternAnodyneGenerators.cone (S ⨯ S') (prodSimplices M M')
          (prodSimplices T T') _ Dp qp β hb'))
  | outerHorn n b ht hb =>
    refine go ((firstEdgeMarked n).comapHom Λ[n + 2, 0].ι) b hb (fun h' ↦ ?_)
    exact patternAnodyneGenerators_le _ (.outerHorn n _
      ((congrArg (· ∈ prodSimplices T T') (Category.assoc _ b j.hom)).mp (productSwap_mem _ ht)) h')
  | innerHorn n k h₀ hn b hb =>
    refine go (flat.map Λ[n, k].ι) b hb (fun h' ↦ ?_)
    exact patternAnodyneGenerators_le _ (.innerHorn n k h₀ hn _ h')
  | join n α b he hb =>
    let D := prodPatternShape S' S L K α
    let i := (ofEdges _ (Set.range fun e : Δ[1] ⟶ simplicialLeftCone D ↦
      e ≫ lastVertexCone (n + 1) D)).comapHom ((simplicialJoinFixedRight D).map ∂Δ[n + 1].ι)
    refine go i b hb (fun h' ↦ ?_)
    cases α with
    | inl x =>
      exact G_le _ (@patternAnodyneGenerators.join (S ⨯ S') (prodSimplices M M')
        (prodSimplices T T') _ Dp qp n (.inr (x.2, x.1)) _
        ((Category.assoc _ b j.hom).symm.trans
          ((congrArg (· ≫ j.hom) he).trans (swapDiagramRight x.1 x.2))) h')
    | inr x =>
      exact G_le _ (@patternAnodyneGenerators.join (S ⨯ S') (prodSimplices M M')
        (prodSimplices T T') _ Dp qp n (.inl (x.2, x.1)) _
        ((Category.assoc _ b j.hom).symm.trans
          ((congrArg (· ≫ j.hom) he).trans (swapDiagramLeft x.2 x.1))) h')

end ProductSymmetry


/-- The presentation of the generators used in the source statement. -/
private abbrev sourceGenerators
    (M : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
    (p : ∀ α, simplicialLeftCone (K α) ⟶ S) : MorphismProperty (MarkedOver M) :=
  fun _ _ i ↦
    (∃ b ∈ T, (∀ e, e ≫ b ∈ M) ∧
      Arrow.mk i.hom = Arrow.mk (sliceCell (markSubcomplexToSharp Λ[2, 1]) b)) ∨
    (∃ b : collapsedTetrahedron ⟶ S, (∀ e, e ≫ b ∈ M) ∧ (∀ σ, σ ≫ b ∈ T) ∧
      Arrow.mk i.hom = Arrow.mk (sliceCell (flatToSharp.app collapsedTetrahedron) b)) ∨
    (∃ b ∈ M, Arrow.mk i.hom = Arrow.mk (sliceCell (sharp.map (stdSimplex.δ (1 : Fin 2))) b)) ∨
    (∃ α, Arrow.mk i.hom =
      Arrow.mk (sliceCell (sharp.map (simplicialLeftConeDiagram.app (K α))) (p α))) ∨
    (∃ (n : ℕ) (b : Δ[n + 2] ⟶ S), stdSimplexInitialEdge (n + 1) ≫ b ∈ M ∧
      stdSimplexOuterTriangle n ≫ b ∈ T ∧ Arrow.mk i.hom = Arrow.mk (sliceCell
        ((ofEdges Δ[n + 2] {stdSimplexInitialEdge (n + 1)}).comapHom Λ[n + 2, 0].ι) b)) ∨
    (∃ (n : ℕ) (k : Fin (n + 1)) (b : Δ[n] ⟶ S), 0 < k ∧ k < Fin.last n ∧
      Arrow.mk i.hom = Arrow.mk (sliceCell (flat.map Λ[n, k].ι) b)) ∨
    ∃ (n : ℕ) (α : A) (b : simplicialJoin Δ[n + 1] (K α) ⟶ S),
      lastVertexCone (n + 1) (K α) ≫ b = p α ∧ Arrow.mk i.hom = Arrow.mk
        (sliceCell ((ofEdges _ (Set.range fun e : Δ[1] ⟶ simplicialLeftCone (K α) ↦
          e ≫ lastVertexCone (n + 1) (K α))).comapHom
            ((simplicialJoinFixedRight (K α)).map ∂Δ[n + 1].ι)) b)

private theorem sourceGenerators_eq (M : Set ((Δ[1] : SSet.{u}) ⟶ S))
    (T : Set ((Δ[2] : SSet.{u}) ⟶ S)) (p : ∀ α, simplicialLeftCone (K α) ⟶ S) :
    sourceGenerators M T p = patternAnodyneGenerators M T p := by
  ext X Y i
  exact (patternAnodyneGenerators_iff i).symm


open scoped MonoidalCategory in
/-- The two-factor theorem with the canonical marked pushout-product. -/
private theorem pushoutProduct_canonical_left
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) {X' Y' : MarkedOver M'} (g : X' ⟶ Y')
    (hf : patternAnodyne M T p f) (hg : MarkedOver.cofibrations M' g) :
    productAnodyne (T := T) (T' := T') p q
      (MarkedOver.cell (Arrow.mk f.hom.left □ Arrow.mk g.hom.left).hom
        (productBase Y Y') (productObj Y Y').property) := by
  have := MarkedOver.isLocallyPresentable (hp.prod hq).const_mem
  let P := Functor.PushoutObjObj.ofHasPushout externalProduct f g
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{u}) f.hom.left g.hom.left
  change productAnodyne (T := T) (T' := T') p q
    (MarkedOver.cell Q.ι (productBase Y Y') (productObj Y Y').property)
  exact (markedCorner_anodyne_iff hp hq f g P Q).1
    (pushoutProduct_of_generator_pairs hp hq (by
      intro X Y f X' Y' g hf hg P
      exact pushoutProduct_generator_pairs hp hq f g hf hg P) f g hf hg P)

open scoped MonoidalCategory in
/-- The other order is the same pushout-product after braiding the marked
Cartesian factors and interchanging the product-pattern bases. -/
private theorem pushoutProduct_canonical_right
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) {X' Y' : MarkedOver M'} (g : X' ⟶ Y')
    (hf : MarkedOver.cofibrations M f) (hg : patternAnodyne M' T' q g) :
    productAnodyne (T := T) (T' := T') p q
      (MarkedOver.cell (Arrow.mk f.hom.left □ Arrow.mk g.hom.left).hom
        (productBase Y Y') (productObj Y Y').property) := by
  let a := Arrow.mk f.hom.left
  let b := Arrow.mk g.hom.left
  let I := MarkedOver.cell (a □ b).hom (productBase Y Y') (productObj Y Y').property
  let J := MarkedOver.cell (b □ a).hom (productBase Y' Y) (productObj Y' Y).property
  let j := productSwapMarked hp hq
  let F := markedOverPostcomp j
  have h := productAnodyne_swap hp hq J (pushoutProduct_canonical_left hq hp g f hg hf)
  let E : Arrow.mk I.hom.left ≅ Arrow.mk (F.map J).hom.left :=
    Arrow.PushoutProduct.braiding a b
  have hbase : E.hom.right.hom ≫ (F.obj (Arrow.mk J).right).obj.hom.hom = productBase Y Y' := by
    let U := Y.obj.left
    let V := Y'.obj.left
    let β : (U ⊗ V).obj ⟶ (V ⊗ U).obj := (β_ U V).hom.hom
    change β ≫ productBase Y' Y ≫ productSwap S S' = productBase Y Y'
    have fstβ : β ≫ (fst V U).hom = (snd U V).hom :=
      congrArg MarkedSSet.Hom.hom (braiding_hom_fst U V)
    have sndβ : β ≫ (snd V U).hom = (fst U V).hom :=
      congrArg MarkedSSet.Hom.hom (braiding_hom_snd U V)
    dsimp only [productBase, productSwap]
    simp only [Limits.prod.comp_lift, Limits.prod.lift_fst, Limits.prod.lift_snd, ← Category.assoc]
    exact congrArg₂ Limits.prod.lift (congrArg (· ≫ Y.obj.hom.hom) sndβ)
      (congrArg (· ≫ Y'.obj.hom.hom) fstβ)
  exact ((productAnodyne (T := T) (T' := T') p q).arrow_mk_iso_iff
    (arrowIsoOfMarkedIso E hbase)).2 h

open scoped MonoidalCategory in
/-- Higher Algebra, Proposition B.1.9. The Cartesian pushout-product of
pattern cofibrations is anodyne when either factor is pattern-anodyne. -/
public theorem patternPushoutProductAnodyne : HASpec.PatternPushoutProductAnodyne.{u, v, v'} := by
  unfold HASpec.PatternPushoutProductAnodyne
  dsimp only
  intro S S' M T A K p M' T' B L q hp hq X Y f X' Y' g hf hg h
  change weakSaturation.{u} (sourceGenerators M T p) f ∨
    weakSaturation.{u} (sourceGenerators M' T' q) g at h
  change weakSaturation.{u} (sourceGenerators (prodSimplices M M') (prodSimplices T T')
    (prodPatternDiagram p q)) (MarkedOver.cell (Arrow.mk f.hom.left □ Arrow.mk g.hom.left).hom
      (productBase Y Y') (productObj Y Y').property)
  rw [sourceGenerators_eq, sourceGenerators_eq] at h
  have hGen : sourceGenerators (prodSimplices M M') (prodSimplices T T')
      (prodPatternDiagram p q) = patternAnodyneGenerators (prodSimplices M M')
      (prodSimplices T T') (prodPatternDiagram p q) := by
    ext U V i
    exact (patternAnodyneGenerators_iff i).symm
  rw [hGen]
  rcases h with h | h
  · exact pushoutProduct_canonical_left hp hq f g h hg
  · exact pushoutProduct_canonical_right hp hq f g hf h

end HABook
