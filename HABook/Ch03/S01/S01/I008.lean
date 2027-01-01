module

public import HASpec.Ch03.S01.S01.I008
import all HABook.Ch03.S01.S01.I002
import HABook.Ch03.S01.S01.I006
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherAlgebra.Operad.ConcatenationUniqueness
import HigherToposTheory.Chapter2.HomotopicMorphisms
import LeanFormalizations.Quasicategories.CoherentCylinder
import HigherAlgebra.Operad.FiberProducts
import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import HABook.Ch03.S01.S01.I009
import all HABook.Ch03.S01.S01.I015
import HigherAlgebra.Operad.OrderedBinaryBlockComparison
import all HigherAlgebra.Operad.StrictConcatenation
import all HigherAlgebra.Operad.TensorFunctor
import all HigherAlgebra.Operad.ActiveNullaryProjectionCylinder
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter4.RightAnodyneJoins
import HigherToposTheory.Chapter2.RelativeSliceFibrations
import all HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.Idempotents

/-!
Higher Algebra, Proposition 3.1.1.8, printed pp. 321–322.

The binary step compares two restrictions of the enlarged diagram on
K₀ × K₁▷. To induct on the number of factors, we compare the nested and
flat concatenations over the isomorphism of their finite pointed bases.
This keeps the given concatenation and the canonical map of cones.
-/

open CategoryTheory HigherAlgebra HigherAlgebra.Operad Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HABook

-- In the second coordinate of the cone over L, identify the two cone points.
private noncomputable def mergeConePoints (K : SSet.{u}) :
    simplicialRightCone (simplicialRightCone K) ⟶ simplicialRightCone K :=
  (simplicialJoinAssocIso K (Δ[0] : SSet.{u}) Δ[0]).hom ≫
    simplicialJoinBifunctor.map (𝟙 K ×ₘ
      stdSimplex.isTerminalObj₀.from (simplicialJoin Δ[0] Δ[0]))

private theorem diagram_mergeConePoints (K : SSet.{u}) :
    simplicialRightConeDiagram.app (simplicialRightCone K) ≫ mergeConePoints K = 𝟙 _ := by
  let P : SSet.{u} := Δ[0]
  let t : simplicialJoin P P ⟶ P := stdSimplex.isTerminalObj₀.from _
  change simplicialJoinInl (simplicialJoin K P) P ≫
    ((simplicialJoinAssocIso K P P).hom ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ t)) =
      𝟙 (simplicialJoin K P)
  rw [inl_simplicialJoinAssocIso_hom_assoc, simplicialJoin_map_comp_map, Category.id_comp,
    stdSimplex.isTerminalObj₀.hom_ext (simplicialJoinInl P P ≫ t) (𝟙 P),
    simplicialJoin_map_id]

private theorem coneDiagram_mergeConePoints (K : SSet.{u}) :
    simplicialRightConeFunctor.map (simplicialRightConeDiagram.app K) ≫ mergeConePoints K =
      𝟙 _ := by
  let P : SSet.{u} := Δ[0]
  let t : simplicialJoin P P ⟶ P := stdSimplex.isTerminalObj₀.from _
  change simplicialJoinBifunctor.map (simplicialJoinInl K P ×ₘ 𝟙 P) ≫
    ((simplicialJoinAssocIso K P P).hom ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ t)) =
      𝟙 (simplicialJoin K P)
  rw [mapInl_simplicialJoinAssocIso_hom_assoc, simplicialJoin_map_comp_map, Category.id_comp,
    stdSimplex.isTerminalObj₀.hom_ext (simplicialJoinInr P P ≫ t) (𝟙 P),
    simplicialJoin_map_id]

private theorem conePoint_mergeConePoints {X K : SSet.{u}} (x : X ⟶ (Δ[0] : SSet.{u})) :
    simplicialRightConeFunctor.map (x ≫ simplicialRightConePoint.app K) ≫ mergeConePoints K =
      stdSimplex.isTerminalObj₀.from _ ≫ simplicialRightConePoint.app K := by
  let P : SSet.{u} := Δ[0]
  let t : simplicialJoin P P ⟶ P := stdSimplex.isTerminalObj₀.from _
  change simplicialJoinBifunctor.map ((x ≫ simplicialJoinInr K P) ×ₘ 𝟙 P) ≫
    ((simplicialJoinAssocIso K P P).hom ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ t)) =
      stdSimplex.isTerminalObj₀.from (simplicialJoin X P) ≫ simplicialJoinInr K P
  rw [← Category.id_comp (𝟙 (Δ[0] : SSet.{u})),
    ← simplicialJoin_map_comp_map, Category.assoc, mapInr_simplicialJoinAssocIso_hom_assoc,
    simplicialJoinInr_naturality]
  rw [← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext
      (simplicialJoinBifunctor.map (x ×ₘ 𝟙 P) ≫ t) (stdSimplex.isTerminalObj₀.from _)]

private noncomputable def binaryConeExtension (K : Fin 2 → SSet.{u}) :
    simplicialRightCone (K 0 ⊗ simplicialRightCone (K 1)) ⟶
      ∏ᶜ (fun i ↦ simplicialRightCone (K i)) :=
  Pi.lift fun i ↦ Fin.cases
    (simplicialRightConeFunctor.map (fst _ _))
    (fun j ↦ Fin.cases
      (simplicialRightConeFunctor.map (snd _ _) ≫ mergeConePoints (K 1))
      (fun k ↦ k.elim0) j) i

private noncomputable abbrev binaryConeBaseInclusion (K : Fin 2 → SSet.{u}) :
    (∏ᶜ K) ⟶ K 0 ⊗ simplicialRightCone (K 1) :=
  lift (Pi.π K 0) (Pi.π K 1 ≫ simplicialRightConeDiagram.app (K 1))

private noncomputable abbrev binaryConeApexSlice (K : Fin 2 → SSet.{u}) :
    K 0 ⟶ K 0 ⊗ simplicialRightCone (K 1) :=
  lift (𝟙 (K 0))
    (stdSimplex.isTerminalObj₀.from (K 0) ≫ simplicialRightConePoint.app (K 1))

private theorem mono_binaryConeApexSlice (K : Fin 2 → SSet.{u}) :
    Mono (binaryConeApexSlice K) := by
  have h : binaryConeApexSlice K ≫ fst _ _ = 𝟙 (K 0) := by
    simp [binaryConeApexSlice]
  exact mono_of_mono_fac h

private theorem mono_binaryConeBaseInclusion (K : Fin 2 → SSet.{u})
    [Mono (simplicialRightConeDiagram.app (K 1))] :
    Mono (binaryConeBaseInclusion K) := by
  constructor
  intro Z g h eq
  apply Pi.hom_ext
  intro i
  fin_cases i
  · simpa [binaryConeBaseInclusion, Category.assoc] using congrArg (· ≫ fst _ _) eq
  · apply (cancel_mono (simplicialRightConeDiagram.app (K 1))).1
    simpa [binaryConeBaseInclusion, Category.assoc] using congrArg (· ≫ snd _ _) eq

/-- Restriction along the product diagram inclusion recovers the exact cone of the target. -/
private theorem binaryConeExtension_restrict (K : Fin 2 → SSet.{u}) :
    simplicialRightConeFunctor.map (binaryConeBaseInclusion K) ≫
      binaryConeExtension K =
        Pi.lift (fun i ↦ simplicialRightConeFunctor.map (Pi.π K i)) := by
  apply Pi.hom_ext
  intro i
  fin_cases i
  · simp [binaryConeExtension, ← Functor.map_comp]
  · simp only [binaryConeExtension, Category.assoc, Pi.lift_comp_π]
    change _ ≫ (simplicialRightConeFunctor.map (snd _ _) ≫ mergeConePoints (K 1)) = _
    rw [← Category.assoc, ← Functor.map_comp, binaryConeBaseInclusion,
      CartesianMonoidalCategory.lift_snd, Functor.map_comp, Category.assoc, coneDiagram_mergeConePoints]
    exact Category.comp_id _

/-- At the second cone point, the extended cone uses the first cone and the constant point. -/
private theorem binaryConeExtension_restrict_apex (K : Fin 2 → SSet.{u}) :
    simplicialRightConeFunctor.map (binaryConeApexSlice K) ≫ binaryConeExtension K =
      Pi.lift (fun i : Fin 2 ↦
        show simplicialRightCone (K 0) ⟶ simplicialRightCone (K i) from
        Fin.cases (𝟙 (simplicialRightCone (K 0)))
        (fun k ↦ Fin.cases
          (stdSimplex.isTerminalObj₀.from _ ≫ simplicialRightConePoint.app (K 1))
          (fun l ↦ l.elim0) k) i) := by
  apply Pi.hom_ext
  intro i
  fin_cases i
  · simp [binaryConeExtension, ← Functor.map_comp]
  · simp only [binaryConeExtension, Category.assoc, Pi.lift_comp_π]
    change _ ≫ (simplicialRightConeFunctor.map (snd _ _) ≫ mergeConePoints (K 1)) = _
    rw [← Category.assoc, ← Functor.map_comp, binaryConeApexSlice,
      CartesianMonoidalCategory.lift_snd, conePoint_mergeConePoints]
    rfl

/-- The slice of the enlarged diagram at the second cone point is cofinal. -/
private theorem isCofinal_binaryConeApexSlice (K : Fin 2 → SSet.{u}) :
    IsCofinal (binaryConeApexSlice K) := by
  let t := stdSimplex.isTerminalObj₀.from (K 0)
  let e : K 0 ≅ K 0 ⊗ (Δ[0] : SSet.{u}) :=
    { hom := lift (𝟙 _) t
      inv := fst _ _
      hom_inv_id := CartesianMonoidalCategory.lift_fst _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · apply stdSimplex.isTerminalObj₀.hom_ext }
  let : IsIso e.hom := e.isIso_hom
  have he : e.hom ≫ (K 0 ◁ simplicialRightConePoint.app (K 1)) = binaryConeApexSlice K :=
    CartesianMonoidalCategory.lift_whiskerLeft _ _ _
  rw [← he]
  exact (isCofinal_of_isIso e.hom).comp
    ((isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint (K 1))).whiskerLeft _)

/-- The extension composed with the given concatenation restricts to the reviewed product cone. -/
private theorem binaryConcatenation_restrict {X : SSet.{u}} (K : Fin 2 → SSet.{u})
    (pbar : ∀ i, simplicialRightCone (K i) ⟶ X)
    (F : (∏ᶜ fun _ : Fin 2 ↦ X) ⟶ X) :
    simplicialRightConeFunctor.map (binaryConeBaseInclusion K) ≫
        (binaryConeExtension K ≫ Limits.Pi.map pbar ≫ F) =
      Pi.lift (fun i ↦ simplicialRightConeFunctor.map (Pi.π K i) ≫ pbar i) ≫ F := by
  rw [← Category.assoc, binaryConeExtension_restrict]
  simp only [← Category.assoc]
  apply congrArg (· ≫ F)
  apply Pi.hom_ext
  intro i
  simp

private theorem terminal_comp_point {A X : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ X) :
    stdSimplex.isTerminalObj₀.from A ≫ v = SSet.const (SSet.yonedaEquiv v) := by
  have hv : v = (SSet.const (SSet.yonedaEquiv v) : (Δ[0] : SSet.{u}) ⟶ X) :=
    (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)).symm
  calc
    _ = stdSimplex.isTerminalObj₀.from A ≫ (SSet.const (SSet.yonedaEquiv v) :
        (Δ[0] : SSet.{u}) ⟶ X) := congrArg (_ ≫ ·) hv
    _ = _ := SSet.comp_const _ _

/-- On the apex slice the concatenation has the precise fixed second argument tested by
the operadic colimit hypothesis for the first diagram. -/
private theorem binaryConcatenation_restrict_apex {X : SSet.{u}} (K : Fin 2 → SSet.{u})
    (pbar : ∀ i, simplicialRightCone (K i) ⟶ X)
    (F : (∏ᶜ fun _ : Fin 2 ↦ X) ⟶ X) :
    simplicialRightConeFunctor.map (binaryConeApexSlice K) ≫
        (binaryConeExtension K ≫ Limits.Pi.map pbar ≫ F) =
      pbar 0 ≫ Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 X else
        SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app (K 1) ≫ pbar 1))) ≫ F := by
  rw [← Category.assoc, binaryConeExtension_restrict_apex]
  simp only [← Category.assoc]
  congr 1
  apply Pi.hom_ext
  intro i
  fin_cases i
  · simp
  · simp only [Category.assoc, Pi.map_π, Pi.lift_comp_π_assoc, Pi.lift_comp_π]
    change (stdSimplex.isTerminalObj₀.from _ ≫ simplicialRightConePoint.app (K 1)) ≫ pbar 1 =
      pbar 0 ≫ SSet.const _
    rw [Category.assoc, terminal_comp_point, SSet.comp_const]

/-- On a vertex of the first diagram, the enlarged diagram is the second cone
with the first argument fixed. These are the slices tested in HA Lemma 3.1.1.9. -/
private theorem binaryConcatenation_restrict_vertex {X : SSet.{u}} (K : Fin 2 → SSet.{u})
    (pbar : ∀ i, simplicialRightCone (K i) ⟶ X)
    (F : (∏ᶜ fun _ : Fin 2 ↦ X) ⟶ X) (v : (Δ[0] : SSet.{u}) ⟶ K 0) :
    let L := K 0 ⊗ simplicialRightCone (K 1)
    let j : simplicialRightCone (K 1) ⟶ L :=
      lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _)
    j ≫ simplicialRightConeDiagram.app L ≫ binaryConeExtension K ≫ Limits.Pi.map pbar ≫ F =
      pbar 1 ≫ Pi.lift (fun i : Fin 2 ↦ if i = 0 then
        SSet.const (SSet.yonedaEquiv (v ≫ simplicialRightConeDiagram.app (K 0) ≫ pbar 0))
        else 𝟙 X) ≫ F := by
  intro L j
  have hj₀ : j ≫ fst (K 0) (simplicialRightCone (K 1)) =
      stdSimplex.isTerminalObj₀.from _ ≫ v := CartesianMonoidalCategory.lift_fst _ _
  have hj₁ : j ≫ snd (K 0) (simplicialRightCone (K 1)) =
      𝟙 _ := CartesianMonoidalCategory.lift_snd _ _
  simp only [← Category.assoc]
  apply congrArg (· ≫ F)
  apply Pi.hom_ext
  intro i
  fin_cases i
  · simp only [Category.assoc, Pi.map_π, binaryConeExtension, Pi.lift_comp_π_assoc, Pi.lift_comp_π]
    change _ ≫ simplicialRightConeDiagram.app _ ≫
      simplicialRightConeFunctor.map (fst _ _) ≫ pbar 0 = pbar 1 ≫ SSet.const _
    rw [← simplicialRightConeDiagram.naturality_assoc, Functor.id_map, ← Category.assoc,
      hj₀, Category.assoc, terminal_comp_point, SSet.comp_const]
  · simp only [Category.assoc, Pi.map_π, binaryConeExtension, Pi.lift_comp_π_assoc, Pi.lift_comp_π]
    change _ ≫ simplicialRightConeDiagram.app _ ≫
      simplicialRightConeFunctor.map (snd _ _) ≫ mergeConePoints (K 1) ≫ pbar 1 =
        pbar 1 ≫ 𝟙 X
    rw [← simplicialRightConeDiagram.naturality_assoc, Functor.id_map, ← Category.assoc,
      hj₁, Category.id_comp, ← Category.assoc,
      diagram_mergeConePoints, Category.id_comp, Category.comp_id]

/-- Pasting the two comparisons uses the base change of the first comparison
along the second restriction in the base. -/
private theorem trivialKanFibrations_pasteComparisons
    {X₀ X₁ X₂ Y₀ Y₁ Y₂ : SSet.{u}}
    (x₁ : X₁ ⟶ X₀) (x₂ : X₂ ⟶ X₁) (y₁ : Y₁ ⟶ Y₀) (y₂ : Y₂ ⟶ Y₁)
    (v₀ : X₀ ⟶ Y₀) (v₁ : X₁ ⟶ Y₁) (v₂ : X₂ ⟶ Y₂)
    (h₁ : x₁ ≫ v₀ = v₁ ≫ y₁) (h₂ : x₂ ≫ v₁ = v₂ ≫ y₂)
    (hf₁ : trivialKanFibrations (pullback.lift x₁ v₁ h₁))
    (hf₂ : trivialKanFibrations (pullback.lift x₂ v₂ h₂)) :
    trivialKanFibrations (pullback.lift (x₂ ≫ x₁) v₂
      (by rw [Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc])) := by
  let rightRestriction : pullback v₀ (y₂ ≫ y₁) ⟶ pullback v₀ y₁ :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ y₂)
      (by rw [Category.assoc, pullback.condition])
  let comparisonBaseChange : pullback v₁ y₂ ⟶ pullback v₀ (y₂ ≫ y₁) :=
    pullback.lift (pullback.fst _ _ ≫ x₁) (pullback.snd _ _)
      (by rw [Category.assoc, h₁, ← Category.assoc, pullback.condition, Category.assoc])
  have hRight : IsPullback (pullback.snd v₀ (y₂ ≫ y₁)) rightRestriction y₂
      (pullback.snd v₀ y₁) := by
    apply IsPullback.of_bot (t := (IsPullback.of_hasPullback v₀ y₁).flip)
    · simpa only [rightRestriction, pullback.lift_fst] using
        (IsPullback.of_hasPullback v₀ (y₂ ≫ y₁)).flip
    · exact (pullback.lift_snd _ _ _).symm
  have hLeft : IsPullback (pullback.fst v₁ y₂) comparisonBaseChange
      (pullback.lift x₁ v₁ h₁) rightRestriction := by
    apply IsPullback.flip
    apply IsPullback.of_right (t := hRight)
    · simpa only [comparisonBaseChange, pullback.lift_snd] using
        (IsPullback.of_hasPullback v₁ y₂).flip
    · apply pullback.hom_ext
      · simp [comparisonBaseChange, rightRestriction]
      · simp [comparisonBaseChange, rightRestriction, pullback.condition]
  have hComposite : pullback.lift x₂ v₂ h₂ ≫ comparisonBaseChange =
      pullback.lift (x₂ ≫ x₁) v₂
        (by rw [Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc]) := by
    apply pullback.hom_ext <;> simp [comparisonBaseChange]
  rw [← hComposite]
  exact trivialKanFibrations.comp_mem _ _ hf₂ (trivialKanFibrations.of_isPullback hLeft hf₁)

private noncomputable abbrev underWithTarget {A X P : SSet.{u}}
    (d : A ⟶ X) (s : P ⟶ X) : SSet.{u} :=
  pullback s (simplicialUndercategoryProjection d)

private noncomputable def underWithTargetMap {A B X Y P Q : SSet.{u}}
    (d : B ⟶ X) (e : A ⟶ Y) (i : A ⟶ B) (f : X ⟶ Y) (he : i ≫ d ≫ f = e)
    (s : P ⟶ X) (t : Q ⟶ Y) (g : P ⟶ Q) (hg : g ≫ t = s ≫ f) :
    underWithTarget d s ⟶ underWithTarget e t :=
  pullback.lift (pullback.fst _ _ ≫ g)
    (pullback.snd _ _ ≫ simplicialUndercategoryChange d i f he)
    (by rw [Category.assoc, hg, Category.assoc (pullback.snd _ _),
      simplicialUndercategoryChange_projection, pullback.condition_assoc])

private theorem underWithTargetMap_comp {A B D X Y Z P Q R : SSet.{u}}
    (d : D ⟶ X) (e : B ⟶ Y) (k : A ⟶ Z)
    (i : B ⟶ D) (j : A ⟶ B) (f : X ⟶ Y) (g : Y ⟶ Z)
    (he : i ≫ d ≫ f = e) (hk : j ≫ e ≫ g = k)
    (s : P ⟶ X) (t : Q ⟶ Y) (z : R ⟶ Z)
    (a : P ⟶ Q) (b : Q ⟶ R) (ha : a ≫ t = s ≫ f) (hb : b ≫ z = t ≫ g) :
    underWithTargetMap d e i f he s t a ha ≫ underWithTargetMap e k j g hk t z b hb =
      underWithTargetMap d k (j ≫ i) (f ≫ g)
        (by simpa only [Category.assoc] using
          (congrArg (fun e' ↦ j ≫ e' ≫ g) he).trans hk)
        s z (a ≫ b) (by rw [Category.assoc, hb, ← Category.assoc a, ha, Category.assoc]) := by
  have hChange : simplicialUndercategoryChange d i f he ≫ simplicialUndercategoryChange e j g hk =
      simplicialUndercategoryChange d (j ≫ i) (f ≫ g)
        (by simpa only [Category.assoc] using
          (congrArg (fun e' ↦ j ≫ e' ≫ g) he).trans hk) := by
    let U := simplicialUndercategory d
    apply (simplicialUndercategoryHomEquiv k U).injective
    apply Subtype.ext
    have h₁ := simplicialUndercategoryHomEquiv_change d i f he (𝟙 U)
    rw [Category.id_comp] at h₁
    have h₂ := simplicialUndercategoryHomEquiv_change (r := k) d (j ≫ i) (f ≫ g)
      (by simpa only [Category.assoc] using
        (congrArg (fun e' ↦ j ≫ e' ≫ g) he).trans hk) (𝟙 U)
    rw [Category.id_comp] at h₂
    rw [simplicialUndercategoryHomEquiv_change, h₁, h₂]
    simp only [← Category.assoc, ← Functor.map_comp, prod_comp, Category.comp_id]
  apply pullback.hom_ext
  · simp [underWithTargetMap]
  · simp only [underWithTargetMap, Category.assoc, pullback.lift_snd_assoc, pullback.lift_snd, hChange]

private noncomputable abbrev underWithTargetRestrict {A B X P : SSet.{u}}
    (d : B ⟶ X) (e : A ⟶ X) (i : A ⟶ B) (he : i ≫ d = e) (s : P ⟶ X) :
    underWithTarget d s ⟶ underWithTarget e s :=
  underWithTargetMap d e i (𝟙 X) (by simpa only [Category.comp_id] using he)
    s s (𝟙 P) (by simp)

private noncomputable abbrev underWithTargetPostcompose {B X Y P Q : SSet.{u}}
    (d : B ⟶ X) (f : X ⟶ Y) (s : P ⟶ X) (t : Q ⟶ Y) (a : P ⟶ Q) (ha : a ≫ t = s ≫ f) :
    underWithTarget d s ⟶ underWithTarget (d ≫ f) t :=
  underWithTargetMap d (d ≫ f) (𝟙 B) f (Category.id_comp _) s t a ha

private theorem underWithTargetRestrict_postcompose {A B X Y P Q : SSet.{u}}
    (d : B ⟶ X) (e : A ⟶ X) (i : A ⟶ B) (he : i ≫ d = e)
    (f : X ⟶ Y) (s : P ⟶ X) (t : Q ⟶ Y) (a : P ⟶ Q) (ha : a ≫ t = s ≫ f) :
    underWithTargetRestrict d e i he s ≫ underWithTargetPostcompose e f s t a ha =
      underWithTargetPostcompose d f s t a ha ≫
        underWithTargetRestrict (d ≫ f) (e ≫ f) i (by rw [← Category.assoc, he]) t := by
  simp only [underWithTargetRestrict, underWithTargetPostcompose, underWithTargetMap_comp,
    Category.id_comp, Category.comp_id]

private theorem underWithTargetRestrict_comp {A B D X P : SSet.{u}}
    (d : D ⟶ X) (e : B ⟶ X) (k : A ⟶ X)
    (i : B ⟶ D) (j : A ⟶ B) (he : i ≫ d = e) (hk : j ≫ e = k) (s : P ⟶ X) :
    underWithTargetRestrict d e i he s ≫ underWithTargetRestrict e k j hk s =
      underWithTargetRestrict d k (j ≫ i) (by rw [Category.assoc, he, hk]) s := by
  simp only [underWithTargetRestrict, underWithTargetMap_comp, Category.comp_id]

private noncomputable abbrev underWithTargetComparison {A B X Y P Q : SSet.{u}}
    (d : B ⟶ X) (e : A ⟶ X) (i : A ⟶ B) (he : i ≫ d = e)
    (f : X ⟶ Y) (s : P ⟶ X) (t : Q ⟶ Y) (a : P ⟶ Q) (ha : a ≫ t = s ≫ f) :=
  pullback.lift (underWithTargetRestrict d e i he s) (underWithTargetPostcompose d f s t a ha)
    (underWithTargetRestrict_postcompose d e i he f s t a ha)

/-- The actual arity-one relative comparisons paste across the enlarged diagram.
The second trivial Kan hypothesis is the comparison required from HA 3.1.1.9. -/
private theorem trivialKanFibrations_underWithTargetComparison_comp
    {A B D X Y P Q : SSet.{u}} (d : D ⟶ X) (e : B ⟶ X) (k : A ⟶ X)
    (i : B ⟶ D) (j : A ⟶ B) (he : i ≫ d = e) (hk : j ≫ e = k)
    (f : X ⟶ Y) (s : P ⟶ X) (t : Q ⟶ Y) (a : P ⟶ Q) (ha : a ≫ t = s ≫ f)
    (hFirst : trivialKanFibrations (underWithTargetComparison d e i he f s t a ha))
    (hSecond : trivialKanFibrations (underWithTargetComparison e k j hk f s t a ha)) :
    trivialKanFibrations
      (underWithTargetComparison d k (j ≫ i) (by rw [Category.assoc, he, hk]) f s t a ha) := by
  let x₁ := underWithTargetRestrict e k j hk s
  let x₂ := underWithTargetRestrict d e i he s
  have he' : i ≫ (d ≫ f) = e ≫ f := by rw [← Category.assoc, he]
  have hk' : j ≫ (e ≫ f) = k ≫ f := by rw [← Category.assoc, hk]
  let y₁ := underWithTargetRestrict (e ≫ f) (k ≫ f) j hk' t
  let y₂ := underWithTargetRestrict (d ≫ f) (e ≫ f) i he' t
  let v₀ := underWithTargetPostcompose k f s t a ha
  let v₁ := underWithTargetPostcompose e f s t a ha
  let v₂ := underWithTargetPostcompose d f s t a ha
  have h₁ : x₁ ≫ v₀ = v₁ ≫ y₁ := underWithTargetRestrict_postcompose e k j hk f s t a ha
  have h₂ : x₂ ≫ v₁ = v₂ ≫ y₂ := underWithTargetRestrict_postcompose d e i he f s t a ha
  let comparisonData
      (x : underWithTarget d s ⟶ underWithTarget k s)
      (y : underWithTarget (d ≫ f) t ⟶ underWithTarget (k ≫ f) t) : Prop :=
    ∃ w : x ≫ v₀ = v₂ ≫ y, trivialKanFibrations (pullback.lift x v₂ w)
  have hComparison : comparisonData (x₂ ≫ x₁) (y₂ ≫ y₁) :=
    ⟨by rw [Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc],
      trivialKanFibrations_pasteComparisons x₁ x₂ y₁ y₂ v₀ v₁ v₂ h₁ h₂ hSecond hFirst⟩
  have hx := underWithTargetRestrict_comp d e k i j he hk s
  have hy := underWithTargetRestrict_comp (d ≫ f) (e ≫ f) (k ≫ f) i j he' hk' t
  rw [hx, hy] at hComparison
  exact hComparison.choose_spec

/-- Reindex the actual product diagram by two blocks, retaining the original order
inside each block. The inverse is obtained by flattening and reindexing. -/
private noncomputable def regroupProduct {n : ℕ} (K : Fin n → SSet.{u})
    (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n) :
    ∏ᶜ K ≅ ∏ᶜ (fun j ↦ ∏ᶜ (fun i ↦ K (e ⟨j, i⟩))) :=
  (Pi.reindex e K).symm ≪≫
    (piPiIso (fun j ↦ Fin (m j)) (fun j i ↦ K (e ⟨j,i⟩))).symm

private theorem regroupProduct_proj {n : ℕ} (K : Fin n → SSet.{u})
    (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n) (j : Fin 2) (i : Fin (m j)) :
    (regroupProduct K m e).hom ≫ Pi.π (fun j ↦ ∏ᶜ (fun k ↦ K (e ⟨j, k⟩))) j ≫
      Pi.π (fun k ↦ K (e ⟨j, k⟩)) i = Pi.π K (e ⟨j,i⟩) := by
  simp only [regroupProduct, Iso.trans_hom, Iso.symm_hom, piPiIso, Category.assoc,
    Pi.lift_comp_π_assoc, Pi.lift_comp_π]
  exact Pi.reindex_inv_π e K ⟨j,i⟩

/-- Regrouping the cone via the product isomorphism changes only the concatenation
functor. The cone maps into the individual factors are exactly the reviewed maps. -/
private theorem regroupCone {n : ℕ} {A : SSet.{u}} (K : Fin n → SSet.{u})
    (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n)
    (pbar : ∀ i, simplicialRightCone (K i) ⟶ A)
    (G : ∀ j, (∏ᶜ fun _ : Fin (m j) ↦ A) ⟶ A)
    (F : (∏ᶜ fun _ : Fin 2 ↦ A) ⟶ A) :
    let L := fun j ↦ ∏ᶜ fun i ↦ K (e ⟨j, i⟩)
    let d := fun j ↦ Pi.lift (fun i ↦
      simplicialRightConeFunctor.map (Pi.π (fun k ↦ K (e ⟨j, k⟩)) i) ≫ pbar (e ⟨j, i⟩)) ≫ G j
    simplicialRightConeFunctor.map (regroupProduct K m e).hom ≫
        Pi.lift (fun j ↦ simplicialRightConeFunctor.map (Pi.π L j) ≫ d j) ≫ F =
      Pi.lift (fun i ↦ simplicialRightConeFunctor.map (Pi.π K i) ≫ pbar i) ≫
        Pi.lift (fun j ↦ Pi.lift (fun i ↦ Pi.π (fun _ : Fin n ↦ A) (e ⟨j,i⟩)) ≫ G j) ≫ F := by
  intro L d
  rw [← Category.assoc, ← Category.assoc _ _ F]
  apply congrArg (· ≫ F)
  apply Pi.hom_ext
  intro j
  simp only [Category.assoc, Pi.lift_comp_π, d]
  simp only [← Category.assoc]
  apply congrArg (· ≫ G j)
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, Pi.lift_comp_π, ← Functor.map_comp_assoc,
    regroupProduct_proj, L]

/-- Transposition on the source of the supplied functor realizes the other slice
with exactly the same fixed vertex and the same varying cone. -/
private theorem transposeSlice {D A : SSet.{u}} (d : D ⟶ A) (c : A _⦋0⦌)
    (F : (∏ᶜ fun _ : Fin 2 ↦ A) ⟶ A) :
    d ≫ Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const c) ≫
      Pi.lift (fun i ↦ Pi.π (fun _ : Fin 2 ↦ A) (Equiv.swap 0 1 i)) ≫ F =
    d ≫ Pi.lift (fun i : Fin 2 ↦ if i = 0 then SSet.const c else 𝟙 _) ≫ F := by
  congr 1
  rw [← Category.assoc]
  apply congrArg (· ≫ F)
  apply Pi.hom_ext
  intro i
  fin_cases i <;> simp

open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open HigherAlgebra.Operad.OrderedBinary
open HABook.OrderedComparison

section
variable {A D : SSet.{u}} (F : (∏ᶜ fun _ : Fin 2 ↦ A) ⟶ A)

private noncomputable def combine (a b : D ⟶ A) : D ⟶ A :=
  Pi.lift (fun i : Fin 2 ↦ if i = 0 then a else b) ≫ F

private theorem combine_pre {B : SSet.{u}} (f : B ⟶ D) (a b : D ⟶ A) :
    f ≫ combine F a b = combine F (f ≫ a) (f ≫ b) := by
  unfold combine
  rw [← Category.assoc]
  apply congrArg (· ≫ F)
  apply Pi.hom_ext
  intro i
  fin_cases i <;> simp

private theorem combine_const (a : D ⟶ A) (c : A _⦋0⦌) :
    a ≫ combine F (𝟙 A) (SSet.const c) = combine F a (SSet.const c) := by
  rw [combine_pre, Category.comp_id, SSet.comp_const]

private theorem combine_swap
    (hs : AreHomotopic F (Pi.lift (fun i ↦ Pi.π (fun _ : Fin 2 ↦ A)
      (Equiv.swap 0 1 i)) ≫ F)) (a b : D ⟶ A) :
    AreHomotopic (combine F a b) (combine F b a) := by
  have h := hs.comp_left (Pi.lift (fun i : Fin 2 ↦ if i = 0 then a else b))
  rw [← Category.assoc] at h
  have eq : Pi.lift (fun i : Fin 2 ↦ if i = 0 then a else b) ≫
      Pi.lift (fun i ↦ Pi.π (fun _ : Fin 2 ↦ A) (Equiv.swap 0 1 i)) =
      Pi.lift (fun i : Fin 2 ↦ if i = 0 then b else a) := by
    apply Pi.hom_ext
    intro i
    fin_cases i <;> simp
  rw [eq] at h
  exact h

private theorem combine_absorb
    (hs : AreHomotopic F (Pi.lift (fun i ↦ Pi.π (fun _ : Fin 2 ↦ A)
      (Equiv.swap 0 1 i)) ≫ F))
    (ha : ∀ {B : SSet.{u}} (x y z : B ⟶ A),
      AreHomotopic (combine F x (combine F y z)) (combine F (combine F x y) z))
    (a b : D ⟶ A) (c : A _⦋0⦌) :
    AreHomotopic (combine F (combine F a (SSet.const c)) b)
      (combine F a b ≫ combine F (𝟙 A) (SSet.const c)) := by
  have h := (combine_swap F hs b a).comp_right (combine F (𝟙 A) (SSet.const c))
  rw [combine_const F (combine F b a)] at h
  exact (combine_swap F hs _ b).trans ((ha b a (SSet.const c)).trans h)

private theorem combine_constant_pair (x y : A _⦋0⦌) :
    combine F (SSet.const (X := D) x) (SSet.const y) =
      SSet.const ((combine F (𝟙 A) (SSet.const y)).app (op ⦋0⦌) x) := by
  rw [← combine_const F (SSet.const x), SSet.const_comp]

private theorem combine_join (K : Fin 2 → SSet.{u})
    (d : ∀ i, simplicialRightCone (K i) ⟶ A) :
    Pi.lift (fun i ↦ simplicialRightConeFunctor.map (Pi.π K i) ≫ d i) ≫ F =
      combine F (simplicialRightConeFunctor.map (Pi.π K 0) ≫ d 0)
        (simplicialRightConeFunctor.map (Pi.π K 1) ≫ d 1) := by
  unfold combine
  apply congrArg (· ≫ F)
  apply Pi.hom_ext
  intro i
  fin_cases i <;> simp
end

section
open StrictConcatenation
open HigherToposTheory.SliceClassification (areHomotopic_of_homotopy homEdge_yoneda)
open HigherAlgebra.Quasicategory (homotopyOfCylinder)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)

/-- The unique block accounts for every non-basepoint. -/
private theorem singleBlockIso (M : Fin 1 → FinitePointed.{u}) :
    IsIso (orderedBlockProjection M 0) := by
  obtain ⟨α, hα⟩ := (orderedBlockDecomposition M).2
  let g : M 0 ⟶ finConcatObj M :=
    ⟨fun x ↦ x.map (fun y ↦ α ⟨⟨0⟩, y⟩), rfl⟩
  refine ⟨⟨g, Pointed.Hom.ext (funext ?_), Pointed.Hom.ext (funext ?_)⟩⟩
  · rintro (_ | y)
    · rfl
    obtain ⟨⟨i, z⟩, rfl⟩ := α.surjective y
    have h : i = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact congrArg g.toFun (hα ⟨⟨0⟩, z⟩)
  · rintro (_ | y)
    · rfl
    exact hα ⟨⟨0⟩, y⟩

private theorem singleComparison {X : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u})
    {F : (∏ᶜ fun _ : Fin 1 ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})}
    (hF : IsConcat 1 p F) :
    AreHomotopic (F ≫ (actSub p).ι) (Pi.π _ 0 ≫ (actSub p).ι) := by
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 inferInstance
  obtain ⟨H, h₀, h₁, hb, he⟩ := hF.2 0
  apply areHomotopic_of_homotopy (homotopyOfCylinder H h₀ h₁)
  intro v
  rw [← isEquivalenceEdge_edge_iff, homEdge_yoneda]
  apply isEquivalenceEdge_of_cocartesian p _ (he v)
  rw [Category.assoc, hb]
  let a := Limits.Pi.map (fun _ : Fin 1 ↦ (actSub p).ι ≫ p)
  change IsEquivalenceEdge (lift (SSet.const v) (𝟙 Δ[1]) ≫ (a ▷ Δ[1]) ≫ finProjNerve 1 0)
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, finProjNerve_slice]
  exact @nerveEdge_equiv_of_iso _ _ _ (singleBlockIso _)
end

private theorem binaryMapCongr {D A : SSet.{u}} [A.Quasicategory]
    (F : (∏ᶜ fun _ : Fin 2 ↦ A) ⟶ A)
    {a b : Fin 2 → (D ⟶ A)} (h : ∀ i, AreHomotopic (a i) (b i)) :
    AreHomotopic (Pi.lift a ≫ F) (Pi.lift b ≫ F) := by
  let P := fun _ : ULift.{u} (Fin 2) ↦ A
  let t := Pi.lift (fun i : Fin 2 ↦ Pi.π P ⟨i⟩)
  have eq (f : Fin 2 → (D ⟶ A)) : Pi.lift (fun i : ULift.{u} (Fin 2) ↦ f i.down) ≫ t = Pi.lift f := by
    apply Pi.hom_ext
    intro i
    simp [t, P]
  have ht := (HigherAlgebra.Operad.areHomotopic_piLift
    (B := P) (f := fun i ↦ a i.down) (g := fun i ↦ b i.down) (fun i ↦ h i.down)).comp_right t
  rw [eq, eq] at ht
  exact ht.comp_right F

private def splitIndex (a b : ℕ) :
    (Σ j : Fin 2, Fin (if j = 0 then a else b)) ≃ Fin (a + b) :=
  finSigmaFinEquiv.trans (finCongr (by simp [Fin.sum_univ_two]))

private theorem splitLaws {A : SSet.{u}} [A.Quasicategory]
    (W : ∀ n, (∏ᶜ fun _ : Fin n ↦ A) ⟶ A)
    (unit : AreHomotopic (W 1) (Pi.π _ 0))
    (blocks : ∀ {n : ℕ} (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n),
      AreHomotopic (Pi.lift (fun j ↦ Pi.lift (fun i ↦
        Pi.π (fun _ : Fin n ↦ A) (e ⟨j,i⟩)) ≫ W (m j)) ≫ W 2) (W n)) :
    AreHomotopic (W 2) (Pi.lift (fun i ↦ Pi.π (fun _ : Fin 2 ↦ A)
      (Equiv.swap 0 1 i)) ≫ W 2) ∧
    ∀ {B : SSet.{u}} (x y z : B ⟶ A),
      AreHomotopic (combine (W 2) x (combine (W 2) y z)) (combine (W 2) (combine (W 2) x y) z) := by
  have eqH {D : SSet.{u}} {f g : D ⟶ A} (h : f = g) : AreHomotopic f g := by
    subst g
    exact AreHomotopic.refl _
  have one {B : SSet.{u}} (f : Fin 1 → (B ⟶ A)) :
      AreHomotopic (Pi.lift f ≫ W 1) (f 0) := by
    have h := unit.comp_left (Pi.lift f)
    rw [Pi.lift_comp_π] at h
    exact h
  have atInputs {n : ℕ} {B : SSet.{u}} (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n)
      (f : Fin n → (B ⟶ A)) :
      AreHomotopic (Pi.lift (fun j ↦ Pi.lift (fun i ↦ f (e ⟨j,i⟩)) ≫ W (m j)) ≫ W 2)
        (Pi.lift f ≫ W n) := by
    have h := (blocks m e).comp_left (Pi.lift f)
    rw [← Category.assoc] at h
    have eq : Pi.lift f ≫ Pi.lift (fun j ↦ Pi.lift (fun i ↦
        Pi.π (fun _ : Fin n ↦ A) (e ⟨j,i⟩)) ≫ W (m j)) =
        Pi.lift (fun j ↦ Pi.lift (fun i ↦ f (e ⟨j,i⟩)) ≫ W (m j)) := by
      apply Pi.hom_ext
      intro j
      rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, ← Category.assoc]
      apply congrArg (· ≫ W (m j))
      apply Pi.hom_ext
      intro i
      rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π]
    rw [eq] at h
    exact h
  constructor
  · let e := (splitIndex 1 1).trans (Equiv.swap 0 1)
    refine (blocks _ e).symm.trans (binaryMapCongr (W 2) ?_)
    intro i
    fin_cases i
    · exact one _
    · exact one _
  intro B x y z
  let f : Fin 3 → (B ⟶ A) := ![x,y,z]
  have hL := atInputs _ (splitIndex 1 2) f
  have hR := atInputs _ (splitIndex 2 1) f
  refine AreHomotopic.trans (AreHomotopic.trans ?_ hL)
    (AreHomotopic.trans hR.symm ?_)
  · apply AreHomotopic.symm
    apply binaryMapCongr
    intro i
    fin_cases i
    · exact one _
    · apply eqH
      unfold combine
      apply congrArg (fun a : Fin 2 → (B ⟶ A) ↦ Pi.lift a ≫ W 2)
      funext k
      fin_cases k <;> rfl
  · apply binaryMapCongr
    intro i
    fin_cases i
    · apply eqH
      unfold combine
      apply congrArg (fun a : Fin 2 → (B ⟶ A) ↦ Pi.lift a ≫ W 2)
      funext k
      fin_cases k <;> rfl
    · exact one _

private theorem cofinalConeRestrict {K L C O P Q : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    (f : C ⟶ O) [InnerFibration f] (s : P ⟶ C) (t : Q ⟶ O) (m : P ⟶ Q)
    (hm : m ≫ t = s ≫ f) (a : K ⟶ L) [Mono a] (ha : IsCofinal a)
    (d : simplicialRightCone L ⟶ C) :
    let b := simplicialRightConeFunctor.map a
    let i := simplicialRightConeDiagram.app K
    let j := simplicialRightConeDiagram.app L
    trivialKanFibrations (HABook.underWithTargetComparison d (j ≫ d) j rfl f s t m hm) ↔
      trivialKanFibrations
        (HABook.underWithTargetComparison (b ≫ d) (i ≫ b ≫ d) i rfl f s t m hm) := by
  intro b i j
  have hra := (isCofinal_iff_isRightAnodyne_of_mono a).1 ha
  have hrb : IsRightAnodyne b := isRightAnodyne_simplicialJoin_map_point a
  have w : i ≫ b = a ≫ j := (simplicialRightConeDiagram.naturality a).symm
  let : Mono i := mono_simplicialJoinInl K Δ[0]
  let : Mono j := mono_simplicialJoinInl L Δ[0]
  exact (HABook.trivialKanFibrations_targets_iff m hm j d).trans
    ((HABook.restrictedComparison_iff_of_square i j a b w d f s
      (trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne a hra (j ≫ d) f)
      (trivialKanFibrations_simplicialUndercategoryRestrict b hrb d)
      (trivialKanFibrations_simplicialUndercategoryRestrict b hrb (d ≫ f))).trans
        (HABook.trivialKanFibrations_targets_iff m hm i (b ≫ d)).symm)

private theorem binaryApexReflection {C O P Q : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    (f : C ⟶ O) [InnerFibration f] (s : P ⟶ C) (t : Q ⟶ O) (m : P ⟶ Q)
    (hm : m ≫ t = s ≫ f) (K : Fin 2 → SSet.{u})
    (pbar : ∀ i, simplicialRightCone (K i) ⟶ C)
    (F : (∏ᶜ fun _ : Fin 2 ↦ C) ⟶ C) :
    let L := K 0 ⊗ simplicialRightCone (K 1)
    let a := HABook.binaryConeApexSlice K
    let d := HABook.binaryConeExtension K ≫ Limits.Pi.map pbar ≫ F
    let e := simplicialRightConeFunctor.map a ≫ d
    let i := simplicialRightConeDiagram.app (K 0)
    let j := simplicialRightConeDiagram.app L
    trivialKanFibrations (HABook.underWithTargetComparison e (i ≫ e) i rfl f s t m hm) →
      trivialKanFibrations (HABook.underWithTargetComparison d (j ≫ d) j rfl f s t m hm) := by
  intro L a d e i j h
  let : Mono a := mono_binaryConeApexSlice K
  exact (cofinalConeRestrict f s t m hm a (HABook.isCofinal_binaryConeApexSlice K) d).2 h

private theorem cofinalConeRestrictSameBase {K L C O P Q : SSet.{u}}
    [C.Quasicategory] [O.Quasicategory]
    (f : C ⟶ O) [InnerFibration f] (s : P ⟶ C) (t : Q ⟶ O) (m : P ⟶ Q)
    (hm : m ≫ t = s ≫ f) (a : K ⟶ L) [Mono a] (d : simplicialRightCone L ⟶ C) :
    let b := simplicialRightConeFunctor.map a
    let i := simplicialRightConeDiagram.app K
    let j := a ≫ simplicialRightConeDiagram.app L
    trivialKanFibrations (HABook.underWithTargetComparison d (j ≫ d) j rfl f s t m hm) ↔
      trivialKanFibrations
        (HABook.underWithTargetComparison (b ≫ d) (i ≫ b ≫ d) i rfl f s t m hm) := by
  intro b i j
  have hrb : IsRightAnodyne b := isRightAnodyne_simplicialJoin_map_point a
  have w : i ≫ b = 𝟙 K ≫ j := by
    rw [Category.id_comp]
    exact (simplicialRightConeDiagram.naturality a).symm
  let : Mono i := mono_simplicialJoinInl K Δ[0]
  let : Mono (simplicialRightConeDiagram.app L) := mono_simplicialJoinInl L Δ[0]
  let : Mono j := mono_comp _ _
  have hid := (isCofinal_iff_isRightAnodyne_of_mono (𝟙 K)).1 (isCofinal_of_isIso (𝟙 K))
  exact (HABook.trivialKanFibrations_targets_iff m hm j d).trans
    ((HABook.restrictedComparison_iff_of_square i j (𝟙 K) b w d f s
      (trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne _ hid (j ≫ d) f)
      (trivialKanFibrations_simplicialUndercategoryRestrict b hrb d)
      (trivialKanFibrations_simplicialUndercategoryRestrict b hrb (d ≫ f))).trans
        (HABook.trivialKanFibrations_targets_iff m hm i (b ≫ d)).symm)


namespace Blocks

open MonoidalClosed StrictConcatenation ConcatenationUniqueness

section

variable {D E X Y : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}} {J : Type}
  {W : E ⟶ X} {b : E ⟶ FinitePointed.nerve.{u}}
  {a : J → (E ⟶ (actSub p : SSet.{u}))} {β : J → (E ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})}

private theorem precompData (g : D ⟶ E) (h : HasProjectionData p W b a β) :
    HasProjectionData p (g ≫ W) (g ≫ b) (fun i ↦ g ≫ a i)
      (fun i ↦ (g ▷ Δ[1]) ≫ β i) := by
  refine ⟨by rw [Category.assoc, h.1], ?_, fun i ↦ ?_⟩
  · intro d
    obtain ⟨M, N, f, hM, hf, hlegs⟩ := h.2.1 (g.app _ d)
    refine ⟨M, N, f, hM, hf, fun i ↦ ?_⟩
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    exact hlegs i
  · obtain ⟨H, h₀, h₁, hp, hco⟩ := h.2.2 i
    refine ⟨(g ▷ Δ[1]) ≫ H, ?_, ?_, by rw [Category.assoc, hp], fun d ↦ ?_⟩
    · rw [← Category.assoc, ι₀_comp, Category.assoc, h₀]
    · rw [← Category.assoc, ι₁_comp, Category.assoc, h₁, Category.assoc]
    · rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
      exact hco _

private theorem concatData {n : ℕ}
    {F : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u})}
    (hF : IsConcat n p F) :
    let c := Limits.Pi.map (fun _ : Fin n ↦ (actSub p).ι ≫ p)
    HasProjectionData p (F ≫ (actSub p).ι) (c ≫ finConcatNerve n) (fun i : Fin n ↦ Pi.π _ i)
      (fun i ↦ (c ▷ Δ[1]) ≫ finProjNerve n i) := by
  intro c
  refine ⟨by rw [Category.assoc]; exact hF.1, ?_, hF.2⟩
  intro d
  let M (i : Fin n) := ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) i).app _ (c.app _ d)).obj 0
  refine ⟨finConcatObj M, M, orderedBlockProjection M, finConcatNerve_vertex _, orderedBlockDecomposition M,
    fun i ↦ ?_⟩
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
  exact finProjNerve_slice _ i

private theorem liftCoherentEndpoint {q : X ⟶ Y} (hq : categoricalFibrations q)
    (v : coherentIso.{u} _⦋0⦌) (f : D ⟶ X) (k : D ⊗ coherentIso.{u} ⟶ Y)
    (h : f ≫ q = lift (𝟙 D) (SSet.const v) ≫ k) :
    ∃ K : D ⊗ coherentIso.{u} ⟶ X, lift (𝟙 D) (SSet.const v) ≫ K = f ∧ K ≫ q = k := by
  let j : D ⟶ D ⊗ coherentIso.{u} := lift (𝟙 D) (SSet.const v)
  have hj : j ≫ fst D coherentIso.{u} = 𝟙 D := CartesianMonoidalCategory.lift_fst _ _
  let : Mono j := mono_of_mono_fac hj
  have : HasLiftingProperty j q := hq _ ⟨‹Mono j›, coherentIso.categoricalEquivalence_cylinder_endpoint D v⟩
  let sq : CommSq f j q k := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

private theorem coherentAreHomotopic [X.Quasicategory] {f g : D ⟶ X} (K : D ⊗ coherentIso.{u} ⟶ X)
    (h₀ : lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ K = f)
    (h₁ : lift (𝟙 D) (SSet.const coherentIso.x₁) ≫ K = g) : AreHomotopic f g :=
  (areHomotopic_iff_areLeftHomotopic f g).2 ⟨coherentIsoCylinder D, K, h₀, h₁⟩

end

noncomputable section

private abbrev B := FinitePointed.{u}

private def pack {D : SSet.{u}} {n : ℕ} (d : Fin n → (D ⟶ FinitePointed.nerve.{u})) :
    D ⟶ nerve (Fin n → B.{u}) where
  app m := TypeCat.ofHom fun x ↦ Functor.pi' (fun i ↦ (d i).app m x)
  naturality {m m'} g := by
    apply ConcreteCategory.hom_ext
    intro x
    change Functor.pi' (fun i ↦ (d i).app _ (D.map g x)) = _
    simp only [NatTrans.naturality_apply]
    rfl

private theorem pack_concat {D : SSet.{u}} {n : ℕ} (d : Fin n → (D ⟶ FinitePointed.nerve.{u})) :
    Pi.lift d ≫ finConcatNerve n = pack d ≫ nerveMap (finConcatFunctor n) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  change Functor.pi' (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m ((Pi.lift d).app m x)) ⋙ finConcatFunctor n =
    Functor.pi' (fun j ↦ (d j).app m x) ⋙ finConcatFunctor n
  have h (j : Fin n) : (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m ((Pi.lift d).app m x) = (d j).app m x :=
    ConcreteCategory.congr_hom (congr_app (Pi.lift_comp_π d j) m) x
  simp only [h]

private theorem pack_pi {D : SSet.{u}} {Q : Type u} [SmallCategory Q] {n : ℕ}
    (c : D ⟶ nerve Q) (d : Fin n → (Q ⥤ B.{u})) :
    pack (fun j ↦ c ≫ nerveMap (d j)) = c ≫ nerveMap (Functor.pi' d) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private abbrev coordinate {n : ℕ} (i : Fin n) : (Fin n → B.{u}) ⥤ B.{u} :=
  Pi.eval (fun _ : Fin n ↦ B.{u}) i

private def projNat {n : ℕ} (i : Fin n) : finConcatFunctor n ⟶ coordinate.{u} i where
  app M := orderedBlockProjection M i
  naturality {M N} f := by
    let C := finConcatHomotopy n i
    let s : (0 : ULift.{u} (Fin 2)) ⟶ 1 := homOfLE (by decide)
    let f₀ : ((M, 0) : (Fin n → B.{u}) × ULift.{u} (Fin 2)) ⟶ (N, 0) :=
      CategoryTheory.Prod.mkHom f (𝟙 0)
    let f₁ : ((M, 1) : (Fin n → B.{u}) × ULift.{u} (Fin 2)) ⟶ (N, 1) :=
      CategoryTheory.Prod.mkHom f (𝟙 1)
    let sM : ((M, 0) : (Fin n → B.{u}) × ULift.{u} (Fin 2)) ⟶ (M, 1) :=
      CategoryTheory.Prod.mkHom (𝟙 M) s
    let sN : ((N, 0) : (Fin n → B.{u}) × ULift.{u} (Fin 2)) ⟶ (N, 1) :=
      CategoryTheory.Prod.mkHom (𝟙 N) s
    have hu : f₀ ≫ sN = sM ≫ f₁ := by
      apply Prod.ext
      · exact (Category.comp_id f).trans (Category.id_comp f).symm
      · apply Subsingleton.elim
    have hu' := congrArg C.map hu
    rw [C.map_comp, C.map_comp] at hu'
    change finConcatMap f ≫ (orderedBlockProjection N i ≫ 𝟙 (N i)) =
      (orderedBlockProjection M i ≫ 𝟙 (M i)) ≫ f i at hu'
    change finConcatMap f ≫ orderedBlockProjection N i = orderedBlockProjection M i ≫ f i
    simpa only [Category.comp_id] using hu'

private def evalFamily {D T : SSet.{u}} {Q : Type u} [SmallCategory Q]
    (f : D ⟶ nerve Q) (t : T ⟶ nerve (Q ⥤ B.{u})) : D ⊗ T ⟶ FinitePointed.nerve.{u} :=
  (f ⊗ₘ t) ≫ nerveProdComparison Q (Q ⥤ B.{u}) ≫ nerveMap (ordinaryDiagramEvaluation Q B.{u})

set_option backward.isDefEq.respectTransparency false in
private theorem evalFamily_app {D T : SSet.{u}} {Q : Type u} [SmallCategory Q]
    (f : D ⟶ nerve Q) (t : T ⟶ nerve (Q ⥤ B.{u})) (m : SimplexCategoryᵒᵖ)
    (x : (D ⊗ T).obj m) :
    (evalFamily f t).app m x =
      ((f.app m x.1).prod' (t.app m x.2)) ⋙ ordinaryDiagramEvaluation Q B.{u} := by
  change (nerveMap (ordinaryDiagramEvaluation Q B.{u})).app m
    ((nerveProdComparison Q (Q ⥤ B.{u})).app m (f.app m x.1, t.app m x.2)) = _
  rw [nerveProdComparison_app]
  rfl

private theorem evalFamily_face {D S T : SSet.{u}} {Q : Type u} [SmallCategory Q]
    (f : D ⟶ nerve Q) (t : T ⟶ nerve (Q ⥤ B.{u})) (d : S ⟶ T) :
    (D ◁ d) ≫ evalFamily f t = evalFamily f (d ≫ t) := by
  simp only [evalFamily, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem evalFamily_nerve {D T : SSet.{u}} {Q R : Type u}
    [SmallCategory Q] [SmallCategory R] (f : D ⟶ nerve Q) (g : Q ⥤ R)
    (t : T ⟶ nerve (R ⥤ B.{u})) :
    evalFamily (f ≫ nerveMap g) t =
      evalFamily f (t ≫ nerveMap ((Functor.whiskeringLeft Q R B.{u}).obj g)) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  rw [evalFamily_app, evalFamily_app]
  rfl

private abbrev intervalDown : ULift.{u} (Fin 2) ⥤ Fin 2 :=
  (show Monotone (ULift.down : ULift.{u} (Fin 2) → Fin 2) from fun _ _ h ↦ h).functor

set_option backward.isDefEq.respectTransparency false in
private theorem projectionEvaluation (n : ℕ) (i : Fin n) :
    finConcatHomotopy.{u} n i =
      ((CategoryTheory.Prod.fst (Fin n → B.{u}) _).prod'
        (CategoryTheory.Prod.snd _ _ ⋙ intervalDown ⋙ ComposableArrows.mk₁ (projNat i))) ⋙
      ordinaryDiagramEvaluation (Fin n → B.{u}) B.{u} := by
  have h (M : (Fin n → B.{u}) × ULift.{u} (Fin 2)) :
      (finConcatHomotopy n i).obj M =
        ((ComposableArrows.mk₁ (projNat i)).obj M.2.down).obj M.1 := by
    obtain ⟨M, ⟨t⟩⟩ := M
    fin_cases t <;> rfl
  refine CategoryTheory.Functor.ext h ?_
  rintro ⟨M, ⟨a⟩⟩ ⟨N, ⟨b⟩⟩ f
  fin_cases a <;> fin_cases b
  · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change finConcatMap f.1 = finConcatMap f.1 ≫ (𝟙 ((finConcatFunctor n).obj N))
    exact (Category.comp_id _).symm
  · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change orderedBlockProjection M i ≫ f.1 i = finConcatMap f.1 ≫ orderedBlockProjection N i
    exact ((projNat i).naturality f.1).symm
  · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) f.2.down.down)
  · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change f.1 i = f.1 i ≫ (𝟙 ((coordinate i).obj N))
    exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem pack_proj {D : SSet.{u}} {n : ℕ}
    (d : Fin n → (D ⟶ FinitePointed.nerve.{u})) (i : Fin n) :
    (Pi.lift d ▷ Δ[1]) ≫ finProjNerve n i = evalFamily (pack d) (nerveEdge (projNat i)) := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  have h (j : Fin n) : (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m
      ((Pi.lift d).app m x) = (d j).app m x :=
    ConcreteCategory.congr_hom (congr_app (Pi.lift_comp_π d j) m) x
  change ((Functor.pi' (fun j ↦ (Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app m
      ((Pi.lift d).app m x))).prod' _) ⋙ finConcatHomotopy n i = _
  simp only [h]
  rw [evalFamily_app]
  let U := Functor.pi' (fun k ↦ (d k).app m x)
  let v := stdSimplex.asOrderHom t
  let V : Fin (m.unop.len + 1) ⥤ ULift.{u} (Fin 2) :=
    Monotone.functor (f := fun k ↦ ULift.up (v k)) (fun _ _ h ↦ ULift.up_le.2 (v.monotone h))
  have ht : (nerveEdge (projNat i)).app m t =
      v.monotone.functor ⋙ ComposableArrows.mk₁ (projNat i) := by
    obtain ⟨m⟩ := m
    rw [nerveEdge, SSet.yonedaEquiv_symm_app]
    rfl
  rw [ht]
  change U.prod' V ⋙ finConcatHomotopy n i =
    (U.prod' (v.monotone.functor ⋙ ComposableArrows.mk₁ (projNat i))) ⋙
      ordinaryDiagramEvaluation (Fin n → B.{u}) B.{u}
  rw [projectionEvaluation]
  rfl


set_option backward.isDefEq.respectTransparency false in
private theorem evalFamily_endpoint {D T : SSet.{u}} {Q : Type u} [SmallCategory Q]
    (f : D ⟶ nerve Q) (t : T ⟶ nerve (Q ⥤ B.{u})) (v : T _⦋0⦌) :
    lift (𝟙 D) (SSet.const v) ≫ evalFamily f t =
      f ≫ nerveMap ((t.app (op ⦋0⦌) v).obj 0) := by
  let C := nerve Q
  let e : C ⊗ nerve (Q ⥤ B.{u}) ⟶ FinitePointed.nerve.{u} :=
    nerveProdComparison Q (Q ⥤ B.{u}) ≫ nerveMap (ordinaryDiagramEvaluation Q B.{u})
  let y := t.app (op ⦋0⦌) v
  have hleft : lift (𝟙 D) (SSet.const v) ≫ (f ⊗ₘ t) =
      f ≫ lift (𝟙 C) (SSet.const y) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [C, y, SSet.comp_const]
  change lift (𝟙 D) (SSet.const v) ≫ (f ⊗ₘ t) ≫ e = _
  rw [← Category.assoc, hleft, Category.assoc]
  congr 1
  have hc {P S Y : SSet.{u}} (g : P ⊗ S ⟶ Y) (w : S _⦋0⦌) :
      (functionSpaceVertexEquiv P Y).symm ((curry g).app (op ⦋0⦌) w) =
        lift (𝟙 P) (SSet.const w) ≫ g := by
    have hw : SSet.yonedaEquiv (SSet.const w : (Δ[0] : SSet.{u}) ⟶ S) = w :=
      SSet.yonedaEquiv_const _
    apply (SSet.functionSpaceVertexEquiv P Y).injective
    rw [Equiv.apply_symm_apply, ← hw, ← SSet.yonedaEquiv_comp,
      ← MonoidalClosed.curry_natural_left, SSet.functionSpaceVertexEquiv, Equiv.trans_apply,
      Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
      MonoidalClosed.curryHomEquiv'_apply, MonoidalClosed.curry',
      ← MonoidalClosed.curry_natural_left]
    rw [hw]
    congr 2
  rw [← hc]
  have he : e = uncurry (nerveFunctorCategoryComparison Q B.{u}) :=
    (uncurry_nerveFunctorCategoryComparison Q B.{u}).symm
  rw [he, curry_uncurry]
  change (functionSpaceVertexEquiv (nerve Q) FinitePointed.nerve.{u}).symm
    ((nerveFunctorCategoryComparison Q B.{u}).app (op ⦋0⦌) y) = nerveMap (y.obj 0)
  have hy : nerveEquiv.symm (y.obj 0) = y := ComposableArrows.ext₀ rfl
  exact hy ▸ nerveFunctorCategoryComparison_vertex (y.obj 0)

set_option backward.isDefEq.respectTransparency false in
private theorem coherentOfIso {Q : Type u} [SmallCategory Q] {F G : Q} (i : F ≅ G) :
    ∃ k : coherentIso.{u} ⟶ nerve Q,
      SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ k = nerveEdge i.hom ∧
      k.app _ coherentIso.x₀ = ComposableArrows.mk₀ F ∧
      k.app _ coherentIso.x₁ = ComposableArrows.mk₀ G := by
  have hi : IsIso (SSet.HomotopyCategory.homMk (nerve.edgeMk i.hom)) :=
    (isIso_homMk_nerve_iff _).2 (by rw [nerve.homEquiv_edgeMk]; infer_instance)
  have hInv := (isIso_homMk_iff_nonempty_invStruct _).1 hi
  have hx : SSet.yonedaEquiv (nerveEdge i.hom) = (nerve.edgeMk i.hom).edge :=
    SSet.yonedaEquiv.apply_symm_apply _
  have transfer {Y : SSet.{u}} {x y : Y _⦋0⦌} (e : Edge x y)
      (h : Nonempty e.InvStruct) : Nonempty (Edge.mk' e.edge).InvStruct := by
    obtain ⟨s, hs, ht⟩ := e
    subst x
    subst y
    exact h
  have hInv' : Nonempty (Edge.mk' (SSet.yonedaEquiv (nerveEdge i.hom))).InvStruct := by
    rw [hx]
    exact transfer _ hInv
  obtain ⟨k, hk⟩ :=
    (LeanFormalizations.Quasicategories.nonempty_invStruct_iff_exists_coherentIso_extension _).1 hInv'
  refine ⟨k, hk, ?_, ?_⟩
  · have hs := congrArg (fun a ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ a)) hk
    rw [← Category.assoc, coherentIso.hom.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply] at hs
    exact hs.trans ((congrArg SSet.yonedaEquiv (NerveSimplices.edge_source i.hom)).trans (SSet.yonedaEquiv.apply_symm_apply _))
  · have ht := congrArg (fun a ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ a)) hk
    rw [← Category.assoc, coherentIso.hom.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply] at ht
    exact ht.trans ((congrArg SSet.yonedaEquiv (NerveSimplices.edge_target i.hom)).trans (SSet.yonedaEquiv.apply_symm_apply _))

-- Flatten the two levels of blocks, respecting the specified permutation.
private abbrev Inputs (n : ℕ) := Fin n → B.{u}

private abbrev entry {n : ℕ} (M : Inputs.{u} n) (s : Σ j, Fin (M j).arity) :
    Option (ULift.{u} (Fin (finConcatObj M).arity)) :=
  some ⟨finSigmaFinEquiv s⟩

private theorem projection_entry {n : ℕ} (M : Inputs.{u} n)
    (j i : Fin n) (x : Fin (M j).arity) :
    (orderedBlockProjection M i).toFun (entry M ⟨j,x⟩) =
      if h : j = i then some ⟨h ▸ x⟩ else none := by
  dsimp only [orderedBlockProjection, entry]
  rw [Equiv.symm_apply_apply]

private theorem concat_map_entry {n : ℕ} {M N : Inputs.{u} n} (f : M ⟶ N)
    (j : Fin n) (x : Fin (M j).arity) :
    (finConcatMap f).toFun (entry M ⟨j,x⟩) =
      ((f j).toFun (some ⟨x⟩)).bind (fun y ↦ entry N ⟨j,y.down⟩) := by
  dsimp only [finConcatMap, entry]
  rw [Equiv.symm_apply_apply]
  cases (f j).toFun (some ⟨x⟩) <;> rfl

private abbrev innerObjects {n : ℕ} (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n)
    (M : Inputs.{u} n) (j : Fin 2) : Inputs.{u} (m j) := fun i ↦ M (e ⟨j,i⟩)

private abbrev outerObjects {n : ℕ} (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n)
    (M : Inputs.{u} n) : Inputs.{u} 2 := fun j ↦ finConcatObj (innerObjects m e M j)

private def flattenEntries {n : ℕ} (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n)
    (M : Inputs.{u} n) :
    Fin (finConcatObj (outerObjects m e M)).arity ≃ Fin (finConcatObj M).arity :=
  finSigmaFinEquiv.symm.trans
    ((Equiv.sigmaCongrRight (fun _j ↦ finSigmaFinEquiv.symm)).trans
      ((Equiv.sigmaAssoc (fun j i ↦ Fin (M (e ⟨j,i⟩)).arity)).symm.trans
        ((Equiv.sigmaCongrLeft (β := fun k ↦ Fin (M k).arity) e).trans finSigmaFinEquiv)))

private theorem flattenEntries_apply {n : ℕ} (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n)
    (M : Inputs.{u} n) (s : Σ j, Fin (m j)) (x : Fin (M (e s)).arity) :
    flattenEntries m e M (finSigmaFinEquiv ⟨s.1, finSigmaFinEquiv ⟨s.2,x⟩⟩) =
      finSigmaFinEquiv ⟨e s,x⟩ := by
  simp only [flattenEntries, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrLeft_apply]
  cases s
  rfl

private def flattenPoint {n : ℕ} (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n)
    (M : Inputs.{u} n) : finConcatObj (outerObjects m e M) ≅ finConcatObj M where
  hom := ⟨Option.map (fun k ↦ ULift.up (flattenEntries m e M k.down)), rfl⟩
  inv := ⟨Option.map (fun k ↦ ULift.up ((flattenEntries m e M).symm k.down)), rfl⟩
  hom_inv_id := by
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some k =>
      change some (ULift.up ((flattenEntries m e M).symm (flattenEntries m e M k.down))) = some k
      rw [Equiv.symm_apply_apply]
  inv_hom_id := by
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some k =>
      change some (ULift.up (flattenEntries m e M ((flattenEntries m e M).symm k.down))) = some k
      rw [Equiv.apply_symm_apply]

private abbrev inputFunctor {n : ℕ} (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n)
    (j : Fin 2) : Inputs.{u} n ⥤ Inputs.{u} (m j) :=
  Functor.pi' (fun i ↦ coordinate (e ⟨j,i⟩))

private abbrev nestedFunctor {n : ℕ} (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n) :
    Inputs.{u} n ⥤ B.{u} :=
  Functor.pi' (fun j ↦ inputFunctor m e j ⋙ finConcatFunctor (m j)) ⋙ finConcatFunctor 2

private theorem flattenPoint_apply {n : ℕ} (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n)
    (M : Inputs.{u} n) (s : Σ j, Fin (m j)) (x : Fin (M (e s)).arity) :
    (flattenPoint m e M).hom.toFun
      (entry (outerObjects m e M) ⟨s.1, finSigmaFinEquiv ⟨s.2,x⟩⟩) =
      entry M ⟨e s,x⟩ :=
  congrArg (fun k ↦ some (ULift.up k)) (flattenEntries_apply m e M s x)

set_option backward.isDefEq.respectTransparency false in
private def flattenNatIso {n : ℕ} (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n) :
    nestedFunctor.{u} m e ≅ finConcatFunctor n :=
  NatIso.ofComponents (flattenPoint m e) (by
    intro M N f
    apply Pointed.Hom.ext
    funext v
    cases v with
    | none => rfl
    | some v =>
      rcases v with ⟨v⟩
      obtain ⟨⟨j,y⟩, rfl⟩ := finSigmaFinEquiv.surjective v
      obtain ⟨⟨i,x⟩, rfl⟩ := finSigmaFinEquiv.surjective y
      change Fin (M (e ⟨j,i⟩)).arity at x
      change (flattenPoint m e N).hom.toFun
          ((finConcatMap (fun j ↦ finConcatMap (fun i ↦ f (e ⟨j,i⟩)))).toFun
            (entry (outerObjects m e M) ⟨j,finSigmaFinEquiv ⟨i,x⟩⟩)) =
        (finConcatMap f).toFun ((flattenPoint m e M).hom.toFun
          (entry (outerObjects m e M) ⟨j,finSigmaFinEquiv ⟨i,x⟩⟩))
      rw [flattenPoint_apply m e M ⟨j,i⟩ x,
        concat_map_entry (M := outerObjects m e M) (N := outerObjects m e N), concat_map_entry]
      rw [concat_map_entry f (e ⟨j,i⟩) x]
      cases hf : (f (e ⟨j,i⟩)).toFun (some ⟨x⟩) with
      | none => rfl
      | some w =>
        change (flattenPoint m e N).hom.toFun
            (entry (outerObjects m e N) ⟨j,finSigmaFinEquiv ⟨i,w.down⟩⟩) =
          entry N ⟨e ⟨j,i⟩,w.down⟩
        exact flattenPoint_apply m e N ⟨j,i⟩ w.down)


private theorem flattenPoint_projections {n : ℕ} (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n)
    (M : Inputs.{u} n) (s : Σ j, Fin (m j)) :
    (flattenPoint m e M).hom ≫ orderedBlockProjection M (e s) =
      orderedBlockProjection (outerObjects m e M) s.1 ≫
        orderedBlockProjection (innerObjects m e M s.1) s.2 := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => rfl
  | some x =>
    rcases x with ⟨x⟩
    obtain ⟨⟨j,y⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    obtain ⟨⟨i,z⟩, rfl⟩ := finSigmaFinEquiv.surjective y
    change (orderedBlockProjection M (e s)).toFun
        ((flattenPoint m e M).hom.toFun (entry (outerObjects m e M) ⟨j,finSigmaFinEquiv ⟨i,z⟩⟩)) =
      (orderedBlockProjection (innerObjects m e M s.1) s.2).toFun
        ((orderedBlockProjection (outerObjects m e M) s.1).toFun
          (entry (outerObjects m e M) ⟨j,finSigmaFinEquiv ⟨i,z⟩⟩))
    rw [flattenPoint_apply m e M ⟨j,i⟩ z, projection_entry, projection_entry]
    obtain ⟨j',i'⟩ := s
    by_cases h : j = j'
    · subst j'
      rw [dite_eq_left rfl]
      change _ = (orderedBlockProjection (innerObjects m e M j) i').toFun
        (entry (innerObjects m e M j) ⟨i,z⟩)
      rw [projection_entry]
      by_cases hi : i = i'
      · subst i'
        rw [dite_eq_left rfl, dite_eq_left rfl]
      · have hn : e ⟨j,i⟩ ≠ e ⟨j,i'⟩ := fun he ↦ hi (Sigma.mk.inj_iff.1 (e.injective he)).2.eq
        rw [dite_eq_right hn, dite_eq_right hi]
    · have hn : e ⟨j,i⟩ ≠ e ⟨j',i'⟩ := fun he ↦ h (congrArg Sigma.fst (e.injective he))
      rw [dite_eq_right hn, dite_eq_right h, (orderedBlockProjection (innerObjects m e M j') i').map_point]

set_option backward.isDefEq.respectTransparency false in
private theorem pack_coordinate {D : SSet.{u}} {n : ℕ} (d : Fin n → (D ⟶ FinitePointed.nerve.{u}))
    (i : Fin n) : pack d ≫ nerveMap (coordinate i) = d i := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem packedProjection {D : SSet.{u}} {Q : Type u} [SmallCategory Q] {n : ℕ}
    (c : D ⟶ nerve Q) (F : Q ⥤ Inputs.{u} n)
    (d : Fin n → (D ⟶ FinitePointed.nerve.{u})) (hd : pack d = c ≫ nerveMap F)
    (i : Fin n) :
    (Pi.lift d ▷ Δ[1]) ≫ finProjNerve n i = evalFamily c
      (nerveEdge (Functor.whiskerLeft F (projNat i))) := by
  rw [pack_proj, hd, evalFamily_nerve]
  congr 1
  exact NerveSimplices.edge_map ((Functor.whiskeringLeft _ _ _).obj F) (projNat i)

private theorem reindexData {D X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
    {I J : Type} {a : J → (D ⟶ (actSub p : SSet.{u}))}
    {β : J → (D ⊗ Δ[1] ⟶ FinitePointed.nerve.{u})} {W : D ⟶ X}
    {b : D ⟶ FinitePointed.nerve.{u}} (h : HasProjectionData p W b a β) (e : I ≃ J) :
    HasProjectionData p W b (a ∘ e) (β ∘ e) := by
  refine ⟨h.1, ?_, fun i ↦ h.2.2 (e i)⟩
  intro d
  obtain ⟨M, N, f, hm, hf, hβ⟩ := h.2.1 d
  let e' : ULift.{u} I ≃ ULift.{u} J := Equiv.ulift.trans (e.trans Equiv.ulift.symm)
  obtain ⟨hi, g, hg⟩ := hf
  refine ⟨M, N ∘ e, fun i ↦ f (e i), hm,
    ⟨fun i : ULift.{u} I ↦ hi (e' i), ⟨(Equiv.sigmaCongrLeft e').trans g, ?_⟩⟩,
    fun i ↦ hβ (e i)⟩
  rintro ⟨i,y⟩
  exact hg ⟨e' i,y⟩

open NerveSimplices (triangle triangle_face01 triangle_face12 triangle_face02)

private theorem nerveMap_comp_local {I J K : Type u} [SmallCategory I] [SmallCategory J]
    [SmallCategory K] (F : I ⥤ J) (G : J ⥤ K) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) :=
  (nerveFunctor.map_comp F.toCatHom G.toCatHom).symm

-- Compose the projection cylinders, transport to the flat base, and compare
-- the two relative limits there with their actual projection data.
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem nestedComparison {X : SSet.{u}} [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u})
    (hp : IsInfinityOperad p) {n : ℕ} (m : Fin 2 → ℕ) (e : (Σ j, Fin (m j)) ≃ Fin n)
    (G : ∀ j, (∏ᶜ fun _ : Fin (m j) ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u}))
    (F : (∏ᶜ fun _ : Fin 2 ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u}))
    (T : (∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})) ⟶ (actSub p : SSet.{u}))
    (hG : ∀ j, IsConcat (m j) p (G j)) (hF : IsConcat 2 p F) (hT : IsConcat n p T) :
    AreHomotopic (Pi.lift (fun j ↦ Pi.lift (fun i ↦
      Pi.π (fun _ : Fin n ↦ (actSub p : SSet.{u})) (e ⟨j,i⟩)) ≫ G j) ≫ F ≫ (actSub p).ι)
      (T ≫ (actSub p).ι) := by
  let A := (actSub p : SSet.{u})
  let D := ∏ᶜ fun _ : Fin n ↦ A
  let d (i : Fin n) : D ⟶ FinitePointed.nerve.{u} := Pi.π _ i ≫ (actSub p).ι ≫ p
  let c := pack d
  let input (j : Fin 2) : D ⟶ ∏ᶜ fun _ : Fin (m j) ↦ A :=
    Pi.lift (fun i ↦ Pi.π (fun _ : Fin n ↦ A) (e ⟨j,i⟩))
  let u (j : Fin 2) := input j ≫ G j
  let d' (j : Fin 2) := u j ≫ (actSub p).ι ≫ p
  let W := Pi.lift u ≫ F ≫ (actSub p).ι
  let b₁ := c ≫ nerveMap (nestedFunctor m e)
  let b₀ := c ≫ nerveMap (finConcatFunctor n)
  let inner (j : Fin 2) := inputFunctor m e j ⋙ finConcatFunctor (m j)
  let group := Functor.pi' inner
  let α (j : Fin 2) := Functor.whiskerLeft group (projNat j)
  let γ (j : Fin 2) (i : Fin (m j)) := Functor.whiskerLeft (inputFunctor m e j) (projNat i)
  let q₀ (i : Fin n) := evalFamily c (nerveEdge (projNat i))
  have hInput (j : Fin 2) :
      input j ≫ Limits.Pi.map (fun _ : Fin (m j) ↦ (actSub p).ι ≫ p) =
        Pi.lift (fun i ↦ d (e ⟨j,i⟩)) := by
    apply Pi.hom_ext
    intro i
    simp only [input, d, Category.assoc, Pi.map_π, Pi.lift_comp_π_assoc, Pi.lift_comp_π]
  have hInputPack (j : Fin 2) : pack (fun i ↦ d (e ⟨j,i⟩)) =
      c ≫ nerveMap (inputFunctor m e j) := by
    have h := pack_pi c (fun i ↦ coordinate (e ⟨j,i⟩))
    simpa only [c, pack_coordinate] using h
  have hD' (j : Fin 2) : d' j = c ≫ nerveMap (inner j) := by
    change input j ≫ G j ≫ (actSub p).ι ≫ p = _
    have hg : G j ≫ (actSub p).ι ≫ p =
        Limits.Pi.map (fun _ : Fin (m j) ↦ (actSub p).ι ≫ p) ≫ finConcatNerve (m j) :=
      (hG j).1
    rw [hg, ← Category.assoc (input j), hInput, pack_concat, hInputPack, Category.assoc]
    rw [nerveMap_comp_local]
  have hGroup : pack d' = c ≫ nerveMap group := by
    have h := pack_pi c inner
    simpa only [← hD'] using h
  have hOuter : Pi.lift u ≫ Limits.Pi.map (fun _ : Fin 2 ↦ (actSub p).ι ≫ p) = Pi.lift d' := by
    apply Pi.hom_ext
    intro i
    simp only [d', Category.assoc, Pi.map_π, Pi.lift_comp_π_assoc, Pi.lift_comp_π]
  have hfData : HasProjectionData p W b₁ u (fun j ↦ evalFamily c (nerveEdge (α j))) := by
    have h := precompData (Pi.lift u) (concatData hF)
    have hb : Pi.lift d' ≫ finConcatNerve 2 = b₁ := by
      rw [pack_concat, hGroup, Category.assoc]
      rw [nerveMap_comp_local]
    have ht (j : Fin 2) : Pi.lift u ≫ Pi.π _ j = u j := Pi.lift_comp_π u j
    have hproj (j : Fin 2) : (Pi.lift u ▷ Δ[1]) ≫
        (Limits.Pi.map (fun _ : Fin 2 ↦ (actSub p).ι ≫ p) ▷ Δ[1]) ≫ finProjNerve 2 j =
        evalFamily c (nerveEdge (α j)) := by
      rw [← comp_whiskerRight_assoc, hOuter, packedProjection c group d' hGroup]
    have hbase : Pi.lift u ≫ (Limits.Pi.map (fun _ : Fin 2 ↦ (actSub p).ι ≫ p) ≫ finConcatNerve 2) = b₁ :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ finConcatNerve 2) hOuter |>.trans hb)
    rw [hbase, funext ht, funext hproj] at h
    exact h
  have hgData (j : Fin 2) : HasProjectionData p (u j ≫ (actSub p).ι) (u j ≫ (actSub p).ι ≫ p)
      (fun i ↦ Pi.π (fun _ : Fin n ↦ A) (e ⟨j,i⟩))
      (fun i ↦ evalFamily c (nerveEdge (γ j i))) := by
    have h := precompData (input j) (concatData (hG j))
    have hb : Pi.lift (fun i ↦ d (e ⟨j,i⟩)) ≫ finConcatNerve (m j) = d' j := by
      rw [pack_concat, hInputPack, Category.assoc, hD']
      rw [nerveMap_comp_local]
    have hproj (i : Fin (m j)) : (input j ▷ Δ[1]) ≫
        (Limits.Pi.map (fun _ : Fin (m j) ↦ (actSub p).ι ≫ p) ▷ Δ[1]) ≫ finProjNerve (m j) i =
        evalFamily c (nerveEdge (γ j i)) := by
      rw [← comp_whiskerRight_assoc, hInput j, packedProjection c (inputFunctor m e j) _ (hInputPack j)]
    have ht (i : Fin (m j)) : input j ≫ Pi.π _ i = Pi.π (fun _ : Fin n ↦ A) (e ⟨j,i⟩) :=
      Pi.lift_comp_π _ _
    have hbase : input j ≫ (Limits.Pi.map (fun _ : Fin (m j) ↦ (actSub p).ι ≫ p) ≫ finConcatNerve (m j)) = d' j :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ finConcatNerve (m j)) (hInput j) |>.trans hb)
    rw [hbase, funext ht, funext hproj] at h
    change HasProjectionData p ((input j ≫ G j) ≫ (actSub p).ι) (d' j) _ _
    rw [Category.assoc]
    exact h
  have htData : HasProjectionData p (T ≫ (actSub p).ι) b₀ (fun i : Fin n ↦ Pi.π _ i) q₀ := by
    have ht : Limits.Pi.map (fun _ : Fin n ↦ (actSub p).ι ≫ p) = Pi.lift d := by
      apply Pi.hom_ext
      intro i
      rw [Pi.map_π, Pi.lift_comp_π]
    simpa only [ht, pack_concat, pack_proj] using concatData hT
  let prism (s : Σ j, Fin (m j)) := evalFamily c (triangle (α s.1) (γ s.1 s.2))
  have hFace₀ (s : Σ j, Fin (m j)) : (D ◁ stdSimplex.δ (0 : Fin 3)) ≫ prism s =
      evalFamily c (nerveEdge (γ s.1 s.2)) := by dsimp only [prism]; rw [evalFamily_face, triangle_face12]; rfl
  have hFace₂ (s : Σ j, Fin (m j)) : (D ◁ stdSimplex.δ (2 : Fin 3)) ≫ prism s =
      evalFamily c (nerveEdge (α s.1)) := by dsimp only [prism]; rw [evalFamily_face, triangle_face01]; rfl
  have hFace₁ (s : Σ j, Fin (m j)) : (D ◁ stdSimplex.δ (1 : Fin 3)) ≫ prism s =
      evalFamily c (nerveEdge (α s.1 ≫ γ s.1 s.2)) := by dsimp only [prism]; rw [evalFamily_face, triangle_face02]; rfl
  have hNested := hfData.comp hp (fun j i ↦ Pi.π (fun _ : Fin n ↦ A) (e ⟨j,i⟩))
    (fun j i ↦ evalFamily c (nerveEdge (γ j i))) hgData prism
    (fun s ↦ (hFace₂ s).symm) (fun s ↦ (hFace₀ s).symm)
  have hNested' : HasProjectionData p W b₁ (fun s : Σ j, Fin (m j) ↦ Pi.π _ (e s))
      (fun s ↦ evalFamily c (nerveEdge (α s.1 ≫ γ s.1 s.2))) := by
    rw [show (fun s ↦ (D ◁ stdSimplex.δ (1 : Fin 3)) ≫ prism s) = _ from funext hFace₁] at hNested
    exact hNested
  let η := (flattenNatIso m e).symm
  obtain ⟨k, hk, hk₀, hk₁⟩ := coherentOfIso η
  let κ := evalFamily c k
  have hκ₀ : lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ κ = b₀ := by
    dsimp only [κ]
    rw [evalFamily_endpoint, hk₀]
    rfl
  have hκ₁ : lift (𝟙 D) (SSet.const coherentIso.x₁) ≫ κ = b₁ := by
    dsimp only [κ]
    rw [evalFamily_endpoint, hk₁]
    rfl
  obtain ⟨K, hK₁, hKp⟩ := liftCoherentEndpoint hp.categoricalFibrations coherentIso.x₁ W κ
    (hNested'.1.trans hκ₁.symm)
  let W' := lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ K
  have hW' : W' ≫ p = b₀ := by simpa only [W', Category.assoc, hKp] using hκ₀
  let τ (s : Σ j, Fin (m j)) := evalFamily c (triangle η.hom (α s.1 ≫ γ s.1 s.2))
  have hTrans₁ (s : Σ j, Fin (m j)) :
      (D ◁ stdSimplex.δ (1 : Fin 3)) ≫ τ s = q₀ (e s) := by
    have hη : η.hom ≫ α s.1 ≫ γ s.1 s.2 = projNat (e s) := by
      apply (cancel_epi η.inv).1
      rw [Iso.inv_hom_id_assoc]
      ext M
      exact (flattenPoint_projections m e M s).symm
    dsimp only [τ, q₀]
    rw [evalFamily_face, triangle_face02]
    change evalFamily c (nerveEdge (η.hom ≫ α s.1 ≫ γ s.1 s.2)) = _
    rw [hη]
  have hTrans := hNested'.transport hp hW' (k := K) rfl hK₁ τ
    (fun s ↦ by rw [hKp]; dsimp only [κ, τ]; rw [evalFamily_face, hk, evalFamily_face, triangle_face01]; rfl)
    (fun s ↦ by dsimp only [τ]; rw [evalFamily_face, triangle_face12]; rfl)
  have hTrans' : HasProjectionData p W' b₀ (fun s : Σ j, Fin (m j) ↦ Pi.π _ (e s)) (q₀ ∘ e) := by
    rw [show (fun s ↦ (D ◁ stdSimplex.δ (1 : Fin 3)) ≫ τ s) = q₀ ∘ e from funext hTrans₁] at hTrans
    exact hTrans
  obtain ⟨l, hl₀, hl₁, _⟩ := exists_verticalEquivalence hp hTrans' (reindexData htData e)
  exact (coherentAreHomotopic K rfl hK₁).symm.trans (coherentAreHomotopic l hl₀ hl₁)

end

end Blocks

private noncomputable def emptyTerminal (K : Fin 0 → SSet.{u}) : IsTerminal (∏ᶜ K) :=
  .ofUniqueHom (fun _ ↦ Pi.lift (fun i ↦ Fin.elim0 i))
    (fun _ _ ↦ Pi.hom_ext _ _ fun i ↦ Fin.elim0 i)

private theorem throughEmpty {C X Y Z : SSet.{u}} [C.Quasicategory] {K : Fin 0 → SSet.{u}}
    (g : Δ[1] ⟶ X) (j : X ⟶ Y) (l : Y ⟶ ∏ᶜ K) (F : (∏ᶜ K) ⟶ Z) (i : Z ⟶ C) :
    HigherToposTheory.IsEquivalenceEdge (g ≫ j ≫ (l ≫ F) ≫ i) := by
  rw [(emptyTerminal K).hom_ext l
    (SSet.const ((g ≫ j ≫ l).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))),
    SSet.const_comp, SSet.const_comp, SSet.comp_const, SSet.comp_const]
  exact HigherToposTheory.isEquivalenceEdge_const _

set_option maxHeartbeats 5000000 in
/-- Higher Algebra, Proposition 3.1.1.8. Concatenation preserves operadic colimits
for every finite family and every strict concatenation functor. -/
public theorem operadicColimitConcatenation : HASpec.operadicColimitConcatenation.{u} := by
  unfold HASpec.operadicColimitConcatenation
  intro inert active ρ isInfinityOperad inertEdge activeEdge isOperadMap isOperadFibration
    actSub fiberOne fiberOneToAct underOneAct finConcatObj finConcatMap finProj finConcatFunctor
    finConcatHomotopy mkFinArrows finConcatNerve finProjNerve IsConcat IsWeakOperadicColimit
    IsOperadicColimit O C _ _ r q hO hC hq
  let p := q ≫ r
  have base (n : ℕ) : finConcatNerve n = StrictConcatenation.finConcatNerve n ∧
      ∀ i, finProjNerve n i = StrictConcatenation.finProjNerve n i := by
    have hm {M N : Fin n → FinitePointed.{u}} (f : ∀ j, M j ⟶ N j) :
        finConcatMap f = StrictConcatenation.finConcatMap f := by
      apply Pointed.Hom.ext
      funext x
      rcases x with _ | x
      · rfl
      · let t : Σ j, Fin (M j).arity := finSigmaFinEquiv.symm x.down
        cases h : (f t.1).toFun (some ⟨t.2⟩) with
        | none => rfl
        | some z => obtain ⟨z⟩ := z; rfl
    have hc : finConcatFunctor n = StrictConcatenation.finConcatFunctor n := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
      change finConcatMap f = 𝟙 _ ≫ StrictConcatenation.finConcatMap f ≫ 𝟙 _
      simpa only [Category.id_comp, Category.comp_id] using hm f
    have hpoint (i : Fin n) (M : Fin n → FinitePointed.{u}) : finProj i M = StrictConcatenation.orderedBlockProjection M i := by
      apply Pointed.Hom.ext
      funext x
      rcases x with _ | x
      · rfl
      · let β : (Σ j : Fin n, Fin (M j).arity) ≃ Fin (∑ j, (M j).arity) := finSigmaFinEquiv
        let t := β.symm x.down
        change (if h : t.1 = i then some (ULift.up (h ▸ t.2)) else none) =
          (if h : t.1 = i then some (ULift.up (h ▸ t.2)) else none)
        rfl
    have hh (i : Fin n) : finConcatHomotopy n i = StrictConcatenation.finConcatHomotopy n i := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
      rcases x with ⟨M, ⟨j⟩⟩
      rcases y with ⟨N, ⟨k⟩⟩
      fin_cases j <;> fin_cases k
      · change finConcatMap f.1 = 𝟙 _ ≫ StrictConcatenation.finConcatMap f.1 ≫ 𝟙 _
        simpa only [Category.id_comp, Category.comp_id] using hm f.1
      · change finProj i M ≫ f.1 i = 𝟙 _ ≫ (StrictConcatenation.orderedBlockProjection M i ≫ f.1 i) ≫ 𝟙 _
        rw [hpoint, Category.id_comp, Category.comp_id]
      · exact (show False from Nat.not_succ_le_zero 0 f.2.down.down).elim
      · change f.1 i = 𝟙 _ ≫ f.1 i ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
    have hconcat : finConcatNerve n = StrictConcatenation.finConcatNerve n := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro x
      change mkFinArrows _ ⋙ finConcatFunctor n = CategoryTheory.Functor.pi' _ ⋙ StrictConcatenation.finConcatFunctor n
      rw [hc]
      rfl
    have hproj (i : Fin n) : finProjNerve n i = StrictConcatenation.finProjNerve n i := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro x
      change (mkFinArrows _).prod' _ ⋙ finConcatHomotopy n i = (CategoryTheory.Functor.pi' _).prod' _ ⋙ StrictConcatenation.finConcatHomotopy n i
      rw [hh]
      rfl
    exact ⟨hconcat, hproj⟩
  have existence : ∀ n, ∃ F, IsConcat n p F := by
    intro n
    obtain ⟨hconcat, hproj⟩ := base n
    obtain ⟨F, hF, hlegs⟩ := StrictConcatenation.exists_isConcat (show HigherAlgebra.Operad.IsInfinityOperad p from hC) n
    refine ⟨F, ?_, fun i ↦ ?_⟩
    · change F ≫ (StrictConcatenation.actSub p).ι ≫ p =
        Limits.Pi.map (fun _ : Fin n ↦ (StrictConcatenation.actSub p).ι ≫ p) ≫ finConcatNerve n
      rw [hconcat]
      exact hF
    · obtain ⟨H, h₀, h₁, hHp, hco⟩ := hlegs i
      refine ⟨H, h₀, h₁, ?_, hco⟩
      change H ≫ p =
        (Limits.Pi.map (fun _ : Fin n ↦ (StrictConcatenation.actSub p).ι ≫ p) ⊗ₘ 𝟙 _) ≫ finProjNerve n i
      rw [hproj]
      exact hHp
  let qAct : (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub r : SSet.{u}) :=
    SSet.Subcomplex.lift ((actSub (q ≫ r)).ι ≫ q) (by
      intro n s hs α
      obtain ⟨⟨t, ht⟩, rfl⟩ := hs
      obtain ⟨M, N, f, hf, hact⟩ := ht α
      refine ⟨M, N, f, ?_, hact⟩
      rw [← hf]
      apply SSet.yonedaEquiv.injective
      simp [SSet.yonedaEquiv_comp])
  let qOne : fiberOne (q ≫ r) ⟶ fiberOne r :=
    pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have hqOne : qOne ≫ fiberOneToAct r = fiberOneToAct (q ≫ r) ≫ qAct := by
    apply (cancel_mono (actSub r).ι).1
    change qOne ≫ pullback.fst r _ = pullback.fst (q ≫ r) _ ≫ q
    exact pullback.lift_fst _ _ _
  have hsub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : actSub p = HABook.activeSub p := by
    ext n x
    exact (HABook.mem_activeSub_iff p x).symm
  have hinner {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) {A : X.Subcomplex}
      (e : A = HABook.activeSub p) : InnerFibration A.ι := by
    subst A
    exact HABook.innerFibration_activeSub p
  let : InnerFibration (actSub (q ≫ r)).ι := hinner (q ≫ r) (hsub _)
  let : InnerFibration (actSub r).ι := hinner r (hsub _)
  let : ((actSub (q ≫ r) : C.Subcomplex) : SSet.{u}).Quasicategory :=
    SSet.quasicategory_of_innerFibration (actSub (q ≫ r)).ι
  let : ((actSub r : O.Subcomplex) : SSet.{u}).Quasicategory :=
    SSet.quasicategory_of_innerFibration (actSub r).ι
  have hpb {U : C.Subcomplex} {V : O.Subcomplex}
      (eU : U = HABook.activeSub (q ≫ r)) (eV : V = HABook.activeSub r)
      (v : (U : SSet.{u}) ⟶ (V : SSet.{u})) (hv : v ≫ V.ι = U.ι ≫ q) :
      IsPullback U.ι v q V.ι := by
    subst U V
    exact HABook.isPullback_activeSub r q v hv
  let : InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  let : InnerFibration qAct := (SSet.innerFibration_iff _).2
    (SSet.innerFibrations.of_isPullback
      (hpb (hsub _) (hsub _) qAct (SSet.Subcomplex.lift_ι _ _)) (SSet.mem_innerFibrations q))
  let A₀ := actSub p
  have transfer {K : SSet.{u}} {d d' : simplicialRightCone K ⟶ (A₀ : SSet.{u})}
      (h : AreHomotopic (d ≫ A₀.ι) (d' ≫ A₀.ι)) :
      IsWeakOperadicColimit r q d → IsWeakOperadicColimit r q d' := by
    obtain ⟨H, hH⟩ := OperadicComparison.activeEquivalenceCylinder p (f := d) (g := d') h
    obtain ⟨J, h₀, h₁, hJ⟩ := flipCylinder A₀ H hH
    have hw := exactWeakTransfer O C r q hO hC hq K J hJ
    change IsWeakOperadicColimit r q _ ↔ IsWeakOperadicColimit r q _ at hw
    rw [h₀, h₁] at hw
    exact hw.mp
  let A := (actSub p : SSet.{u})
  have strict {n : ℕ} (G : (∏ᶜ fun _ : Fin n ↦ A) ⟶ A) (hG : IsConcat n p G) :
      StrictConcatenation.IsConcat n p G := by
    obtain ⟨hconcat, hproj⟩ := base n
    refine ⟨?_, fun i ↦ ?_⟩
    · have hg := hG.1
      change G ≫ (actSub p).ι ≫ p = Limits.Pi.map (fun _ : Fin n ↦ (actSub p).ι ≫ p) ≫
        finConcatNerve n at hg
      rw [hconcat] at hg
      exact hg
    · obtain ⟨H, h₀, h₁, hp, hco⟩ := hG.2 i
      refine ⟨H, h₀, h₁, ?_, hco⟩
      change H ≫ p = (Limits.Pi.map (fun _ : Fin n ↦ (actSub p).ι ≫ p) ⊗ₘ 𝟙 _) ≫
        finProjNerve n i at hp
      rw [hproj] at hp
      exact hp
  suffices steps :
      (∀ (K : Fin 1 → SSet.{u})
        (pbar : ∀ i, simplicialRightCone (K i) ⟶ (actSub (q ≫ r) : SSet.{u})),
        IsOperadicColimit r q (pbar 0) → ∀ T, IsConcat 1 (q ≫ r) T →
          IsOperadicColimit r q (Pi.lift (fun i ↦ simplicialRightConeFunctor.map
            (Pi.π K i) ≫ pbar i) ≫ T)) ∧
      (∀ {n : ℕ} (K : Fin n → SSet.{u}) (m : Fin 2 → ℕ)
        (e : (Σ j, Fin (m j)) ≃ Fin n)
        (pbar : ∀ i, simplicialRightCone (K i) ⟶ (actSub (q ≫ r) : SSet.{u})),
        let A := (actSub (q ≫ r) : SSet.{u})
        let L := fun j ↦ ∏ᶜ fun i ↦ K (e ⟨j, i⟩)
        ∀ (G : ∀ j, (∏ᶜ fun _ : Fin (m j) ↦ A) ⟶ A)
          (F : (∏ᶜ fun _ : Fin 2 ↦ A) ⟶ A) (T : (∏ᶜ fun _ : Fin n ↦ A) ⟶ A),
          let d := fun j ↦ Pi.lift (fun i ↦
            simplicialRightConeFunctor.map (Pi.π (fun k ↦ K (e ⟨j, k⟩)) i) ≫ pbar (e ⟨j, i⟩)) ≫ G j
          AreHomotopic (Pi.lift (fun j ↦ Pi.lift (fun i ↦
            Pi.π (fun _ : Fin n ↦ A) (e ⟨j,i⟩)) ≫ G j) ≫ F ≫ (actSub (q ≫ r)).ι)
            (T ≫ (actSub (q ≫ r)).ι) →
          IsOperadicColimit r q (Pi.lift (fun j ↦ simplicialRightConeFunctor.map
            (Pi.π L j) ≫ d j) ≫ F) →
          IsOperadicColimit r q (Pi.lift (fun i ↦ simplicialRightConeFunctor.map
            (Pi.π K i) ≫ pbar i) ≫ T)) ∧
      ∀ (K : Fin 2 → SSet.{u})
        (pbar : ∀ i, simplicialRightCone (K i) ⟶ (actSub (q ≫ r) : SSet.{u}))
        (F : (∏ᶜ fun _ : Fin 2 ↦ (actSub (q ≫ r) : SSet.{u})) ⟶ (actSub (q ≫ r) : SSet.{u})),
        IsConcat 2 (q ≫ r) F → IsOperadicColimit r q (pbar 0) →
        let result := Pi.lift (fun i : Fin 2 ↦
          simplicialRightConeFunctor.map (Pi.π K i) ≫ pbar i) ≫ F
        IsOperadicColimit r q (pbar 1) →
        AreHomotopic (F ≫ (actSub (q ≫ r)).ι)
          (Pi.lift (fun i ↦ Pi.π (fun _ : Fin 2 ↦ (actSub (q ≫ r) : SSet.{u}))
            (Equiv.swap 0 1 i)) ≫ F ≫ (actSub (q ≫ r)).ι) →
        IsWeakOperadicColimit r q result ∧
        ((∀ {B : SSet.{u}} (x y z : B ⟶ (actSub (q ≫ r) : SSet.{u})),
          AreHomotopic (combine F x (combine F y z)) (combine F (combine F x y) z)) →
          IsOperadicColimit r q result) by
    obtain ⟨single, regroup, binary⟩ := steps
    intro k
    cases k with
    | zero =>
      intro K pbar _
      refine ⟨existence 0, fun F _ ↦ ?_⟩
      exact operadicColimitPointCone O C r q hO hC hq (∏ᶜ K)
        ((emptyTerminal K).uniqueUpToIso stdSimplex.isTerminalObj₀)
        (Pi.lift (fun i : Fin 0 ↦ simplicialRightConeFunctor.map (Pi.π K i) ≫ pbar i) ≫ F)
        (throughEmpty _ _ (Pi.lift (fun i : Fin 0 ↦
          simplicialRightConeFunctor.map (Pi.π K i) ≫ pbar i)) F _)
    | succ n =>
      suffices positive : ∀ (K : Fin (n + 1) → SSet.{u})
          (pbar : ∀ i, simplicialRightCone (K i) ⟶ A),
          (∀ i, IsOperadicColimit r q (pbar i)) → ∀ T, IsConcat (n + 1) p T →
            IsOperadicColimit r q
              (Pi.lift (fun i ↦ simplicialRightConeFunctor.map (Pi.π K i) ≫ pbar i) ≫ T) from
        fun K pbar hd ↦ ⟨existence _, positive K pbar hd⟩
      choose W hW using existence
      have hunit := OperadicComparison.activeAreHomotopic p (f := W 1) (g := Pi.π _ 0)
        (singleComparison p (strict _ (hW 1)))
      obtain ⟨symm, assoc⟩ := splitLaws W hunit (fun {k} m e ↦
        OperadicComparison.activeAreHomotopic p
          (f := Pi.lift (fun j ↦ Pi.lift (fun i ↦
            Pi.π (fun _ : Fin k ↦ A) (e ⟨j,i⟩)) ≫ W (m j)) ≫ W 2)
          (g := W k) (Blocks.nestedComparison p hC m e (fun j ↦ W (m j)) (W 2) (W k)
            (fun j ↦ strict _ (hW (m j))) (strict _ (hW 2)) (strict _ (hW k))))
      induction n with
      | zero =>
        intro K pbar hd
        exact single K pbar (hd 0)
      | succ n ih =>
        intro K pbar hd T hT
        let m : Fin 2 → ℕ := fun j ↦ if j = 0 then n + 1 else 1
        have size : ∑ j, m j = n + 1 + 1 := by simp [Fin.sum_univ_two, m]
        let e : (Σ j, Fin (m j)) ≃ Fin (n + 1 + 1) :=
          finSigmaFinEquiv.trans (finCongr size)
        let G := fun j ↦ W (m j)
        have hG := fun j ↦ hW (m j)
        let F := W 2
        have hF := hW 2
        have h := Blocks.nestedComparison p hC m e G F T (fun j ↦ strict _ (hG j)) (strict _ hF) (strict _ hT)
        apply regroup K m e pbar G F T h
        have hs := symm.comp_right A₀.ι
        let L := fun j ↦ ∏ᶜ fun i ↦ K (e ⟨j, i⟩)
        let d := fun j ↦ Pi.lift (fun i ↦
          simplicialRightConeFunctor.map (Pi.π (fun k ↦ K (e ⟨j, k⟩)) i) ≫ pbar (e ⟨j, i⟩)) ≫ G j
        have left : IsOperadicColimit r q (d 0) :=
          ih (fun i ↦ K (e ⟨0, i⟩)) (fun i ↦ pbar (e ⟨0, i⟩))
            (fun i ↦ hd (e ⟨0, i⟩)) (G 0) (hG 0)
        have right : IsOperadicColimit r q (d 1) :=
          single (fun i ↦ K (e ⟨1, i⟩)) (fun i ↦ pbar (e ⟨1, i⟩))
            (hd (e ⟨1, 0⟩)) (G 1) (hG 1)
        exact (binary L d F hF left right hs).2 assoc
  constructor
  · intro K pbar hd T hT
    obtain ⟨U, hU, hw⟩ := hd
    refine ⟨U, hU, fun c ↦ ?_⟩
    let V := combine U (𝟙 A) (SSet.const c)
    let P := Pi.lift (fun i ↦ simplicialRightConeFunctor.map (Pi.π K i) ≫ pbar i)
    have hπ : IsIso (Pi.π K 0) := (productUniqueIso K).isIso_hom
    have hres : IsWeakOperadicColimit r q
        (simplicialRightConeFunctor.map (Pi.π K 0) ≫ pbar 0 ≫ V) :=
      (cofinalConeRestrict qAct (fiberOneToAct p) (fiberOneToAct r) qOne hqOne
        (Pi.π K 0) (isCofinal_of_isIso _) (pbar 0 ≫ V)).mp (hw c)
    have ht := OperadicComparison.activeAreHomotopic p (f := T) (g := Pi.π _ 0)
      (singleComparison p (strict T hT))
    have h : AreHomotopic (simplicialRightConeFunctor.map (Pi.π K 0) ≫ pbar 0) (P ≫ T) :=
      (congrArg (fun f ↦ AreHomotopic f (P ≫ T))
        (Pi.lift_comp_π (fun i ↦ simplicialRightConeFunctor.map (Pi.π K i) ≫ pbar i) 0)).mp
          (ht.symm.comp_left P)
    exact transfer ((h.comp_right V).comp_right A₀.ι) hres
  constructor
  · intro n K m e pbar A L G F T d h
    rintro ⟨U, hU, hw⟩
    refine ⟨U, hU, fun c ↦ ?_⟩
    let V := Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 A else SSet.const c) ≫ U
    let B := Pi.lift (fun i ↦ simplicialRightConeFunctor.map (Pi.π L i) ≫ d i) ≫ F
    have hres : IsWeakOperadicColimit r q
        (simplicialRightConeFunctor.map (regroupProduct K m e).hom ≫ B ≫ V) :=
      (cofinalConeRestrict qAct (fiberOneToAct p) (fiberOneToAct r) qOne hqOne
        (regroupProduct K m e).hom (isCofinal_of_isIso _) (B ≫ V)).mp (hw c)
    rw [← Category.assoc, show simplicialRightConeFunctor.map (regroupProduct K m e).hom ≫ B = _
      from regroupCone K m e pbar G F] at hres
    apply transfer _ hres
    have ha := OperadicComparison.activeAreHomotopic p
      (f := Pi.lift (fun j ↦ Pi.lift (fun i ↦ Pi.π (fun _ : Fin n ↦ A) (e ⟨j,i⟩)) ≫ G j) ≫ F)
      (g := T) h
    have hh := (ha.comp_left (Pi.lift (fun i ↦
      simplicialRightConeFunctor.map (Pi.π K i) ≫ pbar i))).comp_right V
    exact hh.comp_right A₀.ι
  intro K pbar F hF hd result hd₁ hSwap
  have hFixedSecond (c : (actSub p : SSet.{u}) _⦋0⦌) :
      IsWeakOperadicColimit r q (pbar 0 ≫ Pi.lift (fun i : Fin 2 ↦
        if i = 0 then 𝟙 _ else SSet.const c) ≫ F) := by
    let d := pbar 0
    have test (G : (∏ᶜ fun _ : Fin 2 ↦ A) ⟶ A) (x : A _⦋0⦌) :
        d ≫ lift (𝟙 _) (SSet.const x) ≫ (pairToFinTwo A ≫ G) =
          d ≫ Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const x) ≫ G := by
      rw [← Category.assoc (lift (𝟙 _) _), lift_const_pairToFinTwo]
    have ordered := (HABook.operadicColimitDiagram.2 O C r q hO hC hq (K 0) d).1
    have hChoiceLeft := ordered.mp (by
      obtain ⟨G, hG, hw⟩ := hd
      obtain ⟨hb, hlegs⟩ := strictlyOrdered p G (strict G hG)
      refine ⟨pairToFinTwo A ≫ G, ⟨?_, ?_, ?_⟩, ?_⟩
      · exact hb.trans (congrArg (_ ≫ ·) orderedBaseLiteral.1.symm)
      · obtain ⟨H, h₀, h₁, hp, hco⟩ := hlegs 0
        exact ⟨H, h₀, h₁, hp.trans (congrArg (_ ≫ ·) (orderedBaseLiteral.2 0).symm), hco⟩
      · obtain ⟨H, h₀, h₁, hp, hco⟩ := hlegs 1
        exact ⟨H, h₀, h₁, hp.trans (congrArg (_ ≫ ·) (orderedBaseLiteral.2 1).symm), hco⟩
      · intro x
        change IsWeakOperadicColimit r q (d ≫ lift (𝟙 _) (SSet.const x) ≫ (pairToFinTwo A ≫ G))
        rw [test]
        exact hw x)
    obtain ⟨hb, hlegs⟩ := strictlyOrdered p F (strict F hF)
    rw [← test F c]
    apply hChoiceLeft (pairToFinTwo A ≫ F) _ c
    refine ⟨?_, ?_, ?_⟩
    · exact hb.trans (congrArg (_ ≫ ·) orderedBaseLiteral.1.symm)
    · obtain ⟨H, h₀, h₁, hp, hco⟩ := hlegs 0
      exact ⟨H, h₀, h₁, hp.trans (congrArg (_ ≫ ·) (orderedBaseLiteral.2 0).symm), hco⟩
    · obtain ⟨H, h₀, h₁, hp, hco⟩ := hlegs 1
      exact ⟨H, h₀, h₁, hp.trans (congrArg (_ ≫ ·) (orderedBaseLiteral.2 1).symm), hco⟩
  -- Apply the same enlarged-diagram argument after adjoining the outer test object.
  have weak (dFamily : ∀ i, simplicialRightCone (K i) ⟶ A)
      (fixed : ∀ c : A _⦋0⦌, IsWeakOperadicColimit r q
        (dFamily 0 ≫ combine F (𝟙 A) (SSet.const c))) (second : IsOperadicColimit r q (dFamily 1)) :
      IsWeakOperadicColimit r q (Pi.lift (fun i ↦
        simplicialRightConeFunctor.map (Pi.π K i) ≫ dFamily i) ≫ F) := by
    have hFixedFirst (v : (Δ[0] : SSet.{u}) ⟶ K 0) :
        IsWeakOperadicColimit r q (dFamily 1 ≫ Pi.lift (fun i : Fin 2 ↦ if i = 0 then
          SSet.const (SSet.yonedaEquiv (v ≫ simplicialRightConeDiagram.app (K 0) ≫ dFamily 0))
          else 𝟙 _) ≫ F) := by
      obtain ⟨G, hG, hw⟩ := second
      let c := SSet.yonedaEquiv (v ≫ simplicialRightConeDiagram.app (K 0) ≫ dFamily 0)
      have hGF := OperadicComparison.strictAmbientUnique
        (show HigherAlgebra.Operad.IsInfinityOperad p from hC) (strict G hG) (strict F hF)
      rw [← transposeSlice (dFamily 1) c F]
      apply transfer _ (hw c)
      simp only [Category.assoc]
      exact ((hGF.trans hSwap).comp_left
        (Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 A else SSet.const c))).comp_left (dFamily 1)
    let L := K 0 ⊗ simplicialRightCone (K 1)
    let d := HABook.binaryConeExtension K ≫ Limits.Pi.map dFamily ≫ F
    let i := simplicialRightConeDiagram.app L
    let e := i ≫ d
    let j := HABook.binaryConeBaseInclusion K
    let k := j ≫ e
    let θ := HABook.underWithTargetComparison e k j rfl qAct (fiberOneToAct (q ≫ r))
      (fiberOneToAct r) qOne hqOne
    have hθ : trivialKanFibrations θ := weakOperadicColimitRelativeComparison O C r q hO hC hq K e fun v ↦ by
      change IsWeakOperadicColimit r q
        (lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫
          simplicialRightConeDiagram.app L ≫ HABook.binaryConeExtension K ≫ Limits.Pi.map dFamily ≫ F)
      rw [HABook.binaryConcatenation_restrict_vertex]
      exact hFixedFirst v
    have hd : IsWeakOperadicColimit r q d := binaryApexReflection qAct (fiberOneToAct (q ≫ r))
        (fiberOneToAct r) qOne hqOne K dFamily F (by
      change IsWeakOperadicColimit r q (simplicialRightConeFunctor.map (HABook.binaryConeApexSlice K) ≫
        (HABook.binaryConeExtension K ≫ Limits.Pi.map dFamily ≫ F))
      rw [HABook.binaryConcatenation_restrict_apex]
      exact fixed _)
    have hcomp := (HABook.trivialKanFibrations_underWithTargetComparison_comp
      d e k i j rfl rfl qAct (fiberOneToAct (q ≫ r)) (fiberOneToAct r) qOne
      hqOne hd hθ)
    let : Mono (simplicialRightConeDiagram.app (K 1)) := mono_simplicialJoinInl (K 1) Δ[0]
    let : Mono (HABook.binaryConeBaseInclusion K) := HABook.mono_binaryConeBaseInclusion K
    have h' := (cofinalConeRestrictSameBase qAct (fiberOneToAct (q ≫ r)) (fiberOneToAct r)
        qOne hqOne (HABook.binaryConeBaseInclusion K) d).1 hcomp
    rw [← HABook.binaryConcatenation_restrict K dFamily F]
    exact h'
  refine ⟨weak pbar hFixedSecond hd₁, fun assoc ↦ ⟨F, hF, fun x ↦ ?_⟩⟩
  let R := combine F (𝟙 A) (SSet.const x)
  let d : ∀ i, simplicialRightCone (K i) ⟶ A :=
    fun i ↦ pbar i ≫ (if i = 0 then R else 𝟙 A)
  have d₀ : d 0 = pbar 0 ≫ R := by simp [d]
  have d₁ : d 1 = pbar 1 := by
    simp [d]
    exact Category.comp_id (pbar 1)
  have fixed (y : A _⦋0⦌) :
      IsWeakOperadicColimit r q (d 0 ≫ combine F (𝟙 A) (SSet.const y)) := by
    rw [d₀]
    have h := assoc (pbar 0) (SSet.const x) (SSet.const y)
    rw [combine_constant_pair, ← combine_const F (pbar 0) x, ← combine_const F (pbar 0),
      ← combine_const F (pbar 0 ≫ _)] at h
    exact transfer (h.comp_right A₀.ι) (hFixedSecond _)
  have hw := weak d fixed (by rw [d₁]; exact hd₁)
  apply transfer _ hw
  have hs := OperadicComparison.activeAreHomotopic p (f := F)
    (g := Pi.lift (fun i ↦ Pi.π (fun _ : Fin 2 ↦ A) (Equiv.swap 0 1 i)) ≫ F) hSwap
  dsimp only [result]
  rw [combine_join F K d, combine_join F K pbar, d₀, d₁, ← Category.assoc _ (pbar 0) R]
  unfold R
  rw [combine_const]
  exact (combine_absorb F hs assoc _ _ x).comp_right A₀.ι


end HABook
