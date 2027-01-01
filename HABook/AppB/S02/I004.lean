module

public import HASpec.AppB.S02.I004
import HABook.AppB.S01.I014
import HABook.AppB.S02.I002
import HigherAlgebra.Fibrations.LocallyCocartesianEdges
import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern
import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
import HigherAlgebra.MarkedSimplicialSet.FlatObject
import HigherAlgebra.MarkedSimplicialSet.PatternAnodyne
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.FiberwiseEquivalence
import HigherAlgebra.Quasicategory.OvercategoryBaseChange
import HigherToposTheory.Chapter2.SimplicialBaseChangeComposition
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.InnerAnodyneSaturation
import HigherToposTheory.Chapter2.JoyalNotRightProper
import all HigherToposTheory.Chapter2.UndercategoryFiberLimitHomotopy
import HigherToposTheory.Chapter3.MarkedMappingPushouts
import HigherToposTheory.Chapter3.MarkedPullbackColimits
import HigherToposTheory.Chapter3.MarkedSliceAdjunctions
import all HigherToposTheory.Chapter3.SharpMappingColimitComparison
import HigherToposTheory.Chapter3.SharpSliceEnrichment
import HigherToposTheory.Chapter4.Necklaces
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter5.CompactDiagramUndercategories
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace
import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
-- These identities compute restriction of a sharp family in its parameter and its source.
import all HigherToposTheory.Chapter3.CartesianEquivalenceSaturation

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open HigherToposTheory (MarkedSSet MarkedSSetOver simplicialLeftCone)
open HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v v' w

namespace HABook
open HASpec.PatternFibrations

private noncomputable def sharpVertex {S : SSet.{u}} {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    (Δ[0] : SSet.{u}) ⟶ (sharpMapOver X Y : SSet.{u}) :=
  (sharpMapOverEquiv Δ[0] X Y).symm
    ⟨snd _ _ ≫ f.left, by rw [Category.assoc, Over.w f]⟩

private theorem sharpVertex_family {S : SSet.{u}} {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    (sharpMapOverEquiv Δ[0] X Y (sharpVertex f)).1 = snd _ _ ≫ f.left := by
  simp [sharpVertex]

private theorem sharpVertex_surjective {S : SSet.{u}} (X Y : MarkedSSetOver S) :
    Function.Surjective (sharpVertex (X := X) (Y := Y)) := by
  intro v
  let h := sharpMapOverEquiv Δ[0] X Y v
  let t := lift (isTerminalSharpPoint.from X.left) (𝟙 X.left)
  let f : X ⟶ Y := Over.homMk (t ≫ h.1) (by rw [Category.assoc, h.2, lift_snd_assoc, Category.id_comp])
  refine ⟨f, (sharpMapOverEquiv Δ[0] X Y).injective (Subtype.ext ?_)⟩
  rw [sharpVertex_family]
  change snd _ _ ≫ (t ≫ h.1) = h.1
  have ht : snd _ _ ≫ t = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact isTerminalSharpPoint.hom_ext _ _
    · simp [t]
  rw [← Category.assoc, ht, Category.id_comp]

private theorem sharpFamily_parameter {S : SSet.{u}} (X Y : MarkedSSetOver S) {K L : SSet.{u}}
    (j : K ⟶ L) (a : L ⟶ (sharpMapOver X Y : SSet.{u})) :
    (sharpMapOverEquiv K X Y (j ≫ a)).1 =
      sharp.map j ▷ X.left ≫ (sharpMapOverEquiv L X Y a).1 :=
  sharpFamilyEquiv_parameter j X Y a

private theorem sharpFamily_precomp {S : SSet.{u}} {X Y Z : MarkedSSetOver S} {K : SSet.{u}}
    (f : X ⟶ Y) (a : K ⟶ (sharpMapOver Y Z : SSet.{u})) :
    (sharpMapOverEquiv K X Z (a ≫ sharpMapOverPrecomp f Z)).1 =
      sharp.obj K ◁ f.left ≫ (sharpMapOverEquiv K Y Z a).1 :=
  sharpFamilyEquiv_precomp K f Z a

private theorem sharpVertex_precomp {S : SSet.{u}} {X Y Z : MarkedSSetOver S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    sharpVertex g ≫ sharpMapOverPrecomp f Z = sharpVertex (f ≫ g) := by
  apply (sharpMapOverEquiv Δ[0] X Z).injective
  apply Subtype.ext
  rw [sharpFamily_precomp, sharpVertex_family, sharpVertex_family, whiskerLeft_snd_assoc, Over.comp_left]

private theorem sharpVertex_postcomp {S : SSet.{u}} {X Y Z : MarkedSSetOver S}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    sharpVertex f ≫ sharpMapOverPostcomp X g = sharpVertex (f ≫ g) := by
  apply (sharpMapOverEquiv Δ[0] X Z).injective
  apply Subtype.ext
  rw [sharpMapOverEquiv_comp_postcomp, sharpVertex_family, sharpVertex_family, Over.comp_left,
    Category.assoc]

private def markedHomotopic {S : SSet.{u}} {X Y : MarkedSSetOver S} (f g : X ⟶ Y) : Prop :=
  ∃ h : sharp.obj (Δ[1] : SSet.{u}) ⊗ X.left ⟶ Y.left,
    h ≫ Y.hom = snd _ _ ≫ X.hom ∧
    sharp.map (stdSimplex.δ (1 : Fin 2)) ▷ X.left ≫ h = snd _ _ ≫ f.left ∧
    sharp.map (stdSimplex.δ (0 : Fin 2)) ▷ X.left ≫ h = snd _ _ ≫ g.left

private def simplicialHomotopy {A B : SSet.{u}} {f g : A ⟶ B}
    (H : A ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) : SSet.Homotopy f g where
  h := H
  h₀ := h₀
  h₁ := h₁
  rel := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim

private theorem endpoint_eq_const (i : Fin 2) :
    stdSimplex.δ i = (SSet.const (stdSimplex.obj₀Equiv.{u}.symm (if i = 1 then 0 else 1)) :
      Δ[0] ⟶ Δ[1]) := by
  fin_cases i
  · exact stdSimplex.δ_zero_eq_const
  · exact stdSimplex.δ_one_eq_const

private theorem endpoint_snd (A : SSet.{u}) (i : Fin 2) :
    (if i = 1 then ι₀ else ι₁) ≫ snd A (Δ[1] : SSet.{u}) =
      stdSimplex.isTerminalObj₀.from A ≫ stdSimplex.δ i := by
  rw [endpoint_eq_const, SSet.comp_const]
  fin_cases i <;> rfl

private theorem markedHomotopic_iff {S : SSet.{u}} {X Y : MarkedSSetOver S} {f g : X ⟶ Y} :
    markedHomotopic f g ↔ Nonempty (SSet.Homotopy (sharpVertex f) (sharpVertex g)) := by
  let E := sharpMapOverEquiv (Δ[1] : SSet.{u}) X Y
  have compare (i : Fin 2) (a : (Δ[1] : SSet.{u}) ⟶ (sharpMapOver X Y : SSet.{u}))
      (b : X ⟶ Y) :
      stdSimplex.δ i ≫ a = sharpVertex b ↔
        sharp.map (stdSimplex.δ i) ▷ X.left ≫ (E a).1 = snd _ _ ≫ b.left := by
    rw [← sharpFamily_parameter, ← sharpVertex_family b]
    exact ⟨congrArg (fun v ↦ (sharpMapOverEquiv Δ[0] X Y v).1),
      fun h ↦ (sharpMapOverEquiv Δ[0] X Y).injective (Subtype.ext h)⟩
  constructor
  · rintro ⟨h, hb, h₀, h₁⟩
    let a := E.symm ⟨h, hb⟩
    have ha : (E a).1 = h := congrArg Subtype.val (E.apply_symm_apply _)
    have e₀ := (compare 1 a f).2 (ha ▸ h₀)
    have e₁ := (compare 0 a g).2 (ha ▸ h₁)
    refine ⟨simplicialHomotopy (snd _ _ ≫ a) ?_ ?_⟩
    · rw [← Category.assoc, show ι₀ ≫ snd (Δ[0] : SSet.{u}) _ = _ from endpoint_snd Δ[0] 1,
        Category.assoc, e₀, show stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ from
          stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
    · rw [← Category.assoc, show ι₁ ≫ snd (Δ[0] : SSet.{u}) _ = _ from endpoint_snd Δ[0] 0,
        Category.assoc, e₁, show stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ from
          stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  · rintro ⟨H⟩
    -- The point parameter has a unique first coordinate.
    have he (i : Fin 2) : stdSimplex.δ i ≫
        lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) =
        (if i = 1 then ι₀ else ι₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, lift_snd, Category.comp_id, endpoint_snd,
          show stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ from
            stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
    let a := lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h
    refine ⟨(E a).1, (E a).2, (compare 1 a f).1 ?_, (compare 0 a g).1 ?_⟩
    · change stdSimplex.δ (1 : Fin 2) ≫ _ ≫ H.h = _
      rw [← Category.assoc, he]
      exact H.h₀
    · change stdSimplex.δ (0 : Fin 2) ≫ _ ≫ H.h = _
      rw [← Category.assoc, he]
      exact H.h₁

private def whiskerHomotopy {A B C D : SSet.{u}} {f g : B ⟶ C}
    (a : A ⟶ B) (b : C ⟶ D) (H : SSet.Homotopy f g) :
    SSet.Homotopy (a ≫ f ≫ b) (a ≫ g ≫ b) :=
  simplicialHomotopy (a ▷ Δ[1] ≫ H.h ≫ b)
    (by rw [ι₀_comp_assoc, H.h₀_assoc])
    (by rw [ι₁_comp_assoc, H.h₁_assoc])

private theorem homotopic_of_postcomp_homotopyEquivalence {Q M N : SSet.{u}} [M.KanComplex]
    (F : M ⟶ N) (hF : HasSimplicialHomotopyInverse F) {a b : Q ⟶ M}
    (h : Nonempty (SSet.Homotopy (a ≫ F) (b ≫ F))) :
    Nonempty (SSet.Homotopy a b) := by
  obtain ⟨g, ⟨K⟩, _⟩ := hF
  obtain ⟨L⟩ := h
  let law := equivalence_simplicialHomotopy Q M
  have atStart : Nonempty (SSet.Homotopy (a ≫ F ≫ g) a) := by
    have hh := whiskerHomotopy a (𝟙 _) K
    exact ⟨by simpa only [Category.comp_id] using hh⟩
  have atEnd : Nonempty (SSet.Homotopy (b ≫ F ≫ g) b) := by
    have hh := whiskerHomotopy b (𝟙 _) K
    exact ⟨by simpa only [Category.comp_id] using hh⟩
  have across : Nonempty (SSet.Homotopy (a ≫ F ≫ g) (b ≫ F ≫ g)) := by
    have hh := whiskerHomotopy (𝟙 _) g L
    exact ⟨by simpa only [Category.id_comp, Category.assoc] using hh⟩
  exact law.trans (law.symm atStart) (law.trans across atEnd)

/-- Evaluating an inverse to precomposition on the identity supplies the first marked homotopy.
The same test at the other target reflects the second homotopy. -/
private theorem markedInverse_of_precomp {S : SSet.{u}} {X Y : MarkedSSetOver S}
    (f : X ⟶ Y) [(sharpMapOver Y Y : SSet.{u}).KanComplex]
    (hX : HasSimplicialHomotopyInverse (sharpMapOverPrecomp f X))
    (hY : HasSimplicialHomotopyInverse (sharpMapOverPrecomp f Y)) :
    ∃ g : Y ⟶ X, markedHomotopic (f ≫ g) (𝟙 X) ∧ markedHomotopic (g ≫ f) (𝟙 Y) := by
  obtain ⟨a, _, ⟨H⟩⟩ := hX
  obtain ⟨g, hg⟩ := sharpVertex_surjective Y X (sharpVertex (𝟙 X) ≫ a)
  have hLeft : Nonempty (SSet.Homotopy (sharpVertex (f ≫ g)) (sharpVertex (𝟙 X))) := by
    have hh := whiskerHomotopy (sharpVertex (𝟙 X)) (𝟙 _) H
    exact ⟨by
      simpa only [Category.comp_id, ← Category.assoc, ← hg, sharpVertex_precomp] using hh⟩
  refine ⟨g, markedHomotopic_iff.2 hLeft, markedHomotopic_iff.2 ?_⟩
  let F := sharpMapOverPrecomp f Y
  have reflected : Nonempty (SSet.Homotopy (sharpVertex (g ≫ f) ≫ F)
      (sharpVertex (𝟙 Y) ≫ F)) := by
    obtain ⟨h⟩ := hLeft
    have hh := whiskerHomotopy (𝟙 _) (sharpMapOverPostcomp X f) h
    simpa only [F, Category.id_comp, sharpVertex_precomp, sharpVertex_postcomp,
      Category.assoc, Category.comp_id] using (show Nonempty _ from ⟨hh⟩)
  exact homotopic_of_postcomp_homotopyEquivalence F hY reflected

private theorem precomp_homotopy {S : SSet.{u}} {X Y : MarkedSSetOver S}
    {f g : X ⟶ Y} (h : markedHomotopic f g) (Z : MarkedSSetOver S) :
    Nonempty (SSet.Homotopy (sharpMapOverPrecomp f Z) (sharpMapOverPrecomp g Z)) := by
  obtain ⟨H, hbase, h₀, h₁⟩ := h
  let E := sharpMapOverEquiv (Δ[1] : SSet.{u}) X Y
  let a := E.symm ⟨H, hbase⟩
  let M : SSet.{u} := sharpMapOver Y Z
  let c := lift (snd M (Δ[1] : SSet.{u}) ≫ a) (fst M (Δ[1] : SSet.{u})) ≫ sharpMapOverComp X Y Z
  have ha : (E a).1 = H := congrArg Subtype.val (E.apply_symm_apply _)
  have endpoint (i : Fin 2) (b : X ⟶ Y)
      (hb : sharp.map (stdSimplex.δ i) ▷ X.left ≫ H = snd _ _ ≫ b.left) :
      (if i = 1 then ι₀ else ι₁) ≫ c = sharpMapOverPrecomp b Z := by
    have hpoint : stdSimplex.δ i ≫ a = sharpVertex b := by
      apply (sharpMapOverEquiv (Δ[0] : SSet.{u}) X Y).injective
      apply Subtype.ext
      rw [sharpFamily_parameter, show (sharpMapOverEquiv Δ[1] X Y a).1 = H from ha,
        hb, sharpVertex_family]
    change (if i = 1 then ι₀ else ι₁) ≫
      (lift (snd M (Δ[1] : SSet.{u}) ≫ a) (fst M (Δ[1] : SSet.{u})) ≫ sharpMapOverComp X Y Z) = _
    have hfst : (if i = 1 then ι₀ else ι₁) ≫ fst M (Δ[1] : SSet.{u}) = 𝟙 M := by
      fin_cases i <;> simp
    rw [comp_lift_assoc, ← Category.assoc (if i = 1 then ι₀ else ι₁), endpoint_snd,
      Category.assoc, hpoint, hfst]
    apply (sharpMapOverEquiv M X Z).injective
    apply Subtype.ext
    rw [sharpMapOverEquiv_comp_families, sharpFamily_parameter, sharpVertex_family,
      whiskerRight_snd_assoc, ← Category.id_comp (sharpMapOverPrecomp b Z), sharpFamily_precomp]
    have pair : lift (fst (sharp.obj M) X.left) (snd (sharp.obj M) X.left ≫ b.left) =
        sharp.obj M ◁ b.left := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [pair]
  exact ⟨simplicialHomotopy c (endpoint 1 f h₀) (endpoint 0 g h₁)⟩

private theorem precomp_id {S : SSet.{u}} (X Z : MarkedSSetOver S) :
    sharpMapOverPrecomp (𝟙 X) Z = 𝟙 _ := by
  apply (sharpMapOverEquiv _ X Z).injective
  apply Subtype.ext
  rw [← Category.id_comp (sharpMapOverPrecomp (𝟙 X) Z), sharpFamily_precomp, Over.id_left,
    whiskerLeft_id, Category.id_comp]

private theorem precomp_comp {S : SSet.{u}} {X Y Z : MarkedSSetOver S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (T : MarkedSSetOver S) :
    sharpMapOverPrecomp (f ≫ g) T = sharpMapOverPrecomp g T ≫ sharpMapOverPrecomp f T := by
  apply (sharpMapOverEquiv _ X T).injective
  apply Subtype.ext
  rw [← Category.id_comp (sharpMapOverPrecomp (f ≫ g) T), sharpFamily_precomp, sharpFamily_precomp,
    ← Category.id_comp (sharpMapOverPrecomp g T), sharpFamily_precomp, Over.comp_left,
    whiskerLeft_comp, Category.assoc]

private theorem precomp_inverse_of_markedInverse {S : SSet.{u}} {X Y : MarkedSSetOver S}
    (f : X ⟶ Y) (g : Y ⟶ X) (hX : markedHomotopic (f ≫ g) (𝟙 X))
    (hY : markedHomotopic (g ≫ f) (𝟙 Y)) (Z : MarkedSSetOver S) :
    HasSimplicialHomotopyInverse (sharpMapOverPrecomp f Z) := by
  have h₀ := precomp_homotopy hY Z
  have h₁ := precomp_homotopy hX Z
  rw [precomp_comp, precomp_id] at h₀ h₁
  exact ⟨sharpMapOverPrecomp g Z, h₀, h₁⟩

/-- The formal Yoneda comparison in HA B.2.4. The reverse test uses no Kan hypothesis.
The forward test uses the Kan instance on the sharp endomorphism space from B.1.14. -/
private theorem patternEquivalence_iff_markedInverse {S : SSet.{u}}
    {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)} {T : Set ((Δ[2] : SSet.{u}) ⟶ S)}
    {A : Type w} {K : A → SSet.{u}} {p : ∀ α, simplicialLeftCone (K α) ⟶ S}
    {X Y : (OverPattern MS).FullSubcategory} (f : X ⟶ Y)
    (hP : IsPattern S MS T K p)
    (hX : IsFibered MS T p X.obj) (hY : IsFibered MS T p Y.obj) :
    (∀ Z : (OverPattern MS).FullSubcategory, IsFibered MS T p Z.obj →
      HasSimplicialHomotopyInverse (sharpMapOverPrecomp f.hom Z.obj)) ↔
    ∃ g : Y ⟶ X, markedHomotopic (f ≫ g).hom (𝟙 _) ∧ markedHomotopic (g ≫ f).hom (𝟙 _) := by
  constructor
  · intro h
    have hId : MarkedSSet.cofibrations ((𝟙 Y : Y ⟶ Y).hom.left) :=
      (MarkedSSet.cofibrations_iff _).2 (by
        change Mono (𝟙 Y.obj.left.obj)
        infer_instance)
    let : (sharpMapOver Y.obj Y.obj : SSet.{u}).KanComplex :=
      (categoricalPatternMappingFibration S MS T A K p hP Y Y (𝟙 Y) hId Y hY).2.1
    obtain ⟨g, h₀, h₁⟩ := markedInverse_of_precomp f.hom (h X hX) (h Y hY)
    exact ⟨ObjectProperty.homMk g, h₀, h₁⟩
  · rintro ⟨g, h₀, h₁⟩ Z _
    exact precomp_inverse_of_markedInverse f.hom g.hom h₀ h₁ Z.obj

section FiberComparison

open HigherToposTheory (MarkedSSet baseChangeMap baseChangeMap_fst baseChangeMap_snd
  functionSpaceIsoClass_eq_of_cylinder isLocallyCocartesianEdge_iff_of_isPullback IsEquivalenceEdge)
open HigherAlgebra (isEquivalenceEdge_iff_nonempty_invStruct)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence
  isCategoricalEquivalence_iff_categoricalEquivalences)

variable {S : SSet.{u}} {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)}
  {T : Set ((Δ[2] : SSet.{u}) ⟶ S)} {A : Type w} {K : A → SSet.{u}}
  {p : ∀ α, simplicialLeftCone (K α) ⟶ S}

private theorem constant_degenerate (s : S _⦋0⦌) (n : ℕ) :
    SSet.yonedaEquiv (SSet.const s : (Δ[n + 1] : SSet.{u}) ⟶ S) ∈ S.degenerate (n + 1) :=
  ⟨0, n.succ_pos, SimplexCategory.const _ _ 0, s, rfl⟩

/-- A marked edge above a constant base-change edge factors through a vertex fiber,
where it is an equivalence. -/
private theorem isEquivalenceEdge_of_marked_vertical_pullback (hP : IsPattern S MS T K p)
    {X : MarkedSSetOver S} (hX : IsFibered MS T p X)
    {B : SSet.{u}} [B.Quasicategory] (b : B ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ pullback X.hom.hom b)
    (hm : e ≫ pullback.fst _ _ ∈ X.left.marked)
    {v : B _⦋0⦌} (hv : e ≫ pullback.snd _ _ = SSet.const v) :
    IsEquivalenceEdge e := by
  let q := X.hom.hom
  let j : (Δ[0] : SSet.{u}) ⟶ B := SSet.const v
  let x : (Δ[1] : SSet.{u}) ⟶ X.left.obj := e ≫ pullback.fst _ _
  let point := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
  have hj : j ≫ b = SSet.const (b.app _ v) := SSet.const_comp _ _
  have hx : x ≫ q = point ≫ (j ≫ b) := by
    dsimp [x, q]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hv, SSet.const_comp,
      hj, SSet.comp_const]
  let e₀ := pullback.lift x point hx
  have hMark : HigherAlgebra.HasCocartesianMarking MS T X := hX.1
  have hF := hMark.isCocartesianFibration_pullback_snd (j ≫ b)
    (fun k ↦ by rw [hj, SSet.comp_const]; exact hP.1 _ (constant_degenerate _ 0))
    (fun σ ↦ by rw [hj, SSet.comp_const]; exact hP.2.1 _ (constant_degenerate _ 1))
  have hLocal := (hMark.marked_eq ▸ hm : e ≫ pullback.fst _ _ ∈
    {a | a ≫ q ∈ MS ∧ HigherToposTheory.IsLocallyCocartesianEdge q a})
  have hLocal₀ : HigherToposTheory.IsLocallyCocartesianEdge (pullback.snd q (j ≫ b)) e₀ := by
    apply (isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback _ _) e₀).2
    rw [pullback.lift_fst]
    exact hLocal.2
  have hCart := HigherAlgebra.Quasicategory.isCocartesianEdge_of_isLocallyCocartesianEdge hF hLocal₀
  let : InnerFibration q := hMark.1
  let : InnerFibration (pullback.snd q (j ≫ b)) := inferInstance
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback q (j ≫ b)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd q (j ≫ b))
  have he₀ : IsEquivalenceEdge e₀ := by
    apply (isEquivalenceEdge_iff_nonempty_invStruct _).2
    apply HigherAlgebra.Quasicategory.nonempty_invStruct_of_isCocartesianEdge
      (p := pullback.snd q (j ≫ b))
    · simpa using hCart
    · let s₀ := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1)
      have edgeEq : (Edge.id s₀).edge =
          ((Edge.mk' (SSet.yonedaEquiv e₀)).map (pullback.snd q (j ≫ b))).edge :=
        SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
      exact ⟨(Edge.InvStruct.invStructId s₀).ofEq edgeEq⟩
  let k : pullback q (j ≫ b) ⟶ pullback q b :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ j) (by rw [Category.assoc, pullback.condition])
  have he : e₀ ≫ k = e := by
    apply pullback.hom_ext
    · simp [k, e₀, x, q]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, hv]
      exact SSet.comp_const _ _
  rw [← he]
  let : InnerFibration (pullback.snd q b) := inferInstance
  let : (pullback q b).Quasicategory := quasicategory_of_innerFibration (pullback.snd q b)
  exact (HigherAlgebra.equivalenceMarkingMap k).map_mem he₀

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_functionSpaceIsoClass_of_markedHomotopic (hP : IsPattern S MS T K p)
    {X Y : MarkedSSetOver S} (hY : IsFibered MS T p Y) {f g : X ⟶ Y}
    (h : markedHomotopic f g) {B : SSet.{u}} [B.Quasicategory] (b : B ⟶ S) :
    functionSpaceIsoClass (baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f)) b) =
      functionSpaceIsoClass (baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w g)) b) := by
  obtain ⟨H, hb, h₀, h₁⟩ := h
  let P := pullback X.hom.hom b
  let U : P ⊗ (Δ[1] : SSet.{u}) ⟶ Y.left.obj :=
    lift (snd _ _) (fst _ _ ≫ pullback.fst _ _) ≫ H.hom
  have hU : U ≫ Y.hom.hom = (fst _ _ ≫ pullback.snd _ _) ≫ b := by
    change U ≫ Y.hom.hom = (fst P (Δ[1] : SSet.{u}) ≫ pullback.snd X.hom.hom b) ≫ b
    have w := congrArg MarkedSSet.Hom.hom hb
    simp only [comp_hom, snd_hom] at w
    dsimp only [U]
    calc
      _ = lift (snd P Δ[1]) (fst P Δ[1] ≫ pullback.fst X.hom.hom b) ≫
          (H.hom ≫ Y.hom.hom) := Category.assoc _ _ _
      _ = fst P Δ[1] ≫ pullback.snd X.hom.hom b ≫ b := by
        rw [w, lift_snd_assoc, Category.assoc, pullback.condition]
  let C := pullback.lift U (fst _ _ ≫ pullback.snd _ _) hU
  have endpoint (i : Fin 2) (a : X ⟶ Y)
      (ha : sharp.map (stdSimplex.δ i) ▷ X.left ≫ H = snd _ _ ≫ a.left) :
      (if i = 1 then ι₀ else ι₁) ≫ C =
        baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w a)) b := by
    let ep : P ⟶ P ⊗ (Δ[1] : SSet.{u}) := if i = 1 then ι₀ else ι₁
    have e₁ : ep ≫ fst P (Δ[1] : SSet.{u}) = 𝟙 P := by
      dsimp [ep]
      fin_cases i <;> simp
    have he : lift (ep ≫ snd P (Δ[1] : SSet.{u})) (pullback.fst X.hom.hom b) =
        lift (stdSimplex.isTerminalObj₀.from P) (pullback.fst X.hom.hom b) ≫
          stdSimplex.δ i ▷ X.left.obj := by
      rw [endpoint_snd, lift_whiskerRight]
    apply pullback.hom_ext
    · have w := congrArg MarkedSSet.Hom.hom ha
      simp only [comp_hom, whiskerRight_hom, snd_hom] at w
      change ep ≫ C ≫ pullback.fst _ _ = _
      rw [pullback.lift_fst, baseChangeMap_fst]
      dsimp only [U]
      have k := comp_lift_assoc ep (snd P (Δ[1] : SSet.{u}))
        (fst P (Δ[1] : SSet.{u}) ≫ pullback.fst X.hom.hom b) H.hom
      have hp : ep ≫ fst P (Δ[1] : SSet.{u}) ≫ pullback.fst X.hom.hom b =
          pullback.fst X.hom.hom b := by
        rw [← Category.assoc, e₁, Category.id_comp]
      rw [hp, he, Category.assoc, w, lift_snd_assoc] at k
      exact (Category.assoc _ _ _).symm.trans k
    · change ep ≫ C ≫ pullback.snd _ _ = _
      rw [pullback.lift_snd, baseChangeMap_snd, ← Category.assoc ep, e₁, Category.id_comp]
  let : InnerFibration Y.hom.hom := hY.1.1
  let : InnerFibration (pullback.snd Y.hom.hom b) := inferInstance
  let : (pullback Y.hom.hom b).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Y.hom.hom b)
  rw [← endpoint 1 f h₀, ← endpoint 0 g h₁]
  apply functionSpaceIsoClass_eq_of_cylinder
  intro z
  let v : (Δ[1] : SSet.{u}) ⟶ P ⊗ (Δ[1] : SSet.{u}) := lift (SSet.const z) (𝟙 _)
  have hv : (v ≫ C) ≫ pullback.snd _ _ = SSet.const ((pullback.snd X.hom.hom b).app _ z) := by
    rw [Category.assoc, pullback.lift_snd, lift_fst_assoc, SSet.const_comp]
  have hm : (v ≫ C) ≫ pullback.fst _ _ ∈ Y.left.marked := by
    rw [Category.assoc, pullback.lift_fst]
    dsimp only [U]
    let k : sharp.obj (Δ[1] : SSet.{u}) ⟶ X.left :=
      ⟨SSet.const ((pullback.fst X.hom.hom b).app _ z), fun {_} _ ↦ by
        rw [SSet.comp_const]
        exact X.left.const_mem _⟩
    let m : sharp.obj (Δ[1] : SSet.{u}) ⟶ sharp.obj Δ[1] ⊗ X.left := lift (𝟙 _) k
    have hMark := (m ≫ H).map_mem
      (show (𝟙 (Δ[1] : SSet.{u})) ∈ (sharp.obj Δ[1]).marked from trivial)
    have hw := comp_lift_assoc v (snd P (Δ[1] : SSet.{u}))
      (fst P (Δ[1] : SSet.{u}) ≫ pullback.fst X.hom.hom b) H.hom
    rw [lift_snd, lift_fst_assoc, SSet.const_comp] at hw
    rw [hw]
    simpa only [Category.id_comp, comp_hom, lift_hom, id_hom, m, k] using hMark
  change Nonempty (Edge.mk' (SSet.yonedaEquiv (v ≫ C))).InvStruct
  exact (isEquivalenceEdge_iff_nonempty_invStruct (v ≫ C)).1
    (isEquivalenceEdge_of_marked_vertical_pullback (X := Y) hP hY b (v ≫ C) hm hv)

private theorem baseChangeMap_comp {X Y Z : MarkedSSetOver S}
    (f : X ⟶ Y) (g : Y ⟶ Z) {B : SSet.{u}} (b : B ⟶ S) :
    baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w (f ≫ g))) b =
      baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f)) b ≫
        baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w g)) b := by
  apply pullback.hom_ext
  · simp [Category.assoc, baseChangeMap_fst, Over.comp_left, comp_hom]
  · simp [Category.assoc, baseChangeMap_snd]

private theorem baseChangeMap_id (X : MarkedSSetOver S) {B : SSet.{u}} (b : B ⟶ S) :
    baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w (𝟙 X))) b = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [baseChangeMap_fst, baseChangeMap_snd, Over.id_left, id_hom]

/-- A marked homotopy inverse induces categorical equivalences on the literal edge pullbacks. -/
private theorem categoricalEquivalence_baseChange_of_markedInverse (hP : IsPattern S MS T K p)
    {X Y : MarkedSSetOver S} (hX : IsFibered MS T p X) (hY : IsFibered MS T p Y)
    (f : X ⟶ Y) (g : Y ⟶ X) (h₀ : markedHomotopic (f ≫ g) (𝟙 X))
    (h₁ : markedHomotopic (g ≫ f) (𝟙 Y)) {B : SSet.{u}} [B.Quasicategory] (b : B ⟶ S) :
    IsCategoricalEquivalence (baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f)) b) := by
  let : InnerFibration X.hom.hom := hX.1.1
  let : InnerFibration Y.hom.hom := hY.1.1
  let : InnerFibration (pullback.snd X.hom.hom b) := inferInstance
  let : InnerFibration (pullback.snd Y.hom.hom b) := inferInstance
  let : (pullback X.hom.hom b).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd X.hom.hom b)
  let : (pullback Y.hom.hom b).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Y.hom.hom b)
  apply (isCategoricalEquivalence_iff_categoricalEquivalences _).2
  apply (categoricalEquivalences_iff_exists_inverse _).2
  have k₀ := pullback_functionSpaceIsoClass_of_markedHomotopic hP hX h₀ b
  have k₁ := pullback_functionSpaceIsoClass_of_markedHomotopic hP hY h₁ b
  rw [baseChangeMap_comp, baseChangeMap_id] at k₀ k₁
  exact ⟨baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w g)) b, k₀, k₁⟩

/-- Over a constant edge, the vertex comparison is a retract of the edge comparison. -/
private theorem categoricalEquivalence_vertex_of_edge {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (h : ∀ e : (Δ[1] : SSet.{u}) ⟶ S,
      IsCategoricalEquivalence (baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f)) e))
    (s : S _⦋0⦌) :
    IsCategoricalEquivalence
      (baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f)) (SSet.const s : Δ[0] ⟶ S)) := by
  let w := congrArg MarkedSSet.Hom.hom (Over.w f)
  let a : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  let z := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
  let e := z ≫ a
  let j : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ 1
  have hj : j ≫ z = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  let incl {Q : SSet.{u}} (q : Q ⟶ S) : pullback q a ⟶ pullback q e :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ j) (by
      dsimp only [e]
      rw [pullback.condition, Category.assoc, ← Category.assoc j, hj, Category.id_comp])
  let proj {Q : SSet.{u}} (q : Q ⟶ S) : pullback q e ⟶ pullback q a :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ z) (by
      rw [Category.assoc, pullback.condition])
  have section_id {Q : SSet.{u}} (q : Q ⟶ S) : incl q ≫ proj q = 𝟙 _ := by
    apply pullback.hom_ext
    · simp [incl, proj, Category.assoc]
    · simp [incl, proj, Category.assoc, hj]
  have sqIncl : incl X.hom.hom ≫ baseChangeMap w e =
      baseChangeMap w a ≫ incl Y.hom.hom := by
    apply pullback.hom_ext <;> simp [incl, Category.assoc]
  have sqProj : proj X.hom.hom ≫ baseChangeMap w a =
      baseChangeMap w e ≫ proj Y.hom.hom := by
    apply pullback.hom_ext <;> simp [proj, Category.assoc]
  apply (isCategoricalEquivalence_iff_categoricalEquivalences _).2
  apply MorphismProperty.of_retract (P := SSet.categoricalEquivalences)
    (g := baseChangeMap w e) _ ((isCategoricalEquivalence_iff_categoricalEquivalences _).1 (h e))
  refine ⟨Arrow.homMk (incl X.hom.hom) (incl Y.hom.hom) sqIncl,
    Arrow.homMk (proj X.hom.hom) (proj Y.hom.hom) sqProj, ?_⟩
  apply Arrow.hom_ext
  · exact section_id _
  · exact section_id _

/-- The coCartesian form of HTT 2.4.4.4 applies on every edge when all edges are marked. -/
private theorem categoricalEquivalence_edge_of_vertex {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (hX : IsFibered MS T p X) (hY : IsFibered MS T p Y) (hAll : ∀ e, e ∈ MS)
    (h : ∀ s : S _⦋0⦌, IsCategoricalEquivalence
      (baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f)) (SSet.const s : Δ[0] ⟶ S)))
    (e : (Δ[1] : SSet.{u}) ⟶ S) :
    IsCategoricalEquivalence (baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f)) e) := by
  let w := congrArg MarkedSSet.Hom.hom (Over.w f)
  let F := baseChangeMap w e
  have hMarkX : HigherAlgebra.HasCocartesianMarking MS T X := hX.1
  have hMarkY : HigherAlgebra.HasCocartesianMarking MS T Y := hY.1
  have hCX := hMarkX.2.1 e (hAll e)
  have hCY := hMarkY.2.1 e (hAll e)
  apply (isCategoricalEquivalence_iff_categoricalEquivalences _).2
  refine HigherAlgebra.Quasicategory.categoricalEquivalences_of_forall_fiber hCX hCY
    (baseChangeMap_snd w e) (fun d hd ↦ ?_) fun s ↦ ?_
  · have hlocX := (isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback _ _) d).1
      (HigherToposTheory.IsCocartesianEdge.isLocallyCocartesianEdge hd)
    have hm : d ≫ pullback.fst X.hom.hom e ∈ X.left.marked := by
      rw [hMarkX.marked_eq]
      exact ⟨hAll _, hlocX⟩
    have hy := f.left.map_mem hm
    rw [hMarkY.marked_eq] at hy
    apply HigherAlgebra.Quasicategory.isCocartesianEdge_of_isLocallyCocartesianEdge hCY
    apply (isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback _ _) (d ≫ F)).2
    rw [Category.assoc, show F ≫ pullback.fst Y.hom.hom e = _ from baseChangeMap_fst w e,
      ← Category.assoc]
    exact hy.2
  · apply (isCategoricalEquivalence_iff_categoricalEquivalences _).1
    apply (HigherToposTheory.isCategoricalEquivalence_baseChangeMap_iterated_iff w e (SSet.const s)).2
    rw [SSet.const_comp]
    exact h (e.app _ s)

end FiberComparison

section GoodObjects

open HigherToposTheory (baseChangeMap baseChangeMap_fst baseChangeMap_snd
  isLocallyCocartesianEdge_iff_of_isPullback)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence
  isCategoricalEquivalence_iff_categoricalEquivalences)
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

variable {S : SSet.{u}} {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)}
  {T : Set ((Δ[2] : SSet.{u}) ⟶ S)} {A : Type w} {K : A → SSet.{u}}
  {p : ∀ α, simplicialLeftCone (K α) ⟶ S}

private def Good {X Y : MarkedSSetOver S} (f : X ⟶ Y) (W : MarkedSSetOver S) : Prop :=
  HasSimplicialHomotopyInverse (sharpMapOverPostcomp W f)

private abbrev flatSource (W : MarkedSSetOver S) :=
  (flatOver S).obj ((forgetOver S).obj W)

private abbrev flatCounit (W : MarkedSSetOver S) : flatSource W ⟶ W :=
  (flatOverAdjunction S).counit.app W

private theorem marked_of_marked_image {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (hX : IsFibered MS T p X) (hY : IsFibered MS T p Y)
    (hEdge : ∀ e : (Δ[1] : SSet.{u}) ⟶ S,
      IsCategoricalEquivalence (baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f)) e))
    (d : (Δ[1] : SSet.{u}) ⟶ X.left.obj) (hd : d ≫ f.left.hom ∈ Y.left.marked) :
    d ∈ X.left.marked := by
  have hMarkX : HigherAlgebra.HasCocartesianMarking MS T X := hX.1
  have hMarkY : HigherAlgebra.HasCocartesianMarking MS T Y := hY.1
  let w := congrArg MarkedSSet.Hom.hom (Over.w f)
  let e := d ≫ X.hom.hom
  have hw : f.left.hom ≫ Y.hom.hom = X.hom.hom := w
  rw [hMarkY.marked_eq] at hd
  change (d ≫ f.left.hom) ≫ Y.hom.hom ∈ MS ∧
    HigherToposTheory.IsLocallyCocartesianEdge Y.hom.hom (d ≫ f.left.hom) at hd
  rw [Category.assoc, hw] at hd
  have hCX := hMarkX.2.1 e hd.1
  have hCY := hMarkY.2.1 e hd.1
  let F := baseChangeMap w e
  let j := pullback.lift d (𝟙 (Δ[1] : SSet.{u})) (Category.id_comp e).symm
  have hF := (isCategoricalEquivalence_iff_categoricalEquivalences _).1 (hEdge e)
  have hPr : F ≫ pullback.snd Y.hom.hom e = pullback.snd X.hom.hom e :=
    baseChangeMap_snd w e
  have hPrF : categoricalFibrations (F ≫ pullback.snd Y.hom.hom e) :=
    hPr ▸ hCX.categoricalFibrations_of_arbitrary_base
  have hC := HigherToposTheory.CartesianIntervalCorrespondence.isCocartesianEdge_iff_of_equivalence_over
    F (pullback.snd Y.hom.hom e) hCY.categoricalFibrations_of_arbitrary_base hPrF hF j
  rw [hPr] at hC
  have hjY : (j ≫ F) ≫ pullback.fst Y.hom.hom e = d ≫ f.left.hom := by
    rw [Category.assoc, show F ≫ pullback.fst Y.hom.hom e = _ from baseChangeMap_fst w e,
      ← Category.assoc, pullback.lift_fst]
  have hj : HigherToposTheory.IsCocartesianEdge (pullback.snd Y.hom.hom e) (j ≫ F) := by
    apply HigherAlgebra.Quasicategory.isCocartesianEdge_of_isLocallyCocartesianEdge hCY
    apply (isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback _ _) _).2
    rw [hjY]
    exact hd.2
  rw [hMarkX.marked_eq]
  refine ⟨hd.1, ?_⟩
  have h := (isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback _ _) j).1
    ((hC.2 hj).isLocallyCocartesianEdge)
  rwa [show j ≫ pullback.fst X.hom.hom e = d from pullback.lift_fst _ _ _] at h

private theorem sharpFamily_flatCounit {W Z : MarkedSSetOver S} {Q : SSet.{u}}
    (a : Q ⟶ (sharpMapOver W Z : SSet.{u})) :
    (sharpMapOverEquiv Q (flatSource W) Z (a ≫ sharpMapOverPrecomp (flatCounit W) Z)).1.hom =
      (sharpMapOverEquiv Q W Z a).1.hom := by
  rw [sharpFamily_precomp, comp_hom, whiskerLeft_hom, flatOverAdjunction_counit_hom]
  change (Q ◁ 𝟙 W.left.obj) ≫ _ = _
  rw [whiskerLeft_id]
  exact Category.id_comp _

private instance sharpMapOverPrecomp_flatCounit_mono (W Z : MarkedSSetOver S) :
    Mono (sharpMapOverPrecomp (flatCounit W) Z) := by
  constructor
  intro Q a b h
  apply (sharpMapOverEquiv Q W Z).injective
  apply Subtype.ext
  apply MarkedSSet.hom_ext
  rw [← sharpFamily_flatCounit a, ← sharpFamily_flatCounit b, h]

/-- At a fibered target, the marking restriction presents a full subcomplex:
a simplex is in its image exactly when each of its vertices is in the image. -/
private theorem flatCounit_full (W Z : MarkedSSetOver S)
    [Fibration (sharpMapOverPrecomp (flatCounit W) Z)] {n : ℕ}
    (a : (Δ[n] : SSet.{u}) ⟶ (sharpMapOver (flatSource W) Z : SSet.{u})) :
    (∃ b, b ≫ sharpMapOverPrecomp (flatCounit W) Z = a) ↔
      ∀ v : (Δ[0] : SSet.{u}) ⟶ Δ[n], ∃ b,
        b ≫ sharpMapOverPrecomp (flatCounit W) Z = v ≫ a := by
  constructor
  · rintro ⟨b, rfl⟩ v
    exact ⟨v ≫ b, Category.assoc _ _ _⟩
  · intro h
    let v := stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
    obtain ⟨b, hb⟩ := h v
    let q := sharpMapOverPrecomp (flatCounit W) Z
    have sq : CommSq b v q a := ⟨hb⟩
    have hv : anodyneExtensions v :=
      leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyneExtensions_initialVertex n)
    obtain ⟨l⟩ := ((hv q (mem_fibrations q)).sq_hasLift sq).exists_lift
    exact ⟨l.l, l.fac_right⟩

private theorem sharpPrecomp_postcomp {U V X Y : MarkedSSetOver S} (i : U ⟶ V) (f : X ⟶ Y) :
    sharpMapOverPrecomp i X ≫ sharpMapOverPostcomp U f =
      sharpMapOverPostcomp V f ≫ sharpMapOverPrecomp i Y := by
  let Q := (sharpMapOver V X : SSet.{u})
  let h := 𝟙 Q
  have h₁ : (sharpMapOverEquiv Q U Y
      ((h ≫ sharpMapOverPrecomp i X) ≫ sharpMapOverPostcomp U f)).1 =
      (sharp.obj Q ◁ i.left ≫ (sharpMapOverEquiv Q V X h).1) ≫ f.left := by
    rw [sharpMapOverEquiv_comp_postcomp, sharpFamily_precomp]
  have h₂ : (sharpMapOverEquiv Q U Y
      ((h ≫ sharpMapOverPostcomp V f) ≫ sharpMapOverPrecomp i Y)).1 =
      sharp.obj Q ◁ i.left ≫ (sharpMapOverEquiv Q V X h).1 ≫ f.left := by
    rw [sharpFamily_precomp, sharpMapOverEquiv_comp_postcomp]
  apply (sharpMapOverEquiv Q U Y).injective
  apply Subtype.ext
  have he := h₁.trans ((Category.assoc _ _ _).trans h₂.symm)
  rwa [show h = 𝟙 Q from rfl, Category.id_comp, Category.id_comp] at he

/-- Mark preservation on a sharp family can be tested after postcomposition with a map
that reflects the marking. Thus the two restriction inclusions form a strict pullback. -/
private theorem flatCounit_isPullback {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (reflects : ∀ e, e ≫ f.left.hom ∈ Y.left.marked → e ∈ X.left.marked) (W : MarkedSSetOver S) :
    IsPullback (sharpMapOverPrecomp (flatCounit W) X) (sharpMapOverPostcomp W f)
      (sharpMapOverPostcomp (flatSource W) f) (sharpMapOverPrecomp (flatCounit W) Y) := by
  let k := sharpMapOverPostcomp (flatSource W) f
  let q := sharpMapOverPrecomp (flatCounit W) Y
  have w := sharpPrecomp_postcomp (flatCounit W) f
  have lifted (s : PullbackCone k q) :
      ∃ l : s.pt ⟶ (sharpMapOver W X : SSet.{u}),
        l ≫ sharpMapOverPrecomp (flatCounit W) X = s.fst := by
    let a := sharpMapOverEquiv s.pt (flatSource W) X s.fst
    let b := sharpMapOverEquiv s.pt W Y s.snd
    let aHom : (sharp.obj s.pt ⊗ W.left).obj ⟶ X.left.obj := a.1.hom
    let bHom : (sharp.obj s.pt ⊗ W.left).obj ⟶ Y.left.obj := b.1.hom
    have h : aHom ≫ f.left.hom = bHom := by
      have hs := congrArg
        (fun z ↦ (sharpMapOverEquiv s.pt (flatSource W) Y z).1.hom) s.condition
      rwa [sharpMapOverEquiv_comp_postcomp, comp_hom, sharpFamily_flatCounit] at hs
    let c : sharp.obj s.pt ⊗ W.left ⟶ X.left :=
      ⟨aHom, fun {e} he ↦ reflects (e ≫ aHom) (by
        rw [Category.assoc, h]
        exact b.1.map_mem he)⟩
    have hc : c ≫ X.hom = snd _ _ ≫ W.hom := by
      apply MarkedSSet.hom_ext
      have ha := congrArg MarkedSSet.Hom.hom a.2
      exact ha
    let l := (sharpMapOverEquiv s.pt W X).symm ⟨c, hc⟩
    refine ⟨l, ?_⟩
    apply (sharpMapOverEquiv s.pt (flatSource W) X).injective
    apply Subtype.ext
    apply MarkedSSet.hom_ext
    rw [sharpFamily_flatCounit, Equiv.apply_symm_apply]
  classical
  let l (s : PullbackCone k q) := (lifted s).choose
  have hl (s : PullbackCone k q) : l s ≫ sharpMapOverPrecomp (flatCounit W) X = s.fst :=
    (lifted s).choose_spec
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w l hl ?_ ?_)
  · intro s
    apply (cancel_mono q).1
    rw [Category.assoc, ← w, ← Category.assoc, hl, s.condition]
  · intro s m hm _
    exact (cancel_mono (sharpMapOverPrecomp (flatCounit W) X)).1 (hm.trans (hl s).symm)

private theorem flatSource_property (hP : IsPattern S MS T K p) (W : MarkedSSetOver S) :
    OverPattern MS (flatSource W) :=
  (HigherAlgebra.MarkedOver.flat (HigherAlgebra.IsCategoricalPattern.const_mem
    (show HigherAlgebra.IsCategoricalPattern S MS T K p from hP)) W.hom.hom).property

private theorem sharpMapping_kan (hP : IsPattern S MS T K p)
    (W Z : (OverPattern MS).FullSubcategory) (hZ : IsFibered MS T p Z.obj) :
    (sharpMapOver W.obj Z.obj : SSet.{u}).KanComplex := by
  have hId : MarkedSSet.cofibrations ((𝟙 W : W ⟶ W).hom.left) :=
    (MarkedSSet.cofibrations_iff _).2 (by
      change Mono (𝟙 W.obj.left.obj)
      infer_instance)
  exact (categoricalPatternMappingFibration S MS T A K p hP W W (𝟙 W) hId Z hZ).2.1

/-- Step (a) of HA B.2.4. Goodness for the flat marking implies goodness for the
given marking by restriction to the marking-preserving mapping spaces. -/
private theorem good_of_good_flat (hP : IsPattern S MS T K p)
    {X Y : (OverPattern MS).FullSubcategory} (f : X ⟶ Y)
    (hX : IsFibered MS T p X.obj) (hY : IsFibered MS T p Y.obj)
    (hEdge : ∀ e : (Δ[1] : SSet.{u}) ⟶ S,
      IsCategoricalEquivalence (baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f.hom)) e))
    (W : (OverPattern MS).FullSubcategory) (hW : Good f.hom (flatSource W.obj)) :
    Good f.hom W.obj := by
  let V : (OverPattern MS).FullSubcategory := ⟨flatSource W.obj, flatSource_property hP W.obj⟩
  let i : V ⟶ W := ObjectProperty.homMk (flatCounit W.obj)
  have hi : MarkedSSet.cofibrations i.hom.left := (MarkedSSet.cofibrations_iff _).2 (by
    change Mono (𝟙 W.obj.left.obj)
    infer_instance)
  have hy := categoricalPatternMappingFibration S MS T A K p hP V W i hi Y hY
  let : (sharpMapOver W.obj Y.obj : SSet.{u}).KanComplex := hy.2.1
  let : (sharpMapOver (flatSource W.obj) Y.obj : SSet.{u}).KanComplex := hy.2.2.1
  let : (sharpMapOver (flatSource W.obj) X.obj : SSet.{u}).KanComplex := sharpMapping_kan hP V X hX
  let : (sharpMapOver W.obj X.obj : SSet.{u}).KanComplex := sharpMapping_kan hP W X hX
  let k := sharpMapOverPostcomp (flatSource W.obj) f.hom
  let q := sharpMapOverPrecomp (flatCounit W.obj) Y.obj
  let : Fibration q := hy.1
  let : (pullback k q).KanComplex := haveI := kanFibration_pullback_fst k q
    isFibrant_of_fibration (pullback.fst k q)
  let sq := flatCounit_isPullback f.hom (marked_of_marked_image f.hom hX hY hEdge) W.obj
  exact hasSimplicialHomotopyInverse_of_iso_square (pullback.snd k q) _ sq.isoPullback.inv (𝟙 _)
    (by rw [Category.comp_id, sq.isoPullback_inv_snd])
    (hasSimplicialHomotopyInverse_pullback_snd_of_fibration k q hW)

private abbrev flatDiagram {B : SSet.{u}} (b : B ⟶ S) := (flatOver S).obj (Over.mk b)

private abbrev patternFlat (hP : IsPattern S MS T K p) (B : Over S) :
    (OverPattern MS).FullSubcategory :=
  ⟨(flatOver S).obj B, (HigherAlgebra.MarkedOver.flat
    (HigherAlgebra.IsCategoricalPattern.const_mem
      (show HigherAlgebra.IsCategoricalPattern S MS T K p from hP)) B.hom).property⟩

private theorem sharpMapping_restriction (hP : IsPattern S MS T K p)
    {U V : (OverPattern MS).FullSubcategory} (i : U ⟶ V) (hi : Mono i.hom.left.hom)
    (Z : (OverPattern MS).FullSubcategory) (hZ : IsFibered MS T p Z.obj) :
    Fibration (sharpMapOverPrecomp i.hom Z.obj) ∧
      (sharpMapOver V.obj Z.obj : SSet.{u}).KanComplex ∧
      (sharpMapOver U.obj Z.obj : SSet.{u}).KanComplex := by
  have h := categoricalPatternMappingFibration S MS T A K p hP U V i
    ((MarkedSSet.cofibrations_iff _).2 hi) Z hZ
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Step (b) of HA B.2.4. Restriction sends the marked pushout to strict pullbacks.
The actual vertical restrictions are Kan fibrations by B.1.14. -/
private theorem good_of_markedPushout (hP : IsPattern S MS T K p)
    {X Y U V W D : (OverPattern MS).FullSubcategory} (f : X ⟶ Y)
    (hX : IsFibered MS T p X.obj) (hY : IsFibered MS T p Y.obj)
    {i : U ⟶ V} {j : U ⟶ W} {k : V ⟶ D} {l : W ⟶ D}
    (sq : IsPushout i.hom j.hom k.hom l.hom) (hj : Mono j.hom.left.hom)
    (hk : Mono k.hom.left.hom) (hU : Good f.hom U.obj) (hV : Good f.hom V.obj)
    (hW : Good f.hom W.obj) : Good f.hom D.obj := by
  obtain ⟨hxj, hxW, hxU⟩ := sharpMapping_restriction hP j hj X hX
  obtain ⟨hyj, hyW, hyU⟩ := sharpMapping_restriction hP j hj Y hY
  obtain ⟨hxk, hxD, hxV⟩ := sharpMapping_restriction hP k hk X hX
  obtain ⟨hyk, hyD, hyV⟩ := sharpMapping_restriction hP k hk Y hY
  let px := sharpMapOverPrecomp j.hom X.obj
  let py := sharpMapOverPrecomp j.hom Y.obj
  let tx := sharpMapOverPrecomp i.hom X.obj
  let ty := sharpMapOverPrecomp i.hom Y.obj
  let : Fibration px := hxj
  let : Fibration py := hyj
  let : (pullback px tx).KanComplex := haveI := kanFibration_pullback_snd px tx
    isFibrant_of_fibration (pullback.snd px tx)
  let : (pullback py ty).KanComplex := haveI := kanFibration_pullback_snd py ty
    isFibrant_of_fibration (pullback.snd py ty)
  have wk (B : (OverPattern MS).FullSubcategory) {C : (OverPattern MS).FullSubcategory}
      (a : B ⟶ C) := sharpPrecomp_postcomp a.hom f.hom
  let m := pullback.map px tx py ty (sharpMapOverPostcomp W.obj f.hom)
    (sharpMapOverPostcomp V.obj f.hom) (sharpMapOverPostcomp U.obj f.hom) (wk U j) (wk U i)
  have hm : HasSimplicialHomotopyInverse m :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans _ _ _
      (wk U i).symm (wk U j).symm hV hW hU
  let sx := isPullback_sharpMapOverPrecomp_of_isPushout sq.flip X.obj
  let sy := isPullback_sharpMapOverPrecomp_of_isPushout sq.flip Y.obj
  have hc : sharpMapOverPostcomp D.obj f.hom ≫ sy.isoPullback.hom = sx.isoPullback.hom ≫ m := by
    apply pullback.hom_ext
    · rw [Category.assoc, sy.isoPullback_hom_fst, Category.assoc,
        show m ≫ pullback.fst py ty = pullback.fst px tx ≫ sharpMapOverPostcomp W.obj f.hom from
          pullback.lift_fst _ _ _,
        ← Category.assoc, sx.isoPullback_hom_fst]
      exact (wk W l).symm
    · rw [Category.assoc, sy.isoPullback_hom_snd, Category.assoc,
        show m ≫ pullback.snd py ty = pullback.snd px tx ≫ sharpMapOverPostcomp V.obj f.hom from
          pullback.lift_snd _ _ _,
        ← Category.assoc, sx.isoPullback_hom_snd]
      exact (wk V k).symm
  exact hasSimplicialHomotopyInverse_of_iso_square m _ sx.isoPullback.inv sy.isoPullback.inv
    (by rw [Iso.comp_inv_eq, Category.assoc, hc, Iso.inv_hom_id_assoc]) hm

private def flatDiagramMap {U V : SSet.{u}} {u : U ⟶ S} {v : V ⟶ S}
    (i : U ⟶ V) (w : i ≫ v = u) : flatDiagram u ⟶ flatDiagram v :=
  (flatOver S).map (Over.homMk i w : Over.mk u ⟶ Over.mk v)

private theorem flatDiagramMap_pushout {U V W D : SSet.{u}}
    {i : U ⟶ V} {j : U ⟶ W} {k : V ⟶ D} {l : W ⟶ D}
    (sq : IsPushout i j k l) (b : D ⟶ S) :
    IsPushout
      (flatDiagramMap i (rfl : i ≫ k ≫ b = _))
      (flatDiagramMap j (by rw [← Category.assoc, ← sq.w, Category.assoc] :
        j ≫ l ≫ b = i ≫ k ≫ b))
      (flatDiagramMap k (rfl : k ≫ b = _))
      (flatDiagramMap l (rfl : l ≫ b = _)) := by
  let i₀ : Over.mk (i ≫ k ≫ b) ⟶ Over.mk (k ≫ b) := Over.homMk i rfl
  let j₀ : Over.mk (i ≫ k ≫ b) ⟶ Over.mk (l ≫ b) :=
    Over.homMk j (by
      change j ≫ l ≫ b = i ≫ k ≫ b
      rw [← Category.assoc, ← sq.w, Category.assoc])
  let k₀ : Over.mk (k ≫ b) ⟶ Over.mk b := Over.homMk k rfl
  let l₀ : Over.mk (l ≫ b) ⟶ Over.mk b := Over.homMk l rfl
  have w₀ : i₀ ≫ k₀ = j₀ ≫ l₀ := Over.OverMorphism.ext sq.w
  let : ReflectsColimitsOfShape WalkingSpan (Over.forget S) := inferInstance
  have sq₀ : IsPushout i₀ j₀ k₀ l₀ := IsPushout.of_map (Over.forget S) w₀ sq
  let : PreservesColimitsOfShape WalkingSpan (flatOver S) :=
    (flatOverAdjunction S).leftAdjoint_preservesColimits.preservesColimitsOfShape
  exact sq₀.map (flatOver S)

private theorem good_flat_of_pushout (hP : IsPattern S MS T K p)
    {X Y : (OverPattern MS).FullSubcategory} (f : X ⟶ Y)
    (hX : IsFibered MS T p X.obj) (hY : IsFibered MS T p Y.obj)
    {U V W D : SSet.{u}} {i : U ⟶ V} {j : U ⟶ W} {k : V ⟶ D} {l : W ⟶ D}
    (sq : IsPushout i j k l) [Mono j] [Mono k] (b : D ⟶ S)
    (hU : Good f.hom (flatDiagram (i ≫ k ≫ b))) (hV : Good f.hom (flatDiagram (k ≫ b)))
    (hW : Good f.hom (flatDiagram (l ≫ b))) : Good f.hom (flatDiagram b) := by
  let U' := patternFlat hP (Over.mk (i ≫ k ≫ b))
  let V' := patternFlat hP (Over.mk (k ≫ b))
  let W' := patternFlat hP (Over.mk (l ≫ b))
  let D' := patternFlat hP (Over.mk b)
  let i' : U' ⟶ V' := ObjectProperty.homMk (flatDiagramMap i rfl)
  let j' : U' ⟶ W' := ObjectProperty.homMk (flatDiagramMap j (by
    rw [← Category.assoc, ← sq.w, Category.assoc]))
  let k' : V' ⟶ D' := ObjectProperty.homMk (flatDiagramMap k rfl)
  let l' : W' ⟶ D' := ObjectProperty.homMk (flatDiagramMap l rfl)
  have sq' : IsPushout i'.hom j'.hom k'.hom l'.hom := flatDiagramMap_pushout sq b
  have hj : Mono j'.hom.left.hom := by
    change Mono j
    infer_instance
  have hk : Mono k'.hom.left.hom := by
    change Mono k
    infer_instance
  exact good_of_markedPushout (U := U') (V := V') (W := W') (D := D')
    (i := i') (j := j') (k := k') (l := l') hP f hX hY sq' hj hk hU hV hW

section SimplexGoodness

open BraidedCategory MonoidalClosed
open HigherToposTheory (necklaceSubcomplex necklaceHead necklaceTail)

private noncomputable abbrev pulledSections {B : SSet.{u}} (b : B ⟶ S) (Z : MarkedSSetOver S) :=
  sectionSpace (pullback.snd Z.hom.hom b) (𝟙 B)

private noncomputable abbrev sectionFamily {B Q : SSet.{u}} (b : B ⟶ S) (Z : MarkedSSetOver S)
    (a : Q ⟶ pulledSections b Z) :=
  sectionSpaceHomEquiv (pullback.snd Z.hom.hom b) (𝟙 B) Q a

private theorem sectionFamily_fst_injective {B Q : SSet.{u}} (b : B ⟶ S) (Z : MarkedSSetOver S) :
    Function.Injective (fun a : Q ⟶ pulledSections b Z ↦
      (sectionFamily b Z a).1 ≫ pullback.fst Z.hom.hom b) := by
  intro a a' h
  apply (sectionSpaceHomEquiv (pullback.snd Z.hom.hom b) (𝟙 B) Q).injective
  apply Subtype.ext
  apply pullback.hom_ext h
  exact (sectionFamily b Z a).2.trans (sectionFamily b Z a').2.symm

private noncomputable def flatSharpFamily {B Q : SSet.{u}} (b : B ⟶ S) (Z : MarkedSSetOver S)
    (a : Q ⟶ (sharpMapOver (flatDiagram b) Z : SSet.{u})) : Q ⊗ B ⟶ Z.left.obj :=
  (sharpMapOverEquiv Q (flatDiagram b) Z a).1.hom

private theorem flatSharpFamily_parameter {B Q R : SSet.{u}} (b : B ⟶ S) (Z : MarkedSSetOver S)
    (j : Q ⟶ R) (a : R ⟶ (sharpMapOver (flatDiagram b) Z : SSet.{u})) :
    flatSharpFamily b Z (j ≫ a) = j ▷ B ≫ flatSharpFamily b Z a := by
  have h := congrArg MarkedSSet.Hom.hom (sharpFamily_parameter (flatDiagram b) Z j a)
  rw [comp_hom, whiskerRight_hom] at h
  exact h

private theorem flatSharpFamily_postcomp {B Q : SSet.{u}} (b : B ⟶ S) {X Y : MarkedSSetOver S}
    (f : X ⟶ Y) (a : Q ⟶ (sharpMapOver (flatDiagram b) X : SSet.{u})) :
    flatSharpFamily b Y (a ≫ sharpMapOverPostcomp (flatDiagram b) f) =
      flatSharpFamily b X a ≫ f.left.hom := by
  exact congrArg MarkedSSet.Hom.hom (sharpMapOverEquiv_comp_postcomp (flatDiagram b) f a)

private noncomputable def flatSharpUniversalFamily {B : SSet.{u}} (b : B ⟶ S)
    (Z : MarkedSSetOver S) :
    let M := (sharpMapOver (flatDiagram b) Z : SSet.{u})
    {H : B ⊗ M ⟶ pullback Z.hom.hom b // H ≫ pullback.snd Z.hom.hom b = fst B M ≫ 𝟙 B} := by
  let M := (sharpMapOver (flatDiagram b) Z : SSet.{u})
  let v := sharpMapOverEquiv M (flatDiagram b) Z (𝟙 M)
  have hv : flatSharpFamily b Z (𝟙 M) ≫ Z.hom.hom = snd M B ≫ b :=
    congrArg MarkedSSet.Hom.hom v.2
  let H := (β_ B M).hom ≫ flatSharpFamily b Z (𝟙 M)
  have hH : H ≫ Z.hom.hom = fst B M ≫ b := by
    change ((β_ B M).hom ≫ flatSharpFamily b Z (𝟙 M)) ≫ _ = _
    rw [Category.assoc, hv, braiding_hom_snd_assoc]
  exact ⟨pullback.lift H (fst B M) hH, (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm⟩

private noncomputable def flatSharpToSection {B : SSet.{u}} (b : B ⟶ S) (Z : MarkedSSetOver S) :
    (sharpMapOver (flatDiagram b) Z : SSet.{u}) ⟶ pulledSections b Z :=
  (sectionSpaceHomEquiv (pullback.snd Z.hom.hom b) (𝟙 B) _).symm (flatSharpUniversalFamily b Z)

private theorem flatSharpToSection_family {B Q : SSet.{u}} (b : B ⟶ S) (Z : MarkedSSetOver S)
    (a : Q ⟶ (sharpMapOver (flatDiagram b) Z : SSet.{u})) :
    (sectionFamily b Z (a ≫ flatSharpToSection b Z)).1 ≫ pullback.fst Z.hom.hom b =
      (β_ B Q).hom ≫ flatSharpFamily b Z a := by
  rw [show (sectionFamily b Z (a ≫ flatSharpToSection b Z)).1 =
      B ◁ a ≫ (sectionFamily b Z (flatSharpToSection b Z)).1 from
    sectionSpaceHomEquiv_comp_parameter _ _ _ a, Category.assoc]
  have h : (sectionFamily b Z (flatSharpToSection b Z)).1 ≫ pullback.fst Z.hom.hom b =
      (β_ B (sharpMapOver (flatDiagram b) Z : SSet.{u})).hom ≫
        flatSharpFamily b Z (𝟙 _) := by
    unfold flatSharpToSection sectionFamily
    rw [Equiv.apply_symm_apply]
    exact pullback.lift_fst _ _ _
  have ha := flatSharpFamily_parameter b Z a (𝟙 _)
  rw [Category.comp_id] at ha
  rw [h, ← Category.assoc, braiding_naturality_right, Category.assoc, ← ha]

private theorem flatSharpToSection_naturality {B : SSet.{u}} (b : B ⟶ S)
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    sharpMapOverPostcomp (flatDiagram b) f ≫ flatSharpToSection b Y =
      flatSharpToSection b X ≫ sectionSpacePostcompose _ _
        (baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f)) b)
        (baseChangeMap_snd _ b) (𝟙 B) := by
  let F := baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f)) b
  let g := sectionSpacePostcompose _ _ F (baseChangeMap_snd _ _) (𝟙 B)
  let M := (sharpMapOver (flatDiagram b) X : SSet.{u})
  apply sectionFamily_fst_injective b Y
  change (sectionFamily b Y (sharpMapOverPostcomp (flatDiagram b) f ≫ flatSharpToSection b Y)).1 ≫
      pullback.fst Y.hom.hom b =
    (sectionFamily b Y (flatSharpToSection b X ≫ g)).1 ≫ pullback.fst Y.hom.hom b
  have hx := flatSharpToSection_family b X (𝟙 M)
  rw [Category.id_comp] at hx
  have hXY := flatSharpFamily_postcomp b f (𝟙 M)
  rw [Category.id_comp] at hXY
  have hg := sectionSpaceHomEquiv_comp_postcompose _ _ F (baseChangeMap_snd _ _) (𝟙 B)
    (flatSharpToSection b X)
  change (sectionFamily b Y (flatSharpToSection b X ≫ g)).1 =
    (sectionFamily b X (flatSharpToSection b X)).1 ≫ F at hg
  rw [flatSharpToSection_family, hXY, hg, Category.assoc,
    show F ≫ pullback.fst Y.hom.hom b = _ from baseChangeMap_fst _ b]
  rw [← Category.assoc (sectionFamily b X (flatSharpToSection b X)).1, hx, Category.assoc]

private theorem flatSharpToSection_injective {B Q : SSet.{u}} (b : B ⟶ S) (Z : MarkedSSetOver S) :
    Function.Injective (fun a : Q ⟶ (sharpMapOver (flatDiagram b) Z : SSet.{u}) ↦
      a ≫ flatSharpToSection b Z) := by
  intro a a' h
  apply (sharpMapOverEquiv Q (flatDiagram b) Z).injective
  apply Subtype.ext
  apply MarkedSSet.hom_ext
  have he := congrArg (fun z ↦ (sectionFamily b Z z).1 ≫ pullback.fst Z.hom.hom b) h
  rw [flatSharpToSection_family, flatSharpToSection_family] at he
  exact (cancel_epi (β_ B Q).hom).1 he

/-- A Kan family of sections already sends every edge with constant shape coordinate to a
vertical equivalence. In a fibered target, its projection is therefore marked. -/
private theorem flatSharpToSection_surjective {B Q : SSet.{u}} [B.Quasicategory] [Q.KanComplex]
    (hP : IsPattern S MS T K p) (b : B ⟶ S) {Z : MarkedSSetOver S}
    (hZ : IsFibered MS T p Z) (a : Q ⟶ pulledSections b Z) :
    ∃ v : Q ⟶ (sharpMapOver (flatDiagram b) Z : SSet.{u}), v ≫ flatSharpToSection b Z = a := by
  let H := sectionFamily b Z a
  let I : InnerFibration Z.hom.hom := hZ.1.1
  let : InnerFibration (pullback.snd Z.hom.hom b) := inferInstance
  let : (pullback Z.hom.hom b).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  have mark (e : (Δ[1] : SSet.{u}) ⟶ Q ⊗ B)
      (he : e ∈ (sharp.obj Q ⊗ (flatDiagram b).left).marked) :
      e ≫ (β_ Q B).hom ≫ H.1 ≫ pullback.fst Z.hom.hom b ∈ Z.left.marked := by
    have hs := (snd (sharp.obj Q) (flatDiagram b).left).map_mem he
    change e ≫ snd Q B ∈ (flat.obj B).marked at hs
    obtain ⟨x, hx⟩ := (mem_flat_marked_iff B _).1 hs
    let z : (Δ[1] : SSet.{u}) ⟶ pullback Z.hom.hom b := (e ≫ (β_ Q B).hom) ≫ H.1
    let m : Q ⟶ pullback Z.hom.hom b := lift (SSet.const x) (𝟙 Q) ≫ H.1
    have hz : z = (e ≫ fst Q B) ≫ m := by
      change (e ≫ (β_ Q B).hom) ≫ H.1 = (e ≫ fst Q B) ≫ lift (SSet.const x) (𝟙 Q) ≫ H.1
      rw [← Category.assoc (e ≫ fst Q B)]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, braiding_hom_fst, Category.assoc, lift_fst, SSet.comp_const, hx]
      · rw [Category.assoc, braiding_hom_snd, Category.assoc, lift_snd, Category.comp_id]
    have hInv : Nonempty (Edge.mk' (SSet.yonedaEquiv z)).InvStruct := by
      apply edge_mem_equivalenceCore_iff.1
      rw [hz, SSet.yonedaEquiv_comp]
      exact range_le_equivalenceCore_of_kanComplex m _ ⟨_, rfl⟩
    have hc := (HigherToposTheory.isCocartesianEdge_iff_shared (pullback.snd Z.hom.hom b) z).2
      (isCocartesianEdge_of_invStruct (pullback.snd Z.hom.hom b) z hInv)
    have hloc := (isLocallyCocartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback _ _) z).1
      hc.isLocallyCocartesianEdge
    have hbase : z ≫ pullback.snd Z.hom.hom b = SSet.const x := by
      change (e ≫ (β_ Q B).hom) ≫ H.1 ≫ pullback.snd Z.hom.hom b = _
      rw [H.2, Category.comp_id, Category.assoc, braiding_hom_fst, ← hx]
    have hPZ : HigherAlgebra.HasCocartesianMarking MS T Z := hZ.1
    have hmarked : z ≫ pullback.fst Z.hom.hom b ∈ Z.left.marked := by
      rw [hPZ.marked_eq]
      refine ⟨?_, hloc⟩
      rw [Category.assoc, pullback.condition, ← Category.assoc, hbase, SSet.const_comp]
      exact HigherAlgebra.IsCategoricalPattern.const_mem hP _
    change ((e ≫ (β_ Q B).hom) ≫ H.1) ≫ pullback.fst Z.hom.hom b ∈ Z.left.marked at hmarked
    rwa [Category.assoc, Category.assoc] at hmarked
  let G : sharp.obj Q ⊗ (flatDiagram b).left ⟶ Z.left :=
    ⟨(β_ Q B).hom ≫ H.1 ≫ pullback.fst Z.hom.hom b, fun he ↦ mark _ he⟩
  have hG : G ≫ Z.hom = snd _ _ ≫ (flatDiagram b).hom := by
    apply MarkedSSet.hom_ext
    change ((β_ Q B).hom ≫ H.1 ≫ pullback.fst Z.hom.hom b) ≫ Z.hom.hom = snd Q B ≫ b
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc H.1, H.2,
      Category.comp_id, braiding_hom_fst_assoc]
  let v := (sharpMapOverEquiv Q (flatDiagram b) Z).symm ⟨G, hG⟩
  refine ⟨v, sectionFamily_fst_injective b Z ?_⟩
  change (sectionFamily b Z (v ≫ flatSharpToSection b Z)).1 ≫ pullback.fst Z.hom.hom b =
    H.1 ≫ pullback.fst Z.hom.hom b
  have hv : flatSharpFamily b Z v = (β_ Q B).hom ≫ H.1 ≫ pullback.fst Z.hom.hom b :=
    congrArg (fun f ↦ f.1.hom) ((sharpMapOverEquiv Q (flatDiagram b) Z).apply_symm_apply ⟨G, hG⟩)
  rw [flatSharpToSection_family, hv]
  change (β_ B Q).hom ≫ (β_ Q B).hom ≫ H.1 ≫ pullback.fst Z.hom.hom b = _
  rw [← Category.assoc (β_ B Q).hom, SymmetricCategory.symmetry, Category.id_comp]

private noncomputable def flatSharpSectionCoreIso {B : SSet.{u}} [B.Quasicategory]
    (hP : IsPattern S MS T K p) (b : B ⟶ S) {Z : MarkedSSetOver S}
    (hZ : IsFibered MS T p Z)
    [(sharpMapOver (flatDiagram b) Z : SSet.{u}).KanComplex] [(pulledSections b Z).Quasicategory] :
    (sharpMapOver (flatDiagram b) Z : SSet.{u}) ≅ (equivalenceCore (pulledSections b Z) : SSet.{u}) := by
  let L := (equivalenceCore (pulledSections b Z) : SSet.{u})
  let : L.KanComplex := kanComplex_equivalenceCore _
  let j := (equivalenceCore (pulledSections b Z)).ι
  let η := (equivalenceCoreLiftEquiv _ _).symm (flatSharpToSection b Z)
  have hη : η ≫ j = flatSharpToSection b Z := (equivalenceCoreLiftEquiv _ _).apply_symm_apply _
  let v := (flatSharpToSection_surjective hP b hZ j).choose
  have hv : v ≫ flatSharpToSection b Z = j := (flatSharpToSection_surjective hP b hZ j).choose_spec
  refine ⟨η, v, flatSharpToSection_injective b Z ?_, (cancel_mono j).1 ?_⟩
  · change (η ≫ v) ≫ flatSharpToSection b Z = 𝟙 _ ≫ flatSharpToSection b Z
    rw [Category.assoc, hv, hη, Category.id_comp]
  · rw [Category.assoc, hη, hv, Category.id_comp]

private theorem categoricalFibrations_ihom_map {B E C : SSet.{u}} {q : E ⟶ C}
    (hq : categoricalFibrations q) : categoricalFibrations ((ihom B).map q) := by
  intro U V j hj
  let : Mono j := hj.1
  have hj' : categoricalAnodyneExtensions (B ◁ j) :=
    ⟨inferInstanceAs (Mono ((tensorLeft B).map j)), hj.2.whiskerLeft B⟩
  exact ((ihom.adjunction B).hasLiftingProperty_iff j q).1 (hq _ hj')

/-- Step (c) of HA B.2.4. For shape `Δ[0]` or `Δ[1]`, the sharp mapping test is the
core of the strict section comparison of the given base changes. -/
private theorem good_flat_stdSimplex (hP : IsPattern S MS T K p)
    {X Y : (OverPattern MS).FullSubcategory} (f : X ⟶ Y)
    (hX : IsFibered MS T p X.obj) (hY : IsFibered MS T p Y.obj)
    {n : ℕ} (b : (Δ[n] : SSet.{u}) ⟶ S)
    (h : IsCategoricalEquivalence (baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f.hom)) b)) :
    Good f.hom (flatDiagram b) := by
  let B : SSet.{u} := Δ[n]
  let : InnerFibration X.obj.hom.hom := hX.1.1
  let : InnerFibration Y.obj.hom.hom := hY.1.1
  let qX := pullback.snd X.obj.hom.hom b
  let qY := pullback.snd Y.obj.hom.hom b
  let F := baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f.hom)) b
  have hF : F ≫ qY = qX := baseChangeMap_snd _ _
  let : InnerFibration qX := inferInstance
  let : InnerFibration qY := inferInstance
  let : (pullback X.obj.hom.hom b).Quasicategory := quasicategory_of_innerFibration qX
  let : (pullback Y.obj.hom.hom b).Quasicategory := quasicategory_of_innerFibration qY
  let : (pulledSections b X.obj).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration qX _
  let : (pulledSections b Y.obj).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration qY _
  let : (sharpMapOver (flatDiagram b) X.obj : SSet.{u}).KanComplex :=
    sharpMapping_kan hP (patternFlat hP (Over.mk b)) X hX
  let : (sharpMapOver (flatDiagram b) Y.obj : SSet.{u}).KanComplex :=
    sharpMapping_kan hP (patternFlat hP (Over.mk b)) Y hY
  let g := sectionSpacePostcompose qX qY F hF (𝟙 B)
  have hg : categoricalEquivalences g := by
    have w : (ihom B).map F ≫ (ihom B).map qY = (ihom B).map qX := by
      rw [← Functor.map_comp, hF]
    exact HigherAlgebra.Quasicategory.categoricalEquivalences_baseChangeMap w
      (categoricalFibrations_ihom_map (HigherToposTheory.categoricalFibrations_stdSimplex_of_quasicategory qX))
      (categoricalFibrations_ihom_map (HigherToposTheory.categoricalFibrations_stdSimplex_of_quasicategory qY))
      (((isCategoricalEquivalence_iff_categoricalEquivalences _).1 h).ihom_map B)
      (functionSpaceDiagramPoint (𝟙 B))
  let ex := flatSharpSectionCoreIso hP b hX
  let ey := flatSharpSectionCoreIso hP b hY
  let : (equivalenceCore (pulledSections b X.obj) : SSet.{u}).KanComplex := kanComplex_equivalenceCore _
  let : (equivalenceCore (pulledSections b Y.obj) : SSet.{u}).KanComplex := kanComplex_equivalenceCore _
  have hw : sharpMapOverPostcomp (flatDiagram b) f.hom ≫ ey.hom = ex.hom ≫ equivalenceCoreMap g := by
    apply (cancel_mono (equivalenceCore (pulledSections b Y.obj)).ι).1
    rw [Category.assoc, Category.assoc, equivalenceCoreMap_ι, ← Category.assoc ex.hom]
    have hx : ex.hom ≫ (equivalenceCore (pulledSections b X.obj)).ι = flatSharpToSection b X.obj :=
      (equivalenceCoreLiftEquiv _ _).apply_symm_apply _
    have hy : ey.hom ≫ (equivalenceCore (pulledSections b Y.obj)).ι = flatSharpToSection b Y.obj :=
      (equivalenceCoreLiftEquiv _ _).apply_symm_apply _
    rw [hx, hy]
    exact flatSharpToSection_naturality b f.hom
  exact hasSimplicialHomotopyInverse_of_iso_square (equivalenceCoreMap g) _ ex.inv ey.inv
    (by rw [Iso.comp_inv_eq, Category.assoc, hw, Iso.inv_hom_id_assoc])
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hg)

private theorem good_flat_comp_iso (hP : IsPattern S MS T K p)
    {X Y : (OverPattern MS).FullSubcategory} (f : X ⟶ Y)
    (hX : IsFibered MS T p X.obj) (hY : IsFibered MS T p Y.obj)
    {U V : SSet.{u}} (e : U ≅ V) (b : V ⟶ S) :
    Good f.hom (flatDiagram b) ↔ Good f.hom (flatDiagram (e.hom ≫ b)) := by
  let i : flatDiagram (e.hom ≫ b) ≅ flatDiagram b :=
    (flatOver S).mapIso (Over.isoMk e rfl)
  let restriction (Z : MarkedSSetOver S) :
      (sharpMapOver (flatDiagram b) Z : SSet.{u}) ≅
        (sharpMapOver (flatDiagram (e.hom ≫ b)) Z : SSet.{u}) :=
    ⟨sharpMapOverPrecomp i.hom Z, sharpMapOverPrecomp i.inv Z,
      by rw [← precomp_comp, i.inv_hom_id, precomp_id],
      by rw [← precomp_comp, i.hom_inv_id, precomp_id]⟩
  let x := restriction X.obj
  let y := restriction Y.obj
  let : IsIso x.hom := x.isIso_hom
  let : IsIso y.hom := y.isIso_hom
  let : IsIso x.inv := x.isIso_inv
  let : IsIso y.inv := y.isIso_inv
  let : (sharpMapOver (flatDiagram b) X.obj : SSet.{u}).KanComplex :=
    sharpMapping_kan hP (patternFlat hP (Over.mk b)) X hX
  let : (sharpMapOver (flatDiagram b) Y.obj : SSet.{u}).KanComplex :=
    sharpMapping_kan hP (patternFlat hP (Over.mk b)) Y hY
  let : (sharpMapOver (flatDiagram (e.hom ≫ b)) X.obj : SSet.{u}).KanComplex :=
    sharpMapping_kan hP (patternFlat hP (Over.mk (e.hom ≫ b))) X hX
  let : (sharpMapOver (flatDiagram (e.hom ≫ b)) Y.obj : SSet.{u}).KanComplex :=
    sharpMapping_kan hP (patternFlat hP (Over.mk (e.hom ≫ b))) Y hY
  exact ⟨hasSimplicialHomotopyInverse_of_iso_square _ _ x.hom y.hom
    (sharpPrecomp_postcomp i.hom f.hom).symm,
    hasSimplicialHomotopyInverse_of_iso_square _ _ x.inv y.inv
      (sharpPrecomp_postcomp i.inv f.hom).symm⟩

/-- Step (d) of HA B.2.4. The finite spine is the necklace with unit beads.
Each pushout joins its first edge to the remaining spine at their common vertex. -/
private theorem good_flat_spine (hP : IsPattern S MS T K p)
    {X Y : (OverPattern MS).FullSubcategory} (f : X ⟶ Y)
    (hX : IsFibered MS T p X.obj) (hY : IsFibered MS T p Y.obj)
    (h₀ : ∀ b : (Δ[0] : SSet.{u}) ⟶ S, Good f.hom (flatDiagram b))
    (h₁ : ∀ b : (Δ[1] : SSet.{u}) ⟶ S, Good f.hom (flatDiagram b)) (n : ℕ) :
    ∀ b : (necklaceSubcomplex.{u} (List.replicate n 1) : SSet.{u}) ⟶ S,
      Good f.hom (flatDiagram b) := by
  induction n with
  | zero =>
    rw [List.replicate_zero, HigherToposTheory.necklaceSubcomplex_nil]
    intro b
    exact (good_flat_comp_iso hP f hX hY (Subcomplex.topIso _).symm b).2 (h₀ _)
  | succ n ih =>
    rw [List.replicate_succ]
    intro b
    let L := List.replicate n 1
    let sq := HigherToposTheory.isPushout_necklaceSubcomplex_cons.{u} 1 L
    let : Mono (necklaceHead.{u} 1 L ≫ (necklaceSubcomplex (1 :: L)).ι) := by
      rw [HigherToposTheory.necklaceHead_ι]
      exact HigherToposTheory.mono_stdSimplex_map_subinterval 0 1 (1 + L.sum) (by omega)
    let : Mono (necklaceHead.{u} 1 L) :=
      mono_of_mono_fac (rfl : necklaceHead.{u} 1 L ≫ (necklaceSubcomplex (1 :: L)).ι = _)
    let : Mono (SSet.const (HigherToposTheory.necklaceSubcomplexSrc.{u} L) :
        (Δ[0] : SSet.{u}) ⟶ _) := stdSimplex.isTerminalObj₀.mono_from _
    exact good_flat_of_pushout hP f hX hY sq b (h₀ _) (h₁ _) (ih _)

end SimplexGoodness

section Closure

open HigherAlgebra (patternAnodyne patternAnodyneGenerators patternAnodyneGenerators_iff
  stdSimplexInitialEdge_eq)
open HigherToposTheory (necklaceSubcomplex overTest weakSaturation weakSaturation_le)
open MorphismProperty Opposite
open KanHomotopyCategory (classOf classOf_comp isIso_classOf_iff_hasSimplicialHomotopyInverse)

/-- Step (e) of HA B.2.4. Restriction along a pattern equivalence induces the
vertical homotopy equivalences in the goodness square. -/
private theorem good_iff_of_patternEquivalence (hP : IsPattern S MS T K p)
    {X Y U V : (OverPattern MS).FullSubcategory} (f : X ⟶ Y)
    (hX : IsFibered MS T p X.obj) (hY : IsFibered MS T p Y.obj) (i : U ⟶ V)
    (hi : ∀ Z : (OverPattern MS).FullSubcategory, IsFibered MS T p Z.obj →
      HasSimplicialHomotopyInverse (sharpMapOverPrecomp i.hom Z.obj)) :
    Good f.hom U.obj ↔ Good f.hom V.obj := by
  let UX : KanHomotopyCategory.{u} := ⟨_, sharpMapping_kan hP U X hX⟩
  let UY : KanHomotopyCategory.{u} := ⟨_, sharpMapping_kan hP U Y hY⟩
  let VX : KanHomotopyCategory.{u} := ⟨_, sharpMapping_kan hP V X hX⟩
  let VY : KanHomotopyCategory.{u} := ⟨_, sharpMapping_kan hP V Y hY⟩
  let k := sharpMapOverPostcomp U.obj f.hom
  let l := sharpMapOverPostcomp V.obj f.hom
  let a := sharpMapOverPrecomp i.hom X.obj
  let b := sharpMapOverPrecomp i.hom Y.obj
  let k' := classOf (X := UX) (Y := UY) k
  let l' := classOf (X := VX) (Y := VY) l
  let a' := classOf (X := VX) (Y := UX) a
  let b' := classOf (X := VY) (Y := UY) b
  have w : a' ≫ k' = l' ≫ b' := by
    have hw := congrArg (classOf (X := VX) (Y := UY)) (sharpPrecomp_postcomp i.hom f.hom)
    rw [classOf_comp (Y := UX), classOf_comp (Y := VY)] at hw
    exact hw
  let : IsIso a' := (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := VX) (Y := UX) a).2 (hi X hX)
  let : IsIso b' := (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := VY) (Y := UY) b).2 (hi Y hY)
  constructor
  · intro hk
    let : IsIso k' := (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := UX) (Y := UY) k).2 hk
    let : IsIso (l' ≫ b') := by rw [← w]; infer_instance
    exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := VX) (Y := VY) l).1
      (IsIso.of_isIso_comp_right l' b')
  · intro hl
    let : IsIso l' := (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := VX) (Y := VY) l).2 hl
    let : IsIso (a' ≫ k') := by rw [w]; infer_instance
    exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := UX) (Y := UY) k).1
      (IsIso.of_isIso_comp_left a' k')

private abbrev patternFlatFunctor (hM : ∀ s, SSet.const s ∈ MS) :
    Over S ⥤ (OverPattern MS).FullSubcategory :=
  (OverPattern MS).lift (flatOver S) (fun W ↦ (HigherAlgebra.MarkedOver.flat hM W.hom).property)

private noncomputable def patternFlatAdjunction (hM : ∀ s, SSet.const s ∈ MS) :
    patternFlatFunctor hM ⊣ (OverPattern MS).ι ⋙ forgetOver S :=
  (flatOverAdjunction S).restrictFullyFaithful (.id _) (OverPattern MS).fullyFaithfulι
    (Functor.leftUnitor _ ≪≫ ((OverPattern MS).liftCompιIso _ _).symm)
    (Functor.rightUnitor _).symm

private theorem patternAnodyne_flat_of_innerAnodyne (hM : ∀ s, SSet.const s ∈ MS)
    {U V : SSet.{u}} (i : U ⟶ V) (hi : innerAnodyneExtensions i) (b : V ⟶ S) :
    patternAnodyne MS T p ((patternFlatFunctor hM).map
      (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b)) := by
  let : (patternFlatFunctor hM).IsLeftAdjoint := (patternFlatAdjunction hM).isLeftAdjoint
  have hSat : HigherToposTheory.IsWeaklySaturated.{u} (patternAnodyne MS T p) := inferInstance
  let : HigherToposTheory.IsWeaklySaturated.{u}
      (overTest S (patternFlatFunctor hM) (patternAnodyne MS T p)) :=
    @HigherToposTheory.isWeaklySaturated_overTest SSet.{u} inferInstance
      (OverPattern MS).FullSubcategory inferInstance inferInstance inferInstance
      S (patternFlatFunctor hM) inferInstance inferInstance (patternAnodyne MS T p) hSat
  rw [HigherToposTheory.innerAnodyneExtensions_eq_weakSaturation] at hi
  have hGen : innerHornInclusions.{u} ≤
      overTest S (patternFlatFunctor hM) (patternAnodyne MS T p) := by
    intro B C j hj
    rw [innerHornInclusions_eq_iSup, MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨k, hk₀, hkn⟩⟩ := hj
    intro c
    apply HigherAlgebra.patternAnodyneGenerators_le
    apply (patternAnodyneGenerators_iff _).2
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨n + 2, k, c, hk₀, hkn, rfl⟩)))))
  exact (weakSaturation_le hGen i hi) b

/-- Step (f) of HA B.2.4. B.2.2 identifies restriction along the pattern-anodyne
flat spine as a pattern equivalence. -/
private theorem good_flat_allStdSimplex (hP : IsPattern S MS T K p)
    (hM : ∀ s, SSet.const s ∈ MS)
    {X Y : (OverPattern MS).FullSubcategory} (f : X ⟶ Y)
    (hX : IsFibered MS T p X.obj) (hY : IsFibered MS T p Y.obj)
    (h₀ : ∀ b : (Δ[0] : SSet.{u}) ⟶ S, Good f.hom (flatDiagram b))
    (h₁ : ∀ b : (Δ[1] : SSet.{u}) ⟶ S, Good f.hom (flatDiagram b)) (n : ℕ) :
    ∀ b : (Δ[n] : SSet.{u}) ⟶ S, Good f.hom (flatDiagram b) := by
  have h (b : (Δ[(List.replicate n 1).sum] : SSet.{u}) ⟶ S) : Good f.hom (flatDiagram b) := by
    let L := List.replicate n 1
    let i := (necklaceSubcomplex.{u} L).ι
    let F := patternFlatFunctor hM
    let j := F.map (Over.homMk i rfl : Over.mk (i ≫ b) ⟶ Over.mk b)
    have hj := patternAnodyne_flat_of_innerAnodyne (T := T) (p := p) hM i
      (HigherToposTheory.innerAnodyneExtensions_necklaceSubcomplex_ι L) b
    have he := patternAnodyneIsEquivalence S MS T A K p hP (patternAnodyneGenerators MS T p)
      (fun {_ _} a ↦ (patternAnodyneGenerators_iff a).trans <|
        or_congr .rfl <| or_congr .rfl <| or_congr .rfl <| or_congr .rfl <|
          or_congr (exists_congr fun k ↦ by rw [stdSimplexInitialEdge_eq]; rfl) .rfl)
      _ _ j hj
    exact (good_iff_of_patternEquivalence hP f hX hY j he).1 (good_flat_spine hP f hX hY h₀ h₁ n _)
  rw [List.sum_replicate, nsmul_eq_mul, mul_one] at h
  exact h

private noncomputable def sharpPostcompComparison {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    {J : Type v} [Category.{v'} J] (F : J ⥤ MarkedSSetOver S) :
    F.op ⋙ sharpMapOverPrecompFunctor X ⟶ F.op ⋙ sharpMapOverPrecompFunctor Y where
  app j := sharpMapOverPostcomp (F.obj j.unop) f
  naturality j k a := by
    change sharpMapOverPrecomp (F.map a.unop) X ≫ sharpMapOverPostcomp (F.obj k.unop) f =
      sharpMapOverPostcomp (F.obj j.unop) f ≫ sharpMapOverPrecomp (F.map a.unop) Y
    exact sharpPrecomp_postcomp (F.map a.unop) f

/-- Step (g) of HA B.2.4. The sharp tests of a marked coproduct are actual products
of the sharp tests of its summands. -/
private theorem good_of_markedCoproduct {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    {J : Type u} {F : Discrete J ⥤ MarkedSSetOver S} {c : Cocone F} (hc : IsColimit c)
    (h : ∀ j, Good f (F.obj j)) : Good f c.pt :=
  HigherToposTheory.hasSimplicialHomotopyInverse_of_isLimit_of_isDiscrete
    (sharpPostcompComparison f F)
    (isLimit_sharpMapOverFunctor_of_isColimit X hc)
    (isLimit_sharpMapOverFunctor_of_isColimit Y hc)
    (sharpMapOverPostcomp c.pt f)
    (fun j ↦ (sharpPrecomp_postcomp (c.ι.app j.unop) f).symm) (fun j ↦ h j.unop)

private noncomputable abbrev flatCocone {J : Type v} [Category.{v'} J]
    {F : J ⥤ SSet.{u}} (c : Cocone F) (b : c.pt ⟶ S) :=
  (flatOver S).mapCocone (Over.liftCocone c b)

private noncomputable def flatCocone_isColimit {J : Type v} [Category.{v'} J]
    {F : J ⥤ SSet.{u}} {c : Cocone F} (b : c.pt ⟶ S) (hc : IsColimit c) :
    IsColimit (flatCocone c b) := by
  let : (flatOver S).IsLeftAdjoint := (flatOverAdjunction S).isLeftAdjoint
  exact isColimitOfPreserves (flatOver S) (Over.isColimitLiftCocone c b hc)

private theorem good_flat_of_discreteColimit {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    {J : Type u} {F : Discrete J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) (b : c.pt ⟶ S)
    (h : ∀ j, Good f (flatDiagram (c.ι.app j ≫ b))) : Good f (flatDiagram b) := by
  refine good_of_markedCoproduct (c := flatCocone c b) f (flatCocone_isColimit b hc) ?_
  intro j
  exact h j

end Closure

section Skeleta

open Opposite
open SSet.relativeCellComplexOfMono (Cell sigmaBoundary sigmaStdSimplex)

/-- Step (h) of HA B.2.4. Attach the top-dimensional nondegenerate simplices
to the preceding skeleton in the actual skeletal pushout. -/
private theorem good_flat_finiteDim (hP : IsPattern S MS T K p)
    {X Y : (OverPattern MS).FullSubcategory} (f : X ⟶ Y)
    (hX : IsFibered MS T p X.obj) (hY : IsFibered MS T p Y.obj)
    (hStd : ∀ n (b : (Δ[n] : SSet.{u}) ⟶ S), Good f.hom (flatDiagram b)) (n : ℕ) :
    ∀ {B : SSet.{u}}, B.HasDimensionLT n → ∀ b : B ⟶ S, Good f.hom (flatDiagram b) := by
  induction n with
  | zero =>
    intro B hB b
    let F : PEmpty.{u + 1} → SSet.{u} := fun j ↦ j.elim
    let c : Cofan F := Cofan.mk B (fun j ↦ j.elim)
    have hInit := SSet.isInitialOfNotNonempty ((SSet.notNonempty_iff_hasDimensionLT_zero B).2 hB)
    have hc : IsColimit c := Cofan.IsColimit.mk c (fun d ↦ hInit.to d.pt)
      (fun _ j ↦ j.elim) (fun d m _ ↦ hInit.hom_ext m (hInit.to d.pt))
    exact good_flat_of_discreteColimit f.hom hc b (fun j ↦ j.as.elim)
  | succ n ih =>
    intro B hB b
    let i : ((⊥ : B.Subcomplex) : SSet.{u}) ⟶ B := Subcomplex.ι ⊥
    let : B.HasDimensionLT (n + 1) := hB
    have ht : skeletonOfMono i (n + 1) = ⊤ := by
      rw [Subcomplex.eq_top_iff_of_hasDimensionLT _ (n + 1)]
      intro d hd
      rw [skeletonOfMono_obj_eq_top i hd]
      exact le_top
    let e : (skeletonOfMono i (n + 1) : SSet.{u}) ≅ B :=
      Subcomplex.eqToIso ht ≪≫ Subcomplex.topIso B
    let b' := e.hom ≫ b
    let l := SSet.relativeCellComplexOfMono.l i n
    let r := SSet.relativeCellComplexOfMono.r i n
    let t := SSet.relativeCellComplexOfMono.t i n
    let a := SSet.relativeCellComplexOfMono.b i n
    let : Mono l := inferInstanceAs
      (Mono (Limits.Sigma.map (fun _ : Cell i n ↦ (∂Δ[n]).ι)))
    let : Mono r := inferInstanceAs (Mono (Subcomplex.homOfLE _))
    have hDim : (sigmaBoundary i n).HasDimensionLT n :=
      hasDimensionLT_of_isColimit
        (coproductIsCoproduct (fun _ : Cell i n ↦ (∂Δ[n] : SSet.{u})))
        (fun _ ↦ inferInstanceAs ((∂Δ[n] : SSet.{u}).HasDimensionLT n))
    have hU : Good f.hom (flatDiagram (t ≫ r ≫ b')) := ih hDim _
    have hV : Good f.hom (flatDiagram (r ≫ b')) :=
      ih (HigherToposTheory.hasDimensionLT_skeletonOfMono_bot B n) _
    have hW : Good f.hom (flatDiagram (a ≫ b')) := good_flat_of_discreteColimit f.hom
      (coproductIsCoproduct (fun _ : Cell i n ↦ (Δ[n] : SSet.{u}))) _ (fun _ ↦ hStd n _)
    have hTop : Good f.hom (flatDiagram b') :=
      good_flat_of_pushout hP f hX hY (SSet.relativeCellComplexOfMono.isPushout i n) b' hU hV hW
    exact (good_flat_comp_iso hP f hX hY e b).2 hTop

/-- Step (i) of HA B.2.4. The sharp mapping spaces of the colimit are the
strict limits of the actual restriction towers, whose transitions are Kan fibrations. -/
private theorem good_flat_of_sequence (hP : IsPattern S MS T K p)
    {X Y : (OverPattern MS).FullSubcategory} (f : X ⟶ Y)
    (hX : IsFibered MS T p X.obj) (hY : IsFibered MS T p Y.obj)
    {F : ℕ ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) (b : c.pt ⟶ S)
    (hMono : ∀ n : ℕ, Mono (F.map (homOfLE (Nat.le_add_right n 1))))
    (h : ∀ n, Good f.hom (flatDiagram (c.ι.app n ≫ b))) :
    Good f.hom (flatDiagram b) := by
  let D := Over.lift F (c.ι ≫ (Functor.const ℕ).map b)
  let G := D ⋙ flatOver S
  let α := sharpPostcompComparison f.hom G
  let Q (n : ℕ) := patternFlat hP (D.obj n)
  have hKan (Z : (OverPattern MS).FullSubcategory) (hZ : IsFibered MS T p Z.obj) (n : ℕ) :
      (sharpMapOver (G.obj n) Z.obj : SSet.{u}).KanComplex := sharpMapping_kan hP (Q n) Z hZ
  have hFib (Z : (OverPattern MS).FullSubcategory) (hZ : IsFibered MS T p Z.obj) (n : ℕ) :
      Fibration (sharpMapOverPrecomp (G.map (homOfLE (Nat.le_add_right n 1))) Z.obj) := by
    let i : Q n ⟶ Q (n + 1) := ObjectProperty.homMk (G.map (homOfLE (Nat.le_add_right n 1)))
    have hi : Mono i.hom.left.hom := hMono n
    exact (sharpMapping_restriction hP i hi Z hZ).1
  have hα : HasSimplicialHomotopyInverse (limMap α) :=
    hasSimplicialHomotopyInverse_limMap_of_kanTowers α
      (hKan X hX) (hKan Y hY) (hFib X hX) (hFib Y hY) h
  let cx := (sharpMapOverPrecompFunctor X.obj).mapCone (flatCocone c b).op
  let cy := (sharpMapOverPrecompFunctor Y.obj).mapCone (flatCocone c b).op
  let : cx.pt.KanComplex :=
    sharpMapping_kan hP (patternFlat hP (Over.mk b)) X hX
  let : cy.pt.KanComplex :=
    sharpMapping_kan hP (patternFlat hP (Over.mk b)) Y hY
  have hx : IsLimit cx := isLimit_sharpMapOverFunctor_of_isColimit X.obj (flatCocone_isColimit b hc)
  have hy : IsLimit cy := isLimit_sharpMapOverFunctor_of_isColimit Y.obj (flatCocone_isColimit b hc)
  exact HigherToposTheory.hasSimplicialHomotopyInverse_of_coneCompare (c := cx) (d := cy) hx hy α
    (sharpMapOverPostcomp (flatDiagram b) f.hom)
    (fun j ↦ (sharpPrecomp_postcomp ((flatCocone c b).ι.app j.unop) f.hom).symm) hα

/-- Step (j) of HA B.2.4. The skeleton sequence exhausts the simplicial set.
Here stage `n` contains the simplices of dimension strictly less than `n`. -/
private theorem good_flat_of_allStdSimplex (hP : IsPattern S MS T K p)
    {X Y : (OverPattern MS).FullSubcategory} (f : X ⟶ Y)
    (hX : IsFibered MS T p X.obj) (hY : IsFibered MS T p Y.obj)
    (hStd : ∀ n (b : (Δ[n] : SSet.{u}) ⟶ S), Good f.hom (flatDiagram b))
    {B : SSet.{u}} (b : B ⟶ S) : Good f.hom (flatDiagram b) := by
  let C := SSet.relativeCellComplex B
  have hc : IsColimit (Cocone.mk B C.incl) := C.isColimit
  refine good_flat_of_sequence hP f hX hY hc b ?_ ?_
  · intro n
    change Mono (SSet.relativeCellComplexOfMono.r (Subcomplex.ι (⊥ : B.Subcomplex)) n)
    unfold SSet.relativeCellComplexOfMono.r
    infer_instance
  · intro n
    exact good_flat_finiteDim hP f hX hY hStd n
      (HigherToposTheory.hasDimensionLT_skeletonOfMono_bot B n) _

private theorem good_of_edgeTest (hP : IsPattern S MS T K p) (hM : ∀ s, SSet.const s ∈ MS)
    {X Y : (OverPattern MS).FullSubcategory} (f : X ⟶ Y)
    (hX : IsFibered MS T p X.obj) (hY : IsFibered MS T p Y.obj)
    (hEdge : ∀ e : (Δ[1] : SSet.{u}) ⟶ S,
      IsCategoricalEquivalence (baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f.hom)) e))
    (W : (OverPattern MS).FullSubcategory) : Good f.hom W.obj := by
  have h₁ (b : (Δ[1] : SSet.{u}) ⟶ S) : Good f.hom (flatDiagram b) :=
    good_flat_stdSimplex hP f hX hY b (hEdge b)
  have h₀ (b : (Δ[0] : SSet.{u}) ⟶ S) : Good f.hom (flatDiagram b) := by
    have hb : b = SSet.const (SSet.yonedaEquiv b) :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
    rw [hb]
    exact good_flat_stdSimplex hP f hX hY _ (categoricalEquivalence_vertex_of_edge f.hom hEdge _)
  exact good_of_good_flat hP f hX hY hEdge W
    (good_flat_of_allStdSimplex hP f hX hY (good_flat_allStdSimplex hP hM f hX hY h₀ h₁) W.obj.hom.hom)

/-- Evaluate the two postcomposition tests on the fibered objects themselves.
One inverse on sharp mapping spaces gives the right homotopy, and the other
test reflects the left homotopy. -/
private theorem markedInverse_of_good {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    [(sharpMapOver X X : SSet.{u}).KanComplex] (hX : Good f X) (hY : Good f Y) :
    ∃ g : Y ⟶ X, markedHomotopic (f ≫ g) (𝟙 X) ∧ markedHomotopic (g ≫ f) (𝟙 Y) := by
  obtain ⟨a, _, ⟨H⟩⟩ := hY
  obtain ⟨g, hg⟩ := sharpVertex_surjective Y X (sharpVertex (𝟙 Y) ≫ a)
  have hRight : Nonempty (SSet.Homotopy (sharpVertex (g ≫ f)) (sharpVertex (𝟙 Y))) := by
    have hh := whiskerHomotopy (sharpVertex (𝟙 Y)) (𝟙 _) H
    exact ⟨by
      simpa only [Category.comp_id, ← Category.assoc, ← hg, sharpVertex_postcomp] using hh⟩
  refine ⟨g, markedHomotopic_iff.2 ?_, markedHomotopic_iff.2 hRight⟩
  apply homotopic_of_postcomp_homotopyEquivalence (sharpMapOverPostcomp X f) hX
  obtain ⟨h⟩ := hRight
  have hh := whiskerHomotopy (𝟙 _) (sharpMapOverPrecomp f Y) h
  simpa only [Category.id_comp, sharpVertex_precomp, sharpVertex_postcomp,
    Category.assoc, Category.comp_id] using (show Nonempty _ from ⟨hh⟩)

end Skeleta

end GoodObjects

/-- Higher Algebra B.2.4. For fibered objects, the pattern equivalence test agrees
with the marked homotopy inverse test and the categorical equivalence test on each
edge. When the base has the maximal marking, the strict vertex fibers suffice. -/
public theorem patternEquivalenceHomotopyInverse :
    HASpec.PatternEquivalenceHomotopyInverse.{u, w} := by
  unfold HASpec.PatternEquivalenceHomotopyInverse
  dsimp only
  intro S MS T A K p hP X Y f hX hY
  have hInv := patternEquivalence_iff_markedInverse f hP hX hY
  have hEdge :
      (∀ Z : (OverPattern MS).FullSubcategory, IsFibered MS T p Z.obj →
        HasSimplicialHomotopyInverse (sharpMapOverPrecomp f.hom Z.obj)) ↔
      ∀ e : (Δ[1] : SSet.{u}) ⟶ S, HigherToposTheory.SimplicialMap.IsCategoricalEquivalence
        (HigherToposTheory.baseChangeMap (congrArg MarkedSSet.Hom.hom (Over.w f.hom)) e) := by
    constructor
    · intro h e
      obtain ⟨g, h₀, h₁⟩ := hInv.1 h
      exact categoricalEquivalence_baseChange_of_markedInverse hP hX hY f.hom g.hom h₀ h₁ e
    · intro h
      let : (sharpMapOver X.obj X.obj : SSet.{u}).KanComplex := sharpMapping_kan hP X X hX
      have hGood := good_of_edgeTest hP (HigherAlgebra.IsCategoricalPattern.const_mem hP) f hX hY h
      obtain ⟨g, h₀, h₁⟩ := markedInverse_of_good f.hom (hGood X) (hGood Y)
      exact hInv.2 ⟨ObjectProperty.homMk g, h₀, h₁⟩
  exact ⟨hInv, hEdge, fun hAll ↦ hEdge.trans
    ⟨categoricalEquivalence_vertex_of_edge f.hom,
      fun h s ↦ categoricalEquivalence_edge_of_vertex f.hom hX hY hAll h s⟩⟩

end HABook
