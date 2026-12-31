module

public import HASpec.Ch03.S02.S02.I009
import HigherAlgebra.Limits.ProductDiagrams
import HigherAlgebra.Quasicategory.FunctorRelativeLimits
import all HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.RelativeLimitPrism
import HigherToposTheory.Chapter2.FullSubcategoryBoundarySections
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundary
import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import HigherToposTheory.Chapter5.HomotopicCones
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import all LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Relative limits in functor categories

For HA 3.2.2.9 we implement the right Kan extension step directly by
lifting against boundaries. The family of compatible cones has a full
subcomplex on the relative limits. Its projection is surjective on
vertices by hypothesis. For a positive-dimensional simplex the last
vertex is already on the boundary, so the relative limit there fills
the cone prism. This works for arbitrary simplicial sets.

The extension property gives existence and, applied to two endpoints,
uniqueness up to equivalence. The pointwise implication uses the same
prism calculation on a joined boundary. For the converse apply HTT
4.3.1.5(3) on opposites after evaluating the equivalence.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceLeft_uncurry)
open HigherToposTheory (simplicialLeftCone simplicialLeftConeDiagram fullSubcategory
  range_le_fullSubcategory_of_vertices mem_fullSubcategory_obj_zero trivialKanFibrations
  trivialKanFibrations_fullSubcategoryProjection evalAtVertex)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram boundaryFamilyComparison)
open HigherAlgebra.SimplicialSet.JoinPrism
open HigherAlgebra.Limits (transpose comp_transpose transpose_evalAtVertex)
open HigherToposTheory (functorSimplicialSet_quasicategory AreHomotopic oppositeLimitConeDiagram simplicialLeftConeOpIso
  isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq areHomotopic_iff_functionSpaceIsoClass_eq)
open HigherAlgebra.Quasicategory (innerFibration_op isRelativeLimitDiagram_iff_op)
open scoped Simplicial

universe u

namespace HABook
noncomputable section

variable {C D E K A : SSet.{u}}

-- Families of compatible pointwise limit cones extend along all monomorphisms.
set_option backward.isDefEq.respectTransparency false in
private theorem extendLimits (p : C ⟶ D) [InnerFibration p]
    (j : A ⟶ E) [Mono j] (f : K ⊗ E ⟶ C) (b : simplicialLeftCone K ⊗ E ⟶ D)
    (h : f ≫ p = (simplicialLeftConeDiagram.app K ▷ E) ≫ b)
    (h₀ : ∀ e : E _⦋0⦌, ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = lift (𝟙 K) (SSet.const e) ≫ f ∧
      c ≫ p = lift (𝟙 (simplicialLeftCone K)) (SSet.const e) ≫ b ∧ IsRelativeLimitDiagram p c)
    (a : simplicialLeftCone K ⊗ A ⟶ C)
    (ha : simplicialLeftConeDiagram.app K ▷ A ≫ a = K ◁ j ≫ f)
    (hb : a ≫ p = simplicialLeftCone K ◁ j ≫ b)
    (hl : ∀ v : A _⦋0⦌, IsRelativeLimitDiagram p
      (lift (𝟙 (simplicialLeftCone K)) (SSet.const v) ≫ a)) :
    ∃ g : simplicialLeftCone K ⊗ E ⟶ C, simplicialLeftConeDiagram.app K ▷ E ≫ g = f ∧
      g ≫ p = b ∧ (∀ e : E _⦋0⦌, IsRelativeLimitDiagram p
        (lift (𝟙 (simplicialLeftCone K)) (SSet.const e) ≫ g)) ∧ simplicialLeftCone K ◁ j ≫ g = a := by
  let L := simplicialLeftCone K
  let i : K ⟶ L := simplicialLeftConeDiagram.app K
  let Q := boundaryFamilyComparison i p
  have hab : curry f ≫ (ihom K).map p = curry b ≫ (pre i).app D := by
    rw [← curry_natural_right, curry_pre_app]
    exact congrArg curry h
  let z : E ⟶ Q.pt := Q.isPullback.lift (curry f) (curry b) hab
  have z₁ : z ≫ Q.fst = curry f := Q.isPullback.lift_fst _ _ _
  have z₂ : z ≫ Q.snd = curry b := Q.isPullback.lift_snd _ _ _
  have π₁ : Q.π ≫ Q.fst = (pre i).app C := Q.π_fst
  have π₂ : Q.π ≫ Q.snd = (ihom L).map p := Q.π_snd
  let T := pullback Q.π z
  let q : T ⟶ (ihom L).obj C := pullback.fst Q.π z
  let r : T ⟶ E := pullback.snd Q.π z
  let P : ObjectProperty T.HomotopyCategory := fun x =>
    IsRelativeLimitDiagram p (sliceLeft (uncurry q) (HomotopyCategory.objEquiv x))
  let F := fullSubcategory T P
  -- The coordinates of a family in T are exactly its two compatibility equations.
  have pack {B : SSet.{u}} (d : B ⟶ E) (g : L ⊗ B ⟶ C)
      (h₁ : i ▷ B ≫ g = K ◁ d ≫ f) (h₂ : g ≫ p = L ◁ d ≫ b) :
      ∃ s : B ⟶ T, s ≫ r = d ∧ uncurry (s ≫ q) = g := by
    have w : curry g ≫ Q.π = d ≫ z := by
      apply Q.isPullback.hom_ext
      · rw [Category.assoc, π₁, Category.assoc, z₁, curry_pre_app, h₁, curry_natural_left]
      · rw [Category.assoc, π₂, Category.assoc, z₂, ← curry_natural_right, h₂, curry_natural_left]
    refine ⟨pullback.lift (curry g) d w, pullback.lift_snd _ _ _, ?_⟩
    rw [show pullback.lift (curry g) d w ≫ q = curry g from pullback.lift_fst _ _ _, uncurry_curry]
  have unpack {B : SSet.{u}} (s : B ⟶ T) :
      i ▷ B ≫ uncurry (s ≫ q) = K ◁ (s ≫ r) ≫ f ∧
      uncurry (s ≫ q) ≫ p = L ◁ (s ≫ r) ≫ b := by
    have w : (s ≫ q) ≫ Q.π = (s ≫ r) ≫ z := by
      rw [Category.assoc, show q ≫ Q.π = r ≫ z from pullback.condition, Category.assoc]
    constructor
    · rw [← uncurry_pre_app, ← π₁, ← Category.assoc, w, Category.assoc, z₁,
        uncurry_natural_left, uncurry_curry]
    · rw [← uncurry_natural_right, ← π₂, ← Category.assoc, w, Category.assoc, z₂,
        uncurry_natural_left, uncurry_curry]
  have vertex {B : SSet.{u}} (s : B ⟶ T) (x : B _⦋0⦌) :
      P (HomotopyCategory.mk (s.app (op ⦋0⦌) x)) ↔
        IsRelativeLimitDiagram p (sliceLeft (uncurry (s ≫ q)) x) := by
    change IsRelativeLimitDiagram p (sliceLeft (uncurry q) _) ↔ _
    rw [sliceLeft_uncurry, sliceLeft_uncurry]
    rfl
  have tr : trivialKanFibrations (F.ι ≫ r) := by
    apply trivialKanFibrations_fullSubcategoryProjection r P
    · intro e
      obtain ⟨c, hc, hp, hlc⟩ := h₀ e
      let Z := (Δ[0] : SSet.{u})
      have proj (X : SSet.{u}) :
          X ◁ (SSet.const e : Z ⟶ E) = fst X Z ≫ lift (𝟙 X) (SSet.const e) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      obtain ⟨s, hs, ht⟩ := pack (SSet.const e : Z ⟶ E) (fst L Z ≫ c)
        (by rw [whiskerRight_fst_assoc, hc, proj, Category.assoc])
        (by rw [Category.assoc, hp, proj, Category.assoc])
      let x : Z _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
      have hP := (vertex s x).mpr (by rw [ht, sliceLeft, ← Category.assoc, lift_fst, Category.id_comp]; exact hlc)
      refine ⟨⟨_, (mem_fullSubcategory_obj_zero P _).mpr hP⟩, ?_⟩
      change (s ≫ r).app (op ⦋0⦌) x = e
      rw [hs]
      exact SSet.yonedaEquiv_const e
    · intro n t d sq
      let u := t ≫ F.ι
      have w : u ≫ r = (boundary (n+1)).ι ≫ d := sq.w
      obtain ⟨h₁, h₂⟩ := unpack u
      rw [w, whiskerLeft_comp, Category.assoc] at h₁ h₂
      have last := (vertex u (boundaryLast (Nat.succ_pos n))).mp
        ((mem_fullSubcategory_obj_zero P _).mp (t.app _ _).property)
      have hg : (K ◁ d ≫ f) ≫ p = i ▷ Δ[n+1] ≫ L ◁ d ≫ b := by
        rw [Category.assoc, h]
        exact whisker_exchange_assoc i d b
      obtain ⟨l, hbase, hbd, hrest⟩ :=
        fill_cone K (n+1) (Nat.succ_pos n) p _ _ _ h₂ hg h₁ last
      obtain ⟨s, hs, ht⟩ := pack d l hrest hbase
      refine CommSq.HasLift.mk' ⟨s, ?_, hs⟩
      apply pullback.hom_ext
      · change _ ≫ s ≫ q = u ≫ q
        apply uncurry_injective
        rw [uncurry_natural_left, ht]
        exact hbd
      · exact (Category.assoc _ s r).trans ((congrArg (_ ≫ ·) hs).trans w.symm)
  obtain ⟨s, hs, ht⟩ := pack j a ha hb
  have hr : Subcomplex.range s ≤ F := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    exact (vertex s v).mpr (by rw [ht]; exact hl v)
  let t := Subcomplex.lift s hr
  have H : HasLiftingProperty j (F.ι ≫ r) := by
    rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at tr
    exact tr j (by infer_instance)
  have sq : CommSq t j (F.ι ≫ r) (𝟙 E) :=
    ⟨by rw [← Category.assoc, show t ≫ F.ι = s from Subcomplex.lift_ι _ _, hs, Category.comp_id]⟩
  let l := sq.lift ≫ F.ι
  have hL : l ≫ r = 𝟙 E := (Category.assoc _ _ _).trans sq.fac_right
  have hA : j ≫ l = s := by
    rw [show l = sq.lift ≫ F.ι from rfl, ← Category.assoc, sq.fac_left]
    exact Subcomplex.lift_ι _ _
  obtain ⟨h₁, h₂⟩ := unpack l
  rw [hL, whiskerLeft_id, Category.id_comp] at h₁ h₂
  refine ⟨_, h₁, h₂, fun e => (vertex l e).mp ?_, ?_⟩
  · exact (mem_fullSubcategory_obj_zero P _).mp (sq.lift.app _ _).property
  · rw [← uncurry_natural_left, ← Category.assoc, hA, ht]

private theorem relativeLimit_of_homotopic {X S K : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p] {c c' : simplicialLeftCone K ⟶ X}
    (hc : IsRelativeLimitDiagram p c) (h : AreHomotopic c c') : IsRelativeLimitDiagram p c' := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : S.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : InnerFibration (opFunctor.map p) := innerFibration_op p
  have he : AreHomotopic (oppositeLimitConeDiagram c) (oppositeLimitConeDiagram c') :=
    h.opFunctor_map.comp_left (simplicialLeftConeOpIso K).inv
  rw [isRelativeLimitDiagram_iff_op] at hc ⊢
  exact (isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq _
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp he)).mp hc

-- Apply the extension result to the endpoints of the walking isomorphism,
-- with constant underlying diagram and constant cone in the base.
private theorem relativeLimits_areHomotopic {X S K : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ S) [InnerFibration p] {c c' : simplicialLeftCone K ⟶ X}
    (hc : IsRelativeLimitDiagram p c) (hc' : IsRelativeLimitDiagram p c')
    (hi : simplicialLeftConeDiagram.app K ≫ c = simplicialLeftConeDiagram.app K ≫ c')
    (hb : c ≫ p = c' ≫ p) : AreHomotopic c c' := by
  let L := simplicialLeftCone K
  let i := simplicialLeftConeDiagram.app K
  let : Mono coherentEndpoints.{u} := coherentEndpoints_mono
  let f := fst K coherentIso ≫ i ≫ c
  let b := fst L coherentIso ≫ c ≫ p
  let a : L ⊗ twoPoints ⟶ X :=
    { app d := ↾fun av ↦ if av.2.down then c'.app d av.1 else c.app d av.1
      naturality {d e} φ := by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, ⟨v⟩⟩
        cases v
        · exact ConcreteCategory.congr_hom (c.naturality φ) x
        · exact ConcreteCategory.congr_hom (c'.naturality φ) x }
  have h : f ≫ p = i ▷ coherentIso ≫ b := rfl
  have ha : i ▷ twoPoints ≫ a = K ◁ coherentEndpoints ≫ f := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨v⟩⟩
    cases v
    · rfl
    · exact ConcreteCategory.congr_hom (congr_app hi.symm d) x
  have hbp : a ≫ p = L ◁ coherentEndpoints ≫ b := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨v⟩⟩
    cases v
    · rfl
    · exact ConcreteCategory.congr_hom (congr_app hb.symm d) x
  have atEnd (v : Bool) : lift (𝟙 L) (SSet.const (Y := twoPoints) ⟨v⟩) ≫ a =
      if v then c' else c := by
    cases v <;> rfl
  obtain ⟨H, -, -, -, hH⟩ := extendLimits p coherentEndpoints f b h
    (fun _ ↦ ⟨c, rfl, rfl, hc⟩) a ha hbp (by
      rintro ⟨v⟩
      rw [atEnd]
      cases v
      · exact hc
      · exact hc')
  have ends (v : Bool) :
      lift (𝟙 L) (SSet.const (if v then coherentIso.x₁ else coherentIso.x₀)) ≫ H =
        if v then c' else c := by
    rw [← atEnd, ← hH, ← Category.assoc]
    cases v <;> rfl
  exact (areHomotopic_iff_functionSpaceIsoClass_eq c c').mpr
    (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder
      H (ends false) (ends true))

/-- HA Lemma 3.2.2.9. Compatible relative limit cones can be chosen over an
arbitrary simplicial parameter. The adjoint cone is a relative limit exactly
when its evaluations are relative limits. -/
public theorem relativeLimitsInFunctorCategories :
    HASpec.relativeLimitsInFunctorCategories.{u} := by
  intro C D _ _ p hp E K f b i atVertex compatible pointwise h h₀
  let : InnerFibration p := hp.innerFibration
  let L := simplicialLeftCone K
  let Z := (⊥ : E.Subcomplex)
  have hz : Limits.IsInitial (Z : SSet.{u}) := Subcomplex.isInitialBot
  have hzL := hz.isInitialObj (tensorLeft L)
  obtain ⟨g, hg, hgp, hgL, -⟩ := extendLimits p Z.ι f b h h₀ (hzL.to C)
    ((hz.isInitialObj (tensorLeft K)).hom_ext _ _) (hzL.hom_ext _ _) (fun v => v.property.elim)
  have point {a : L ⊗ E ⟶ C} : pointwise a ↔
      ∀ e : E _⦋0⦌, IsRelativeLimitDiagram p (transpose a ≫ evalAtVertex e C) := by
    simp only [transpose_evalAtVertex]
    rfl
  have forward {a : L ⊗ E ⟶ C} (ha : pointwise a) :
      IsRelativeLimitDiagram ((ihom E).map p) (transpose a) :=
    HigherAlgebra.Quasicategory.isRelativeLimitDiagram_ihom_of_pointwise p _ (point.mp ha)
  refine ⟨⟨g, ⟨hg, hgp⟩, hgL⟩, ?_⟩
  rintro a ⟨ha, hap⟩
  refine ⟨forward, fun hlim => point.mpr ?_⟩
  have hi : i ≫ transpose g = i ≫ transpose a := by
    rw [comp_transpose, comp_transpose]
    exact congrArg transpose (hg.trans ha.symm)
  have hb : transpose g ≫ (ihom E).map p = transpose a ≫ (ihom E).map p := by
    rw [transpose, transpose, ← curry_natural_right, ← curry_natural_right,
      Category.assoc, Category.assoc, hgp, hap]
  let : ((ihom E).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have w := relativeLimits_areHomotopic ((ihom E).map p) (forward (a := g) hgL) hlim hi hb
  exact fun e ↦ relativeLimit_of_homotopic p (point.mp hgL e) (w.comp_right (evalAtVertex e C))

end
end HABook
