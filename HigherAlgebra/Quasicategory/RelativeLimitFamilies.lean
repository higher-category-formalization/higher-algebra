module

public import HigherAlgebra.Operad.AlgebraLimits.Assembly
public import HigherToposTheory.Chapter5.HomotopicCones
import HigherAlgebra.Quasicategory.RelativeLimitPrism
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalentVertices
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
-- The endpoints of the walking isomorphism, `coherentEndpoints`, are private in this file.
import all LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Families of relative limit cones

Let `p` be an inner fibration of simplicial sets. We consider families of cones that are limits
relative to `p`. A compatible family on a simplicial subset of the parameters extends to all
parameters, if the relative limits exist at each vertex (`extendsLimitFamilies`). The space of
relative limit cones over the family is a trivial Kan fibration over the parameters, because the
boundary of a simplex of positive dimension contains its last vertex.

Two relative limits with the same diagram and the same image in the base are homotopic
(`areHomotopic_of_isRelativeLimitDiagram`), because they extend to a family over the walking
isomorphism. A cone homotopic to a relative limit is a relative limit
(`isRelativeLimitDiagram_of_areHomotopic`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceLeft_uncurry)
open HigherToposTheory (simplicialLeftCone simplicialLeftConeDiagram fullSubcategory
  range_le_fullSubcategory_of_vertices mem_fullSubcategory_obj_zero trivialKanFibrations
  trivialKanFibrations_fullSubcategoryProjection AreHomotopic oppositeLimitConeDiagram
  simplicialLeftConeOpIso isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq
  areHomotopic_iff_functionSpaceIsoClass_eq)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram boundaryFamilyComparison
  isRelativeColimitDiagram_iff_relativeColimits)
open HigherAlgebra.SimplicialSet.JoinPrism
open HigherAlgebra.Operad.AlgebraLimits (ExtendsLimitFamilies)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

variable {C D K : SSet.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Families of relative limit cones for an inner fibration extend along monomorphisms of
parameters, if a relative limit exists at each vertex. -/
theorem extendsLimitFamilies (p : C ⟶ D) [InnerFibration p] : ExtendsLimitFamilies p := by
  intro E K A j _ f b h h₀ a ha hb hl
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
        (by rw [whiskerRight_fst_assoc, hc, proj, Category.assoc, sliceLeft])
        (by rw [Category.assoc, hp, proj, Category.assoc, sliceLeft])
      let x : Z _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
      have hP := (vertex s x).mpr (by
        rw [ht, sliceLeft, ← Category.assoc, lift_fst, Category.id_comp]
        exact hlc)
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

/-- A cone homotopic to a relative limit cone is a relative limit cone. -/
theorem isRelativeLimitDiagram_of_areHomotopic {X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p] {c c' : simplicialLeftCone K ⟶ X}
    (hc : IsRelativeLimitDiagram p c) (h : AreHomotopic c c') : IsRelativeLimitDiagram p c' := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : S.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : InnerFibration (opFunctor.map p) := (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      (mem_innerFibrations p))
  have he : AreHomotopic (oppositeLimitConeDiagram c) (oppositeLimitConeDiagram c') :=
    h.opFunctor_map.comp_left (simplicialLeftConeOpIso K).inv
  have h' (d : simplicialLeftCone K ⟶ X) :=
    isRelativeColimitDiagram_iff_relativeColimits (opFunctor.map p) (oppositeLimitConeDiagram d)
  exact (h' c').2 ((isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq _
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp he)).mp ((h' c).1 hc))

/-- Two relative limit cones with the same diagram and the same image in the base are homotopic. -/
theorem areHomotopic_of_isRelativeLimitDiagram {X S : SSet.{u}} [X.Quasicategory]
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
  obtain ⟨H, -, -, -, hH⟩ := extendsLimitFamilies p coherentEndpoints f b h
    (fun _ ↦ ⟨c, rfl, rfl, hc⟩) a ha hbp (by
      rintro ⟨v⟩
      rw [sliceLeft, atEnd]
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

end

end HigherAlgebra.Quasicategory
