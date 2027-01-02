module

public import HigherAlgebra.Operad.ActiveNerve
public import HigherAlgebra.Operad.ConcatenationUniqueness
public import HigherAlgebra.Quasicategories.DiscreteConeFamilies
import HigherAlgebra.Quasicategories.UniversalLimitFamilies
import HigherAlgebra.Fibrations.EdgeHomotopies
import HigherAlgebra.Operad.InertLiftEdges
import HigherAlgebra.Operad.NaturalPreoperad
-- The lemmas on `orderedBlockDecomposition` and `finProjNerve` are private.
import all HigherAlgebra.Operad.StrictConcatenation

/-!
# Families of concatenations

Let `p : X ⟶ N(Fin∗)` be an ∞-operad. A concatenation of `n` objects of `X`, together with its inert
projections, is a cone in `X` over a discrete diagram with `n` objects. We consider families of such
cones, where the maps of finite pointed sets are active. There is a universal family. It is a
trivial Kan fibration over the product of `n` copies of the active part of `X`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CategoryTheory.CartesianMonoidalCategory (lift)
open HigherAlgebra.FinitePointed (activeMaps activeConcat)
open HigherAlgebra.Operad.StrictConcatenation
open HigherAlgebra.Operad.ConcatenationUniqueness (HasProjectionData)
open HigherAlgebra.Operad.SmashPattern (shape SpecifiedCone)
open HigherAlgebra.Quasicategory HigherAlgebra.Quasicategory.DiscreteConeFamilies
open HigherAlgebra.Quasicategories (exists_universalLimitFamily sliceLeft_whiskerLeft)
open HigherAlgebra.MarkedOver (isTerminalBase hom_base)
open HigherToposTheory (IsCocartesianEdge trivialKanFibrations simplicialLeftConeDiagram nerveEdge)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

noncomputable section

variable {n : ℕ} {X Y T T' : SSet.{u}}

/-- The shape of a cone over a discrete diagram with `n` objects. -/
abbrev projectionShape (n : ℕ) : SSet.{u} := shape (ULift.{u} (Fin n))

/-- The member of a family of cones at the cone point, for `none`, or at an object of the
diagram. -/
def coneMember (l : projectionShape n ⊗ T ⟶ X) (o : Option (Fin n)) : T ⟶ X :=
  o.elim (apex l) fun i ↦ ι₁ ≫ cylinder l ⟨i⟩

/-- The members of a family with new parameters. -/
theorem comp_coneMember (s : T' ⟶ T) (l : projectionShape n ⊗ T ⟶ X) (o : Option (Fin n)) :
    coneMember (projectionShape n ◁ s ≫ l) o = s ≫ coneMember l o := by
  cases o
  · exact comp_apex _ _
  · exact (congrArg (ι₁ ≫ ·) (comp_cylinder _ _ _)).trans (ι₁_comp_assoc _ _)

/-- The members of the image of a family. -/
theorem coneMember_comp (l : projectionShape n ⊗ T ⟶ X) (f : X ⟶ Y) (o : Option (Fin n)) :
    coneMember (l ≫ f) o = coneMember l o ≫ f := by
  cases o
  · exact apex_comp _ _
  · exact (congrArg (ι₁ ≫ ·) (cylinder_comp _ _ _)).trans (Category.assoc _ _ _).symm

private theorem exists_projectionCone (n : ℕ) :
    ∃ l : projectionShape n ⊗ activeFamilyNerve.{u} n ⟶ FinitePointed.nerve.{u},
      apex l = familyNerveMap n ≫ finConcatNerve n ∧
        ∀ i, cylinder l i = familyNerveMap n ▷ Δ[1] ≫ finProjNerve n i.down :=
  exists_cone _ _ fun i ↦ by rw [ι₀_comp_assoc, ι₀_finProjNerve]

/-- The cones of projections from the ordered sum of `n` finite pointed sets to its blocks. -/
def projectionCone (n : ℕ) :
    projectionShape n ⊗ activeFamilyNerve.{u} n ⟶ FinitePointed.nerve.{u} :=
  (exists_projectionCone n).choose

private theorem cylinder_projectionCone (i : ULift.{u} (Fin n)) :
    cylinder (projectionCone n) i = familyNerveMap n ▷ Δ[1] ≫ finProjNerve n i.down :=
  (exists_projectionCone n).choose_spec.2 i

/-- The ordered sum of a family of finite pointed sets, or one of its members. -/
@[expose] def memberFunctor (n : ℕ) (o : Option (Fin n)) :
    (Fin n → WideSubcategory activeMaps.{u}) ⥤ WideSubcategory activeMaps.{u} :=
  o.elim (activeConcat n) fun i ↦ Pi.eval _ i

/-- The cones of projections consist of the ordered sum and its blocks. -/
theorem coneMember_projectionCone (o : Option (Fin n)) :
    coneMember (projectionCone.{u} n) o = nerveMap (memberFunctor n o) ≫ activeNerveInclusion := by
  cases o with
  | none => exact (exists_projectionCone n).choose_spec.1.trans (nerveMap_activeConcat n).symm
  | some i =>
    refine (congrArg (ι₁ ≫ ·) (cylinder_projectionCone _)).trans ?_
    rw [ι₁_comp_assoc, ι₁_finProjNerve]
    exact familyNerveMap_π n i

/-- The finite pointed sets of a family. -/
private abbrev blocks (x : activeFamilyNerve.{u} n _⦋0⦌) (j : Fin n) : FinitePointed.{u} :=
  ((Pi.π (fun _ : Fin n ↦ FinitePointed.nerve.{u}) j).app _ ((familyNerveMap n).app _ x)).obj 0

private theorem slice_cylinder (x : activeFamilyNerve.{u} n _⦋0⦌) (i : Fin n) :
    lift (SSet.const x) (𝟙 Δ[1]) ≫ familyNerveMap n ▷ Δ[1] ≫ finProjNerve n i =
      nerveEdge (orderedBlockProjection (blocks x) i) := by
  rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
  exact finProjNerve_slice _ _

private theorem specifiedCone_projectionCone (x : activeFamilyNerve.{u} n _⦋0⦌) :
    SpecifiedCone (sliceLeft (projectionCone n) x) := by
  refine ⟨_, _, _, orderedBlockDecomposition (blocks x), ?_, fun i ↦ ?_⟩
  · rw [simplicialLeftConePoint_sliceLeft, projectionCone, (exists_projectionCone n).choose_spec.1]
    exact congrArg SSet.const (finConcatNerve_vertex _)
  · rw [discreteConeLeg_sliceLeft, cylinder_projectionCone, slice_cylinder]

/-- The family `l` of cones consists of concatenations and their inert projections. It lies over the
family `β` of sequences of finite pointed sets. -/
structure IsConcatenationFamily (p : X ⟶ FinitePointed.nerve.{u}) (β : T ⟶ activeFamilyNerve n)
    (l : projectionShape n ⊗ T ⟶ X) : Prop where
  /-- The cones lie over the projections from the ordered sum. -/
  base : l ≫ p = projectionShape n ◁ β ≫ projectionCone n
  /-- The projections are inert. -/
  isInertEdge : ∀ i v, IsInertEdge p (discreteConeLeg i ≫ sliceLeft l v)

namespace IsConcatenationFamily

variable {p : X ⟶ FinitePointed.nerve.{u}} {β : T ⟶ activeFamilyNerve n}
  {l : projectionShape n ⊗ T ⟶ X}

/-- A family of concatenations with new parameters. -/
theorem precomp (h : IsConcatenationFamily p β l) (s : T' ⟶ T) :
    IsConcatenationFamily p (s ≫ β) (projectionShape n ◁ s ≫ l) where
  base := by rw [Category.assoc, h.base, whiskerLeft_comp_assoc]
  isInertEdge i v := by rw [sliceLeft_whiskerLeft]; exact h.isInertEdge i _

/-- The image of a family of concatenations under a map which preserves inert edges. -/
theorem comp (h : IsConcatenationFamily p β l) {q : Y ⟶ FinitePointed.nerve.{u}} {f : X ⟶ Y}
    (hf : f ≫ q = p) (hi : ∀ e, IsInertEdge p e → IsInertEdge q (e ≫ f)) :
    IsConcatenationFamily q β (l ≫ f) where
  base := by rw [Category.assoc, hf, h.base]
  isInertEdge i v := by
    have := hi _ (h.isInertEdge i v)
    rwa [sliceLeft, Category.assoc, Category.assoc] at this

/-- The underlying finite pointed sets of the members of a family of concatenations. -/
theorem coneMember_base (h : IsConcatenationFamily p β l) (o : Option (Fin n)) :
    coneMember l o ≫ p = (β ≫ nerveMap (memberFunctor n o)) ≫ activeNerveInclusion := by
  rw [← coneMember_comp, h.base, comp_coneMember, coneMember_projectionCone, Category.assoc]

/-- The members of a family of concatenations, with active maps. -/
def member (h : IsConcatenationFamily p β l) (o : Option (Fin n)) : T ⟶ (actSub p : SSet.{u}) :=
  (isPullback_activeProjection p).lift _ _ (h.coneMember_base o)

/-- The members with active maps are the members of the family of cones. -/
@[reassoc (attr := simp)]
theorem member_ι (h : IsConcatenationFamily p β l) (o : Option (Fin n)) :
    h.member o ≫ (actSub p).ι = coneMember l o :=
  IsPullback.lift_fst _ _ _ _

/-- The finite pointed sets below the members of a family of concatenations. -/
@[reassoc (attr := simp)]
theorem member_activeProjection (h : IsConcatenationFamily p β l) (o : Option (Fin n)) :
    h.member o ≫ activeProjection p = β ≫ nerveMap (memberFunctor n o) :=
  IsPullback.lift_snd _ _ _ _

private theorem cylinder_base (h : IsConcatenationFamily p β l) (i : Fin n) :
    cylinder l ⟨i⟩ ≫ p = β ▷ Δ[1] ≫ familyNerveMap n ▷ Δ[1] ≫ finProjNerve n i := by
  rw [← cylinder_comp, h.base, comp_cylinder, cylinder_projectionCone]

/-- The projections of a family of concatenations. -/
theorem hasProjectionData (h : IsConcatenationFamily p β l) :
    HasProjectionData p (coneMember l none) (coneMember l none ≫ p) (fun i ↦ h.member (some i))
      fun i ↦ β ▷ Δ[1] ≫ familyNerveMap n ▷ Δ[1] ≫ finProjNerve n i := by
  refine ⟨rfl, fun v ↦ ⟨_, _, _, ?_, orderedBlockDecomposition (blocks (β.app _ v)), fun i ↦ ?_⟩,
    fun i ↦ ⟨cylinder l ⟨i⟩, ι₀_cylinder _ _, (h.member_ι (some i)).symm, h.cylinder_base i,
      fun v ↦ ?_⟩⟩
  · rw [h.coneMember_base, Category.assoc, memberFunctor, Option.elim_none, nerveMap_activeConcat]
    exact finConcatNerve_vertex _
  · rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp, slice_cylinder]
  · rw [← discreteConeLeg_sliceLeft]
    exact (h.isInertEdge _ v).2

end IsConcatenationFamily

/-- A universal family of concatenations of `n` objects. Its parameters form a trivial Kan fibration
over the simplicial set of sequences. -/
structure UniversalConcatenation (n : ℕ) (p : X ⟶ FinitePointed.nerve.{u}) where
  /-- The simplicial set of parameters. -/
  space : SSet.{u}
  /-- The sequences of finite pointed sets. -/
  arity : space ⟶ activeFamilyNerve n
  /-- The concatenations and their inert projections. -/
  cone : projectionShape n ⊗ space ⟶ X
  /-- We have a family of concatenations. -/
  isConcatenationFamily : IsConcatenationFamily p arity cone
  /-- A concatenation is determined by the sequence, up to a contractible choice. -/
  trivialKanFibrations_sequence :
    trivialKanFibrations (Pi.lift fun i ↦ isConcatenationFamily.member (some i))
  /-- Each family of concatenations comes from exactly one map of parameters. -/
  existsUnique {T : SSet.{u}} {β : T ⟶ activeFamilyNerve n} {l : projectionShape n ⊗ T ⟶ X} :
    IsConcatenationFamily p β l →
      ∃! s : T ⟶ space, s ≫ arity = β ∧ projectionShape n ◁ s ≫ cone = l

/-- There is a universal family of concatenations. -/
theorem nonempty_universalConcatenation [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}
    (hp : IsInfinityOperad p) (n : ℕ) : Nonempty (UniversalConcatenation n p) := by
  have : InnerFibration p :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 inferInstance
  let E : SSet.{u} := ∏ᶜ fun _ : Fin n ↦ (actSub p : SSet.{u})
  let z (i : ULift.{u} (Fin n)) : E ⟶ X := Pi.π _ i.down ≫ (actSub p).ι
  let γ : E ⟶ activeFamilyNerve n := familyLift fun i ↦ Pi.π _ i ≫ activeProjection p
  let b : projectionShape n ⊗ E ⟶ _ := projectionShape n ◁ γ ≫ projectionCone n
  obtain ⟨f, hf⟩ := exists_diagram z
  have hfb : f ≫ p = simplicialLeftConeDiagram.app _ ▷ E ≫ b := by
    refine diagram_hom_ext fun i ↦ ?_
    have h := (comp_coneMember γ (projectionCone n) (some i.down)).trans
      (congrArg (γ ≫ ·) (coneMember_projectionCone _))
    rw [← ι₁_cylinder, reassoc_of% hf]
    refine congrArg (_ ≫ ·) (.trans ?_ h.symm)
    rw [memberFunctor, Option.elim_some, familyLift_eval_assoc, Category.assoc, Category.assoc,
      (isPullback_activeProjection p).w]
  let good (c : projectionShape n ⟶ X) : Prop := SpecifiedCone (c ≫ p) ∧
    ∀ i, IsInertEdge p (discreteConeLeg i ≫ c)
  have hgood (c : projectionShape n ⟶ X) (hc : good c) : IsRelativeLimitDiagram p c := by
    have h : ((isTerminalBase const_mem_inertEdges).from (naturalPreoperad p)).hom.left.hom = p :=
      hom_base _ _
    rw [← h]
    exact (hc.1.tests (isMarkedOperad_naturalPreoperad hp)).1 c
      ⟨rfl, fun i ↦ (marked_naturalPreoperad p).ge (hc.2 i)⟩
  have hspec {T : SSet.{u}} (t : T ⟶ activeFamilyNerve n) {l : projectionShape n ⊗ T ⟶ X}
      (h : l ≫ p = projectionShape n ◁ t ≫ projectionCone n) (v : T _⦋0⦌) :
      SpecifiedCone (sliceLeft l v ≫ p) := by
    have : sliceLeft l v ≫ p = sliceLeft (l ≫ p) v := Category.assoc _ _ _
    rw [this, h, sliceLeft_whiskerLeft]
    exact specifiedCone_projectionCone _
  obtain ⟨l, hl, hl', hl''⟩ := exists_familyOfInertCones hp b f hfb fun e ↦ by
    have := specifiedCone_projectionCone (γ.app _ e)
    rwa [← sliceLeft_whiskerLeft] at this
  obtain ⟨G, P, e, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_universalLimitFamily p f b hfb good hgood
    fun e ↦ ⟨sliceLeft l e, by
      rw [← hl', sliceLeft, sliceLeft, CartesianMonoidalCategory.lift_whiskerRight_assoc,
        ← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, Category.id_comp,
        SSet.comp_const], by rw [← hl]; rfl, hspec γ hl e, fun i ↦ by
      rw [sliceLeft, ← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id,
        SSet.comp_const]
      exact hl'' e i⟩
  have he : IsConcatenationFamily p (P ≫ γ) e :=
    ⟨by rw [h₂, whiskerLeft_comp_assoc], fun i v ↦ (h₃ v).2 i⟩
  have hP (i : Fin n) : coneMember e (some i) = P ≫ Pi.π _ i ≫ (actSub p).ι :=
    (diagram_eq_iff hf e P).1 h₁ ⟨i⟩
  refine ⟨⟨G, P ≫ γ, e, he, ?_, fun {T β l} h ↦ ?_⟩⟩
  · convert h₄
    refine Limits.Pi.hom_ext _ _ fun i ↦ (cancel_mono (actSub p).ι).1 ?_
    rw [Limits.Pi.lift_comp_π, he.member_ι, hP, Category.assoc]
  · let t : T ⟶ E := Pi.lift fun i ↦ h.member (some i)
    have ht (i : Fin n) : t ≫ Pi.π _ i = h.member (some i) := Limits.Pi.lift_comp_π _ _
    have hβ : t ≫ γ = β := family_hom_ext fun i ↦ by
      rw [Category.assoc, familyLift_eval, reassoc_of% ht, h.member_activeProjection]; rfl
    obtain ⟨s, hs, hs'⟩ := h₅ t l ((diagram_eq_iff hf l t).2 fun i ↦ by
        rw [reassoc_of% ht, h.member_ι]; rfl)
      (by rw [h.base, ← hβ, whiskerLeft_comp_assoc]) fun v ↦ ⟨hspec _ h.base v, (h.isInertEdge · v)⟩
    refine ⟨s, ⟨by rw [reassoc_of% hs, hβ], hs'⟩, fun s' hs₁ ↦ h₆ _ _ ?_ (hs₁.2.trans hs'.symm)⟩
    refine Limits.Pi.hom_ext _ _ fun i ↦ (cancel_mono (actSub p).ι).1 ?_
    rw [Category.assoc, Category.assoc, ← hP, ← comp_coneMember, hs₁.2, ← hs', comp_coneMember, hP,
      Category.assoc, Category.assoc]

/-- A family of concatenations can be constructed from the concatenation, with prescribed values on
a part of the parameters. -/
theorem exists_concatenationFamily [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}
    (hp : IsInfinityOperad p) (A : T.Subcomplex) (β : T ⟶ activeFamilyNerve n) (V : T ⟶ X)
    (hV : V ≫ p = β ≫ nerveMap (activeConcat n) ≫ activeNerveInclusion)
    {l₀ : projectionShape n ⊗ (A : SSet.{u}) ⟶ X} (h₀ : IsConcatenationFamily p (A.ι ≫ β) l₀)
    (hl₀ : coneMember l₀ none = A.ι ≫ V) :
    ∃ l : projectionShape n ⊗ T ⟶ X, IsConcatenationFamily p β l ∧ coneMember l none = V ∧
      projectionShape n ◁ A.ι ≫ l = l₀ := by
  have : InnerFibration p :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 inferInstance
  rw [nerveMap_activeConcat] at hV
  have hH (i : ULift.{u} (Fin n)) : ∃ H : T ⊗ Δ[1] ⟶ X, ι₀ ≫ H = V ∧
      A.ι ▷ _ ≫ H = cylinder l₀ i ∧
      H ≫ p = β ▷ Δ[1] ≫ familyNerveMap n ▷ Δ[1] ≫ finProjNerve n i.down ∧
      ∀ v : T _⦋0⦌, IsCocartesianEdge p (lift (SSet.const v) (𝟙 _) ≫ H) := by
    refine Fibrations.exists_cocartesian_homotopy A V (cylinder l₀ i) _
      (hl₀.symm.trans (ι₀_cylinder _ _).symm) ?_ ?_ (fun v ↦ ?_) fun v _ ↦ ?_
    · rw [ι₀_comp_assoc, ι₀_comp_assoc, ι₀_finProjNerve, hV]
    · rw [h₀.cylinder_base, comp_whiskerRight_assoc]
    · rw [← discreteConeLeg_sliceLeft]
      exact (h₀.isInertEdge i v).2
    · obtain ⟨e, he, he', he''⟩ := hp.1.exists_edge
        ((orderedBlockDecomposition (blocks (β.app _ v))).1 i)
        ((congrArg (fun k ↦ k.app (op ⦋0⦌) v) hV).trans (finConcatNerve_vertex _))
      exact ⟨e, he, by rw [he', CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp,
        slice_cylinder], he''⟩
  choose H hH₀ hHA hHp hHc using hH
  obtain ⟨l, hl, hl'⟩ := exists_cone V H hH₀
  refine ⟨l, ⟨cone_hom_ext ?_ fun i ↦ ?_, fun i v ↦ ?_⟩, hl, cone_hom_ext ?_ fun i ↦ ?_⟩
  · rw [apex_comp, hl, hV, comp_apex, projectionCone, (exists_projectionCone n).choose_spec.1]
  · rw [cylinder_comp, hl', hHp, comp_cylinder, cylinder_projectionCone]
  · have hv : lift (SSet.const v) (𝟙 Δ[1]) ≫ H i ≫ p =
        nerveEdge (orderedBlockProjection (blocks (β.app _ v)) i.down) := by
      rw [hHp, CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp, slice_cylinder]
    rw [discreteConeLeg_sliceLeft, hl']
    exact ⟨⟨_, _, _, (Category.assoc _ _ _).trans hv, (orderedBlockDecomposition _).1 i⟩, hHc i v⟩
  · rw [comp_apex, hl]
    exact hl₀.symm
  · rw [comp_cylinder, hl', hHA]

end

end HigherAlgebra.Operad
