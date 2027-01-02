module

public import HigherAlgebra.Operad.ConcatenationFamilies
public import HigherAlgebra.Quasicategories.RelativeLinks
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Quasicategories.LinkFibrations
import HigherAlgebra.Quasicategories.NerveLinks

/-!
# Slices of universal families of concatenations

Let `f : X ⟶ Y` be a map of ∞-operads. We compare three relative slices of the active parts: the
slice over a concatenation of `n` objects over `⟨1⟩`, the product of the slices over these objects,
and the slice of the universal families of concatenations. The maps from the last one to the first
two are equivalences.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CategoryTheory.CartesianMonoidalCategory (lift)
open HigherAlgebra.Operad.StrictConcatenation
open HigherAlgebra.FinitePointed (activeConcat unitFamily)
open HigherAlgebra.Quasicategory
open HigherToposTheory (trivialKanFibrations trivialKanFibrations_eq_rlp_monomorphisms)
open HigherToposTheory.PointwiseKanExtension (relativeLink linkPostcomp)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Operad

noncomputable section

variable {n : ℕ} {X Y : SSet.{u}}

namespace UniversalConcatenation

variable {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}

/-- The concatenations of a universal family, for `none`, or the members of the sequences. -/
abbrev member (U : UniversalConcatenation n p) (o : Option (Fin n)) :
    U.space ⟶ (actSub p : SSet.{u}) :=
  U.isConcatenationFamily.member o

/-- A concatenation is determined by its sum and the decomposition of the finite pointed set below
it, up to a contractible choice. -/
theorem trivialKanFibrations_lift [X.Quasicategory] (hp : IsInfinityOperad p)
    (U : UniversalConcatenation n p) : trivialKanFibrations (pullback.lift (U.member none) U.arity
      (U.isConcatenationFamily.member_activeProjection none)) := by
  refine (HigherToposTheory.trivialKanFibrations_iff _).2 fun m ↦ ⟨fun {s b} sq ↦ ?_⟩
  have hs₁ : s ≫ U.member none = (boundary m).ι ≫ b ≫ pullback.fst _ _ := by
    rw [← sq.w_assoc, pullback.lift_fst]
  have hs₂ : s ≫ U.arity = (boundary m).ι ≫ b ≫ pullback.snd _ _ := by
    rw [← sq.w_assoc, pullback.lift_snd]
  have h₀ := U.isConcatenationFamily.precomp s
  obtain ⟨l, h, hl, hl'⟩ := exists_concatenationFamily hp (boundary m) (b ≫ pullback.snd _ _)
    (b ≫ pullback.fst _ _ ≫ (actSub p).ι) (by
      rw [Category.assoc, Category.assoc, (isPullback_activeProjection p).w,
        pullback.condition_assoc, Category.assoc]; rfl)
    (hs₂ ▸ h₀) (by
      rw [comp_coneMember, ← U.isConcatenationFamily.member_ι, reassoc_of% hs₁])
  obtain ⟨t, ht, ht'⟩ := (U.existsUnique h).exists
  refine ⟨⟨⟨t, (U.existsUnique h₀).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩, pullback.hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, ht, hs₂]
  · rw [whiskerLeft_comp_assoc, ht', hl']
  · rw [Category.assoc, pullback.lift_fst, ← cancel_mono (actSub p).ι, Category.assoc,
      IsConcatenationFamily.member_ι, ← comp_coneMember, ht', hl, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, ht]

section Map

variable (U : UniversalConcatenation n p) (U' : UniversalConcatenation n q) (f : X ⟶ Y)
  (hf : f ≫ q = p) (hi : ∀ e, IsInertEdge p e → IsInertEdge q (e ≫ f))
  (g : (actSub p : SSet.{u}) ⟶ (actSub q : SSet.{u})) (hg : g ≫ (actSub q).ι = (actSub p).ι ≫ f)

/-- The map of universal families given by a map which preserves inert edges. -/
def map : U.space ⟶ U'.space := (U'.existsUnique (U.isConcatenationFamily.comp hf hi)).choose

/-- The map of universal families preserves the pointed sets. -/
theorem map_arity : U.map U' f hf hi ≫ U'.arity = U.arity :=
  (U'.existsUnique (U.isConcatenationFamily.comp hf hi)).choose_spec.1.1

/-- The map of universal families on the cones. -/
@[reassoc]
theorem map_cone : projectionShape n ◁ U.map U' f hf hi ≫ U'.cone = U.cone ≫ f :=
  (U'.existsUnique (U.isConcatenationFamily.comp hf hi)).choose_spec.1.2

include hg in
/-- The map of universal families on the members. -/
theorem map_member (o : Option (Fin n)) :
    U.map U' f hf hi ≫ U'.member o = U.member o ≫ g := by
  rw [← cancel_mono (actSub q).ι, Category.assoc, IsConcatenationFamily.member_ι, ← comp_coneMember,
    map_cone, coneMember_comp, Category.assoc, hg, IsConcatenationFamily.member_ι_assoc]

variable (v : (Δ[0] : SSet.{u}) ⟶ U'.space)

/-- The map from the slice of the universal families to the slice over a member. -/
abbrev slice (o : Option (Fin n)) :
    relativeLink (U.map U' f hf hi) v ⟶ relativeLink g (v ≫ U'.member o) :=
  linkPostcomp (U.map_member U' f hf hi g hg o) rfl

/-- The slice of the universal families agrees with the product of the slices over the members of
the sequence. -/
theorem trivialKanFibrations_slice :
    trivialKanFibrations (Pi.lift fun i ↦ U.slice U' f hf hi g hg v (some i)) := by
  let σ := v ≫ Pi.lift fun i ↦ U'.member (some i)
  have hσ (i : Fin n) : σ ≫ Pi.π _ i = v ≫ U'.member (some i) := by
    rw [Category.assoc, Limits.Pi.lift_comp_π]
  have key (τ : Fin n → ((Δ[0] : SSet.{u}) ⟶ (actSub q : SSet.{u}))) (h : ∀ i, σ ≫ Pi.π _ i = τ i) :
      ∃ e : relativeLink (Limits.Pi.map fun _ : Fin n ↦ g) σ ⟶ ∏ᶜ fun i ↦ relativeLink g (τ i),
        IsIso e ∧ ∀ i, e ≫ Pi.π _ i =
          linkPostcomp (i' := g) (Limits.Pi.map_π _ i) (h i) := by
    obtain rfl := funext h
    exact ⟨_, isIso_lift_linkPostcomp (fun _ : Fin n ↦ g) σ, fun i ↦ Limits.Pi.lift_comp_π _ i⟩
  obtain ⟨e, he, he'⟩ := key _ hσ
  have h := trivialKanFibrations_linkPostcomp (i := U.map U' f hf hi)
    (i' := Limits.Pi.map fun _ : Fin n ↦ g) (σ := v) U'.trivialKanFibrations_sequence
    U.trivialKanFibrations_sequence (w := by
      refine Limits.Pi.hom_ext _ _ fun i ↦ ?_
      rw [Category.assoc, Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.map_π,
        Limits.Pi.lift_comp_π_assoc]
      exact U.map_member U' f hf hi g hg (some i)) rfl
  convert (MorphismProperty.cancel_right_of_respectsIso trivialKanFibrations _ e).2 h using 1
  refine Limits.Pi.hom_ext _ _ fun i ↦ ?_
  rw [Category.assoc, Limits.Pi.lift_comp_π, he', linkPostcomp_comp]
  exact linkPostcomp_congr (by rw [Limits.Pi.lift_comp_π]) (by rw [Limits.Pi.lift_comp_π]) _ _ _ _

/-- If the concatenation is a sequence of objects over `⟨1⟩`, then the slice of the universal
families agrees with the slice over the concatenation. -/
theorem categoricalEquivalences_slice [X.Quasicategory] [Y.Quasicategory]
    (hp : IsInfinityOperad p) (hq : IsInfinityOperad q)
    (hv : v ≫ U'.arity = SSet.const (nerveEquiv.symm (unitFamily n))) :
    categoricalEquivalences (U.slice U' f hf hi g hg v none) := by
  let κ : activeFamilyNerve.{u} n ⟶ activeNerve := nerveMap (memberFunctor n none)
  have hg' : g ≫ activeProjection q = activeProjection p := by
    rw [← cancel_mono activeNerveInclusion, Category.assoc, ← (isPullback_activeProjection q).w,
      reassoc_of% hg, hf, (isPullback_activeProjection p).w]
  have hcat {Z : SSet.{u}} [Z.Quasicategory] {r : Z ⟶ FinitePointed.nerve.{u}}
      (hr : IsInfinityOperad r) : categoricalFibrations (activeProjection r) :=
    categoricalFibrations.of_isPullback (isPullback_activeProjection r)
      (IsInfinityOperad.categoricalFibrations hr)
  let g' : pullback (activeProjection p) κ ⟶ pullback (activeProjection q) κ :=
    pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _) (by
      rw [Category.assoc, hg', pullback.condition])
  let a' := pullback.lift (U'.member none) U'.arity
    (U'.isConcatenationFamily.member_activeProjection none)
  have w : U.map U' f hf hi ≫ a' = pullback.lift (U.member none) U.arity
      (U.isConcatenationFamily.member_activeProjection none) ≫ g' := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        pullback.lift_fst_assoc, map_member U U' f hf hi g hg]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        pullback.lift_snd, map_arity]
  have h₁ := trivialKanFibrations_linkPostcomp (σ := v) (U'.trivialKanFibrations_lift hq)
    (U.trivialKanFibrations_lift hp) w rfl
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h₁
  have key (σ : (Δ[0] : SSet.{u}) ⟶ activeFamilyNerve n)
      (hσ : σ = SSet.const (nerveEquiv.symm (unitFamily n))) :
      categoricalEquivalences
        (linkPostcomp (i := 𝟙 _) (i' := 𝟙 _) (σ := σ) (g := κ) (g₀ := κ) rfl rfl) := by
    subst hσ
    exact categoricalEquivalences_linkPostcomp_nerveMap (activeConcat n) (unitFamily n) rfl
  have h₂ := categoricalEquivalences_linkPostcomp_of_isPullback (i := g) (i' := g')
    (σ := v ≫ a') (hcat hq) (hcat hp)
    (IsPullback.of_hasPullback (activeProjection q) κ).flip
    (IsPullback.of_hasPullback (activeProjection p) κ).flip (pullback.lift_fst _ _ _) hg'
    (pullback.lift_snd _ _ _) (τ := v ≫ U'.member none) (by rw [Category.assoc, pullback.lift_fst])
    (key _ (by rw [Category.assoc, pullback.lift_snd, hv]))
  have h₃ := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalence_of_rlp_monomorphisms h₁) h₂
  rwa [linkPostcomp_comp, linkPostcomp_congr (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _) _
    (U.map_member U' f hf hi g hg none) _ rfl] at h₃

end Map

end UniversalConcatenation

end

end HigherAlgebra.Operad
