module

public import HigherAlgebra.Operad.AlgebraOperadFibration
public import HigherAlgebra.Operad.LeftModuleOperads.UnusedInputs
import HigherAlgebra.Operad.BifunctorEdges
import HigherAlgebra.Operad.PreoperadMonoidal
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
-- The value of the smash product on a pair of edges is a private lemma of this file.
import all HigherAlgebra.Operad.SmashPattern

/-!
# Algebras over a part of the smash product

Let `P`, `Q` and `R` be ∞-operads and let `f : P × Q ⟶ R` be a map that sends pairs of inert edges
to inert edges. We do not assume that the finite pointed set of `f(x, y)` is the smash product of
the finite pointed sets of `x` and `y`. Instead we assume that it is a subset of the smash product,
in a natural way: there is a map `J` from `P × Q` to the nerve of the category of injective maps of
finite pointed sets whose source is the finite pointed set of `f(x, y)` and whose target is the
smash product. We call `f` a partial bifunctor of ∞-operads in this case (`IsPartialBifunctor`).

Let `u : X ⟶ R` be a fibration of ∞-operads and let `π : A ⟶ P` be the universal family of maps
`Q ⟶ X` over `f(x, -)` that preserve inert edges. We show that `A` has the same properties as for a
bifunctor of ∞-operads:

* `A` is an ∞-operad and `π` is a fibration of ∞-operads
  (`IsPartialBifunctor.exists_isOperadFibration`);
* an edge of `A` is inert if and only if its image in `P` is inert and its values at the objects of
  `Q` over `⟨1⟩` are inert (`IsPartialBifunctor.isInertEdge_iff`);
* if `u` is a coCartesian fibration, then so is `π`, and an edge of `A` is coCartesian if and only
  if its values at the objects of `Q` over `⟨1⟩` are coCartesian
  (`IsPartialBifunctor.isCocartesianFibration`, `IsPartialBifunctor.isCocartesianEdge_iff`).

For the proof we add unused inputs to `R` and `X`. The map `(f, J)` from `P × Q` to
`unusedInputs r` is a bifunctor of ∞-operads, and maps from `P × Q` to `unusedInputs (u ≫ r)` over
`(f, J)` are the same as maps to `X` over `f`. So `A` is also the universal family for this
bifunctor, and the results for bifunctors apply.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory Limits MonoidalCategory
open Opposite SSet
open HigherAlgebra.FinitePointed (Inclusion IsInert smashFunctor)
open HigherAlgebra.FinitePointed.Inclusion
open HigherAlgebra.Operad.SmashPattern (baseMap)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration nerveEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {A P Q R X : SSet.{u}}

/-- A map `f : P × Q ⟶ R` is a partial bifunctor of ∞-operads if it sends pairs of inert edges to
inert edges and the finite pointed set of `f(x, y)` is, by the natural injective map `J`, a subset
of the smash product of the finite pointed sets of `x` and `y`. -/
structure IsPartialBifunctor (p : P ⟶ FinitePointed.nerve.{u}) (q : Q ⟶ FinitePointed.nerve.{u})
    (r : R ⟶ FinitePointed.nerve.{u}) (f : P ⊗ Q ⟶ R) (J : P ⊗ Q ⟶ nerve Inclusion.{u}) :
    Prop where
  /-- The source of the injective map is the finite pointed set of `f`. -/
  comp_source : f ≫ r = J ≫ nerveMap Inclusion.source
  /-- The target of the injective map is the smash product. -/
  comp_target : J ≫ nerveMap Inclusion.target = (p ⊗ₘ q) ≫ baseMap smashFunctor
  /-- Pairs of inert edges go to inert edges. -/
  isInertEdge (α : (Δ[1] : SSet.{u}) ⟶ P) (β : (Δ[1] : SSet.{u}) ⟶ Q) :
    IsInertEdge p α → IsInertEdge q β → IsInertEdge r (lift α β ≫ f)

/-- An edge of the nerve of the category of injective maps is inert over the target if its source
component and its target component are inert. -/
private theorem isInertEdge_nerveMap_target {e : (Δ[1] : SSet.{u}) ⟶ nerve Inclusion.{u}}
    {M N M' N' : FinitePointed.{u}} {f : M ⟶ N} {f' : M' ⟶ N'}
    (h : e ≫ nerveMap.{u, u} Inclusion.source = nerveEdge f) (hf : IsInert f)
    (h' : e ≫ nerveMap.{u, u} Inclusion.target = nerveEdge f') (hf' : IsInert f') :
    IsInertEdge (nerveMap.{u, u} Inclusion.target) e := by
  obtain ⟨A, B, φ, hφ⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv e)
  obtain rfl : e = nerveEdge φ := SSet.yonedaEquiv.injective
    (hφ.trans (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve Inclusion.{u})) _).symm)
  have key {C D K L : FinitePointed.{u}} {g : C ⟶ D} {k : K ⟶ L}
      (h : nerveEdge g = nerveEdge k) (hk : IsInert k) : IsInert g := by
    have := SSet.yonedaEquiv.symm.injective h
    have := congrArg (fun F : ComposableArrows FinitePointed.{u} 1 ↦ IsInert F.hom) this
    exact this.mpr hk
  rw [nerveEdge_comp_nerveMap] at h h'
  have := isStronglyCocartesian_target φ (key h hf)
  exact ⟨⟨_, _, _, nerveEdge_comp_nerveMap _ _, key h' hf'⟩, isCocartesianEdge_nerveMap target φ⟩

namespace IsPartialBifunctor

variable {p : P ⟶ FinitePointed.nerve.{u}} {q : Q ⟶ FinitePointed.nerve.{u}}
  {r : R ⟶ FinitePointed.nerve.{u}} {f : P ⊗ Q ⟶ R} {J : P ⊗ Q ⟶ nerve Inclusion.{u}}
  {u : X ⟶ R} {π : A ⟶ P} {E : A ⊗ Q ⟶ X}

/-- The bifunctor with values in the simplicial set with unused inputs. -/
private noncomputable def bifunctor (hf : IsPartialBifunctor p q r f J) :
    P ⊗ Q ⟶ unusedInputs r :=
  pullback.lift f J hf.comp_source

variable [P.Quasicategory] [Q.Quasicategory] [R.Quasicategory] [X.Quasicategory]

omit [P.Quasicategory] [Q.Quasicategory] in
private theorem isOperadBifunctor (hf : IsPartialBifunctor p q r f J) (hr : IsInfinityOperad r) :
    IsOperadBifunctor (baseMap smashFunctor) p q (unusedInputsMap r) hf.bifunctor := by
  refine ⟨by rw [bifunctor, unusedInputsMap, pullback.lift_snd_assoc, hf.comp_target],
    fun α β hα hβ ↦ ?_⟩
  have h := hf.isInertEdge α β hα hβ
  rw [isInertEdge_unusedInputsMap_iff hr.1, bifunctor, Category.assoc, Category.assoc,
    pullback.lift_fst, pullback.lift_snd]
  obtain ⟨M, N, g, hg, hg'⟩ := h.1
  obtain ⟨⟨_, _, a, ha, ha'⟩, -⟩ := hα
  obtain ⟨⟨_, _, b, hb, hb'⟩, -⟩ := hβ
  refine ⟨h, isInertEdge_nerveMap_target (f := g) ?_ hg' (?_ : _ = nerveEdge _)
    (smashInert a b ha' hb')⟩
  · rw [Category.assoc, ← hf.comp_source, ← Category.assoc, hg]
  · rw [Category.assoc, hf.comp_target, lift_map_assoc, ha, hb, SmashPattern.base_edge]

omit [Q.Quasicategory] in
/-- The universal family for `f` gives a universal family for the bifunctor with unused inputs. -/
private theorem exists_isUniversalAlgebraFamily (hf : IsPartialBifunctor p q r f J)
    (hr : IsInfinityOperad r) (hX : IsInfinityOperad (u ≫ r))
    (hE : IsUniversalAlgebraFamily q (u ≫ r) f u π E) :
    ∃ E' : A ⊗ Q ⟶ unusedInputs (u ≫ r), E' ≫ pullback.fst _ _ = E ∧
      IsUniversalAlgebraFamily q (unusedInputsMap (u ≫ r)) hf.bifunctor (unusedInputsLift u r)
        π E' := by
  have h₀ {K : SSet.{u}} (k : K ⟶ P) (F : K ⊗ Q ⟶ X) (hF : F ≫ u = k ▷ Q ≫ f) :
      F ≫ u ≫ r = (k ▷ Q ≫ J) ≫ nerveMap Inclusion.source := by
    rw [← Category.assoc, hF, Category.assoc, hf.comp_source, Category.assoc]
  have h₁ {K : SSet.{u}} (k : K ⟶ P) (F : K ⊗ Q ⟶ unusedInputs (u ≫ r)) :
      F ≫ unusedInputsLift u r = k ▷ Q ≫ hf.bifunctor ↔
        (F ≫ pullback.fst _ _) ≫ u = k ▷ Q ≫ f ∧ F ≫ pullback.snd _ _ = k ▷ Q ≫ J := by
    constructor
    · intro h
      have h₁ := congrArg (· ≫ pullback.fst _ _) h
      have h₂ := congrArg (· ≫ pullback.snd _ _) h
      simp only [Category.assoc, unusedInputsLift_fst, unusedInputsLift_snd, bifunctor,
        pullback.lift_fst, pullback.lift_snd] at h₁ h₂
      exact ⟨(Category.assoc _ _ _).trans h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩
      apply pullback.hom_ext
      · simpa only [Category.assoc, unusedInputsLift_fst, bifunctor, pullback.lift_fst] using h₁
      · simpa only [Category.assoc, unusedInputsLift_snd, bifunctor, pullback.lift_snd] using h₂
  have h₂ {K : SSet.{u}} (k : K ⟶ P) (F : K ⊗ Q ⟶ unusedInputs (u ≫ r))
      (hF : F ≫ pullback.snd _ _ = k ▷ Q ≫ J) (v : K _⦋0⦌) (β : (Δ[1] : SSet.{u}) ⟶ Q)
      (hβ : IsInertEdge q β) :
      IsInertEdge (unusedInputsMap (u ≫ r)) (lift (SSet.const v) β ≫ F) ↔
        IsInertEdge (u ≫ r) (lift (SSet.const v) β ≫ F ≫ pullback.fst _ _) := by
    rw [isInertEdge_unusedInputsMap_iff hX.1, Category.assoc, Category.assoc, hF,
      lift_whiskerRight_assoc, SSet.const_comp]
    refine and_iff_left ?_
    have := (hf.isOperadBifunctor hr).2 _ β (isInertEdge_const p (k.app _ v)) hβ
    rw [isInertEdge_unusedInputsMap_iff hr.1, Category.assoc, Category.assoc, bifunctor,
      pullback.lift_snd] at this
    exact this.2
  refine ⟨pullback.lift E (π ▷ Q ≫ J) (h₀ π E hE.comp_eq), pullback.lift_fst _ _ _,
    (h₁ _ _).2 ⟨by rw [pullback.lift_fst, hE.comp_eq], pullback.lift_snd _ _ _⟩,
    fun v β hβ ↦ (h₂ π _ (pullback.lift_snd _ _ _) v β hβ).2 ?_, fun {K} k F hF hF' ↦ ?_⟩
  · rw [pullback.lift_fst]
    exact hE.isInertEdge v β hβ
  · obtain ⟨hF₁, hF₂⟩ := (h₁ _ _).1 hF
    obtain ⟨h, ⟨hh, hh'⟩, hh''⟩ := hE.existsUnique k (F ≫ pullback.fst _ _) hF₁ fun v β hβ ↦
      (h₂ k F hF₂ v β hβ).1 (hF' v β hβ)
    refine ⟨h, ⟨hh, pullback.hom_ext ?_ ?_⟩, fun h' ⟨h₃, h₄⟩ ↦ hh'' h' ⟨h₃, ?_⟩⟩
    · rw [Category.assoc, pullback.lift_fst, hh']
    · rw [Category.assoc, pullback.lift_snd, hF₂, ← comp_whiskerRight_assoc, hh]
    · rw [← h₄, Category.assoc, pullback.lift_fst]

/-- The universal family of algebras over a partial bifunctor is a fibration of ∞-operads. -/
theorem exists_isOperadFibration (hf : IsPartialBifunctor p q r f J) (hp : IsInfinityOperad p)
    (hr : IsInfinityOperad r) (hX : IsInfinityOperad (u ≫ r))
    (hu : IsOperadFibration (u ≫ r) r u) (hE : IsUniversalAlgebraFamily q (u ≫ r) f u π E) :
    ∃ _ : A.Quasicategory, IsInfinityOperad (π ≫ p) ∧ IsOperadFibration (π ≫ p) p π := by
  obtain ⟨_, -, hE'⟩ := hf.exists_isUniversalAlgebraFamily hr hX hE
  exact hE'.exists_isOperadFibration hp (isInfinityOperad_unusedInputsMap hr)
    (isInfinityOperad_unusedInputsMap hX) (hf.isOperadBifunctor hr)
    (isOperadFibration_unusedInputsLift hX hr hu)

/-- An edge `α` of the base of the universal family is inert if and only if its image in `P` is
inert and its values at the objects of `Q` over `⟨1⟩` are inert. -/
theorem isInertEdge_iff (hf : IsPartialBifunctor p q r f J) (hp : IsInfinityOperad p)
    (hq : IsInfinityOperad q) (hr : IsInfinityOperad r) (hX : IsInfinityOperad (u ≫ r))
    (hu : IsOperadFibration (u ≫ r) r u) (hE : IsUniversalAlgebraFamily q (u ≫ r) f u π E)
    (α : (Δ[1] : SSet.{u}) ⟶ A) :
    IsInertEdge (π ≫ p) α ↔ IsInertEdge p (α ≫ π) ∧
      ∀ x : Q _⦋0⦌, q.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        IsInertEdge (u ≫ r) (lift α (SSet.const x) ≫ E) := by
  obtain ⟨E', rfl, hE'⟩ := hf.exists_isUniversalAlgebraFamily hr hX hE
  rw [hE'.isInertEdge_iff hp hq (isInfinityOperad_unusedInputsMap hr)
    (isInfinityOperad_unusedInputsMap hX) (hf.isOperadBifunctor hr)
    (isOperadFibration_unusedInputsLift hX hr hu)]
  refine and_congr_right fun hα ↦ forall₂_congr fun x _ ↦ ?_
  rw [isInertEdge_unusedInputsMap_iff hX.1, Category.assoc, Category.assoc]
  refine and_iff_left ?_
  have h₁ : E' ≫ pullback.snd _ _ = π ▷ Q ≫ J := by
    have := congrArg (· ≫ pullback.snd _ _) hE'.comp_eq
    simpa only [Category.assoc, unusedInputsLift_snd, bifunctor, pullback.lift_snd] using this
  have := (hf.isOperadBifunctor hr).2 _ _ hα (isInertEdge_const q x)
  rw [isInertEdge_unusedInputsMap_iff hr.1, Category.assoc, Category.assoc, bifunctor,
    pullback.lift_snd] at this
  rw [h₁, lift_whiskerRight_assoc]
  exact this.2

/-- If `u` is a coCartesian fibration, then the universal family is a coCartesian fibration. -/
theorem isCocartesianFibration (hf : IsPartialBifunctor p q r f J) (hp : IsInfinityOperad p)
    (hr : IsInfinityOperad r) (hX : IsInfinityOperad (u ≫ r))
    (hu : IsOperadFibration (u ≫ r) r u) (hu' : IsCocartesianFibration u)
    (hE : IsUniversalAlgebraFamily q (u ≫ r) f u π E) : IsCocartesianFibration π := by
  obtain ⟨_, -, hE'⟩ := hf.exists_isUniversalAlgebraFamily hr hX hE
  exact hE'.isCocartesianFibration hp (isInfinityOperad_unusedInputsMap hr)
    (isInfinityOperad_unusedInputsMap hX) (hf.isOperadBifunctor hr)
    (isOperadFibration_unusedInputsLift hX hr hu)
    (HigherToposTheory.isCocartesianFibration_of_isPullback (isPullback_unusedInputsLift u r) hu')

/-- If `u` is a coCartesian fibration, then an edge of the base of the universal family is
coCartesian if and only if its values at the objects of `Q` over `⟨1⟩` are coCartesian. -/
theorem isCocartesianEdge_iff (hf : IsPartialBifunctor p q r f J) (hp : IsInfinityOperad p)
    (hq : IsInfinityOperad q) (hr : IsInfinityOperad r) (hX : IsInfinityOperad (u ≫ r))
    (hu : IsOperadFibration (u ≫ r) r u) (hu' : IsCocartesianFibration u)
    (hE : IsUniversalAlgebraFamily q (u ≫ r) f u π E) (α : (Δ[1] : SSet.{u}) ⟶ A) :
    IsCocartesianEdge π α ↔
      ∀ x : Q _⦋0⦌, q.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        IsCocartesianEdge u (lift α (SSet.const x) ≫ E) := by
  obtain ⟨E', rfl, hE'⟩ := hf.exists_isUniversalAlgebraFamily hr hX hE
  have h := isPullback_unusedInputsLift u r
  rw [hE'.isCocartesianEdge_iff hp hq (isInfinityOperad_unusedInputsMap hr)
    (isInfinityOperad_unusedInputsMap hX) (hf.isOperadBifunctor hr)
    (isOperadFibration_unusedInputsLift hX hr hu)
    (HigherToposTheory.isCocartesianFibration_of_isPullback h hu')]
  refine forall₂_congr fun x _ ↦ ?_
  rw [HigherToposTheory.CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hu' h,
    Category.assoc]

end IsPartialBifunctor

end HigherAlgebra.Operad
