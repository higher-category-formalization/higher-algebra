module

public import HigherAlgebra.Operad.ConcatenationSlices
public import HigherAlgebra.Operad.WeakColimitReindexing
public import HigherAlgebra.Quasicategories.FreeCones
import HigherAlgebra.Monoidal.RelativeTensorFunctor.WeakColimitInvariance
import HigherAlgebra.Operad.ConcatenationComparison
import HigherAlgebra.Operad.ConcatenationProjections
import HigherAlgebra.Quasicategories.CollageCylinders
import HigherAlgebra.Quasicategories.UniversalLimitFamilies
-- The notation `point` for the vertex of the point and its lemma `const_eq` are private.
import all HigherAlgebra.Quasicategories.CollagePosets
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences

/-!
# Free cones on active slices

Let `i : A ⟶ B` be a map of ∞-operads, and consider its collage. Each object `b` of `B` is the point
of a cone in the collage whose diagram is the slice of the active part of `A` over `b`. If `b` is
the concatenation of objects `b₁, …, bₙ` over the one-point set, then the cone at `b` is the
concatenation of the cones at the objects `bₖ`. It follows that a map from the collage to a
fibration of ∞-operads, which sends the cones over the one-point set to operadic colimits, sends
every cone to a weak operadic colimit.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory
open HigherAlgebra.Monoidal.RelativeTensorFunctor
open HigherAlgebra.Quasicategories (sliceLeft_whiskerLeft)
open HigherAlgebra.Operad.StrictConcatenation HigherAlgebra.Operad.ConcatenationUniqueness
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Operad

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

/-- Concatenations of finitely many operadic colimit cones are operadic colimit cones. This holds
for each fibration of ∞-operads. -/
@[expose] def ConcatenatesOperadicColimits {O C : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u})
    (q : C ⟶ O) : Prop :=
  ∀ (n : ℕ) (K : Fin n → SSet.{u})
    (c : ∀ i, simplicialJoin (K i) (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})),
    (∀ i, isOperadicColimit r q (c i)) → ∀ F, IsConcat n (q ≫ r) F →
      isOperadicColimit r q (Pi.lift (fun i ↦ ⋆[Pi.π K i, 𝟙 (Δ[0] : SSet.{u})] ≫ c i ≫
        (activeSubcomplexIso (q ≫ r)).hom) ≫ F ≫ (activeSubcomplexIso (q ≫ r)).inv)

variable {n : ℕ} {A B C O : SSet.{u}} {pA : A ⟶ FinitePointed.nerve.{u}}
  {p : B ⟶ FinitePointed.nerve.{u}} {s : C ⟶ FinitePointed.nerve.{u}} {i : A ⟶ B}
  {g : (actSub pA : SSet.{u}) ⟶ (actSub p : SSet.{u})}

/-- The cone in the collage of `i` whose diagram is the slice of the active part of `A` over the
object `b` of `B`, and whose point is `b`. -/
@[expose] def activeFreeCone (hg : g ≫ (actSub p).ι = (actSub pA).ι ≫ i)
    (b : (Δ[0] : SSet.{u}) ⟶ (actSub p : SSet.{u})) :
    simplicialJoin (relativeLink g b) (Δ[0] : SSet.{u}) ⟶ collage i (𝟙 B) :=
  ⋆[linkPostcomp hg rfl, 𝟙 (Δ[0] : SSet.{u})] ≫ freeCone i (b ≫ (actSub p).ι)

section

variable (hg : g ≫ (actSub p).ι = (actSub pA).ι ≫ i)
  (b : (Δ[0] : SSet.{u}) ⟶ (actSub p : SSet.{u}))

/-- On the slice, the cone is the inclusion of the active part of `A`. -/
theorem inl_activeFreeCone : simplicialJoinInl _ _ ≫ activeFreeCone hg b =
    (linkProjection g b ≫ (actSub pA).ι) ≫ collageInl i (𝟙 B) := by
  rw [activeFreeCone, reassoc_of% simplicialJoinInl_naturality, freeCone, inl_collageOfJoin,
    linkPostcomp_projection_assoc, Category.assoc]

/-- The point of the cone is the object `b` of `B`. -/
theorem inr_activeFreeCone :
    simplicialJoinInr _ _ ≫ activeFreeCone hg b = (b ≫ (actSub p).ι) ≫ collageInr i (𝟙 B) := by
  rw [activeFreeCone, reassoc_of% simplicialJoinInr_naturality, freeCone, inr_collageOfJoin,
    Category.id_comp]

/-- The image of the cone in `B` is the cone of the slice. -/
@[reassoc]
theorem activeFreeCone_toBase :
    activeFreeCone hg b ≫ collageToBase i (𝟙 B) = linkEvaluation g b ≫ (actSub p).ι := by
  rw [activeFreeCone, Category.assoc, freeCone, collageOfJoin_toBase, linkPostcomp_evaluation]

end

/-- The cone at `b` is determined by its restrictions, also after a change of the slice. -/
private theorem linkPostcomp_activeFreeCone {A' B' : SSet.{u}} {i' : A' ⟶ B'}
    {f : B' ⟶ (actSub p : SSet.{u})}
    {f' : A' ⟶ (actSub pA : SSet.{u})} (w : i' ≫ f = f' ≫ g)
    (hg : g ≫ (actSub p).ι = (actSub pA).ι ≫ i) (b : (Δ[0] : SSet.{u}) ⟶ B')
    {c : simplicialJoin (relativeLink i' b) (Δ[0] : SSet.{u}) ⟶ collage i (𝟙 B)}
    (h₁ : simplicialJoinInl _ _ ≫ c = (linkProjection i' b ≫ f' ≫ (actSub pA).ι) ≫ collageInl _ _)
    (h₂ : simplicialJoinInr _ _ ≫ c = (b ≫ f ≫ (actSub p).ι) ≫ collageInr _ _)
    (h₃ : c ≫ collageToBase _ _ = linkEvaluation i' b ≫ f ≫ (actSub p).ι) :
    ⋆[linkPostcomp w rfl, 𝟙 (Δ[0] : SSet.{u})] ≫ activeFreeCone hg (b ≫ f) = c := by
  refine collage_hom_ext_of_join _ _ ?_ ?_ h₁ h₂ ?_
  · rw [reassoc_of% simplicialJoinInl_naturality, inl_activeFreeCone, Category.assoc,
      linkPostcomp_projection_assoc]
    simp only [Category.assoc]
  · rw [reassoc_of% simplicialJoinInr_naturality, inr_activeFreeCone, Category.id_comp,
      Category.assoc b]
  · rw [Category.assoc, activeFreeCone_toBase, linkPostcomp_evaluation_assoc, h₃]

/-- Let `h` be a map from the collage of `i` whose restrictions to `A` and `B` preserve inert edges.
Then the image of the cone at the concatenation is the concatenation of the images of the cones at
the members of the sequence. -/
private theorem exists_isConcatenationFamily (U : UniversalConcatenation n pA)
    (U' : UniversalConcatenation n p) (hf : i ≫ p = pA)
    (hi : ∀ e, IsInertEdge pA e → IsInertEdge p (e ≫ i))
    (hg : g ≫ (actSub p).ι = (actSub pA).ι ≫ i) (v : (Δ[0] : SSet.{u}) ⟶ U'.space)
    {h : collage i (𝟙 B) ⟶ C} (hh : h ≫ s = collageToBase i (𝟙 B) ≫ p)
    (hA : ∀ e, IsInertEdge pA e → IsInertEdge s (e ≫ collageInl i (𝟙 B) ≫ h))
    (hB : ∀ e, IsInertEdge p e → IsInertEdge s (e ≫ collageInr i (𝟙 B) ≫ h)) :
    ∃ (β : simplicialJoin (relativeLink (U.map U' i hf hi) v) Δ[0] ⟶ activeFamilyNerve n)
      (l : projectionShape n ⊗ simplicialJoin (relativeLink (U.map U' i hf hi) v) Δ[0] ⟶ C),
      IsConcatenationFamily s β l ∧ ∀ o, coneMember l o =
        ⋆[U.slice U' i hf hi g hg v o, 𝟙 Δ[0]] ≫ activeFreeCone hg (v ≫ U'.member o) ≫ h := by
  let M := U.map U' i hf hi
  let S : SSet.{u} := projectionShape n
  obtain ⟨H, hH₁, hH₂, hH₃⟩ := exists_join_tensor_collage (i := i) (g := 𝟙 B)
    ((β_ _ S).hom ≫ S ◁ linkProjection M v ≫ U.cone) ((β_ _ S).hom ≫ S ◁ v ≫ U'.cone)
    ((β_ _ S).hom ≫ S ◁ linkEvaluation M v ≫ U'.cone)
    (by rw [BraidedCategory.braiding_naturality_left_assoc, ← whiskerLeft_comp_assoc,
      linkEvaluation_inl, whiskerLeft_comp_assoc, U.map_cone, Category.assoc, Category.assoc])
    (by rw [BraidedCategory.braiding_naturality_left_assoc, ← whiskerLeft_comp_assoc,
      linkEvaluation_inr, Category.comp_id])
  have swap {T : SSet.{u}} {x : S ⊗ T ⟶ collage i (𝟙 B)} {y : T ⊗ S ⟶ collage i (𝟙 B)}
      (e : y = (β_ T S).hom ≫ x) : (β_ S T).hom ≫ y = x := by
    rw [e, SymmetricCategory.symmetry_assoc]
  let l := (β_ S _).hom ≫ H
  have h₁ : l ≫ collageToBase _ _ = S ◁ linkEvaluation M v ≫ U'.cone := by
    rw [Category.assoc, hH₁, SymmetricCategory.symmetry_assoc]
  have h₂ : S ◁ simplicialJoinInl _ _ ≫ l = S ◁ linkProjection M v ≫ U.cone ≫ collageInl _ _ := by
    rw [BraidedCategory.braiding_naturality_right_assoc, hH₂]
    exact swap (by simp only [Category.assoc])
  have h₃ : S ◁ simplicialJoinInr _ _ ≫ l = S ◁ v ≫ U'.cone ≫ collageInr _ _ := by
    rw [BraidedCategory.braiding_naturality_right_assoc, hH₃]
    exact swap (by simp only [Category.assoc])
  refine ⟨linkEvaluation M v ≫ U'.arity, l ≫ h, ⟨?_, fun k x ↦ ?_⟩, fun o ↦ ?_⟩
  · rw [Category.assoc, hh, reassoc_of% h₁, U'.isConcatenationFamily.base, whiskerLeft_comp_assoc]
  · rcases simplicialJoin_vertex_mem_range _ _ x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have := (U.isConcatenationFamily.precomp (linkProjection M v)).isInertEdge k a
      rw [← sliceLeft_whiskerLeft, reassoc_of% h₂, ← Category.assoc]
      simpa only [ColimitPreservingBifunctors.sliceLeft, Category.assoc] using hA _ this
    · have := (U'.isConcatenationFamily.precomp v).isInertEdge k b
      rw [← sliceLeft_whiskerLeft, reassoc_of% h₃, ← Category.assoc]
      simpa only [ColimitPreservingBifunctors.sliceLeft, Category.assoc] using hB _ this
  · rw [coneMember_comp, ← Category.assoc]
    refine congrArg (· ≫ h) (linkPostcomp_activeFreeCone _ hg v ?_ ?_ ?_).symm
    · rw [← comp_coneMember, h₂, comp_coneMember, coneMember_comp, IsConcatenationFamily.member_ι,
        Category.assoc]
    · rw [← comp_coneMember, h₃, comp_coneMember, coneMember_comp, IsConcatenationFamily.member_ι,
        Category.assoc]
    · rw [← coneMember_comp, h₁, comp_coneMember, IsConcatenationFamily.member_ι]

/-- The image of the cone at `b` lies in the active part. -/
theorem exists_activeFreeCone_lift (hg : g ≫ (actSub p).ι = (actSub pA).ι ≫ i)
    {h : collage i (𝟙 B) ⟶ C} (hh : h ≫ s = collageToBase i (𝟙 B) ≫ p)
    (b : (Δ[0] : SSet.{u}) ⟶ (actSub p : SSet.{u})) :
    ∃ c : simplicialJoin (relativeLink g b) (Δ[0] : SSet.{u}) ⟶ (actSub s : SSet.{u}),
      c ≫ (actSub s).ι = activeFreeCone hg b ≫ h := by
  refine ⟨(isPullback_activeProjection s).lift (activeFreeCone hg b ≫ h)
    (linkEvaluation g b ≫ activeProjection p) ?_, (isPullback_activeProjection s).lift_fst _ _ _⟩
  rw [Category.assoc, hh, activeFreeCone_toBase_assoc,
    (isPullback_activeProjection p).w, Category.assoc]

/-- An object of the active part is a concatenation of objects over the one-point set. -/
private theorem exists_sequence [B.Quasicategory] (hp : IsInfinityOperad p)
    (b : (Δ[0] : SSet.{u}) ⟶ (actSub p : SSet.{u})) :
    ∃ n : ℕ, ∀ U : UniversalConcatenation n p, ∃ v : (Δ[0] : SSet.{u}) ⟶ U.space,
      v ≫ U.member none = b ∧ v ≫ U.arity = SSet.const (nerveEquiv.symm (unitFamily n)) := by
  obtain ⟨y, hy⟩ : ∃ y, b ≫ (actSub p).ι ≫ p = SSet.const y :=
    ⟨SSet.yonedaEquiv _, by rw [const_eq, Equiv.symm_apply_apply]⟩
  let N : FinitePointed.{u} := (y : ComposableArrows FinitePointed.{u} 0).obj 0
  refine ⟨N.arity, fun U ↦ ?_⟩
  obtain ⟨t, ht⟩ := exists_section_of_trivialKanFibrations (U.trivialKanFibrations_lift hp)
  have hb : b ≫ activeProjection p =
      SSet.const (nerveEquiv.symm (unitFamily N.arity)) ≫
        nerveMap (memberFunctor N.arity none) := by
    rw [← cancel_mono activeNerveInclusion, Category.assoc, ← (isPullback_activeProjection p).w, hy]
    refine Eq.trans (congrArg SSet.const (ComposableArrows.ext₀ ?_)) (SSet.const_comp _
      (nerveMap (memberFunctor N.arity none) ≫ activeNerveInclusion)).symm
    refine congrArg FinitePointed.obj ?_
    change N.arity = ∑ _ : Fin N.arity, 1
    simp
  refine ⟨pullback.lift _ _ hb ≫ t, ?_, ?_⟩
  · have h := congrArg (· ≫ pullback.fst _ _) ht
    simp only [Category.assoc, pullback.lift_fst, Category.id_comp] at h
    rw [Category.assoc, h, pullback.lift_fst]
  · have h := congrArg (· ≫ pullback.snd _ _) ht
    simp only [Category.assoc, pullback.lift_snd, Category.id_comp] at h
    rw [Category.assoc, h, pullback.lift_snd]

/-- The map `h` sends the cone at `b` to an operadic colimit. -/
@[expose] def IsOperadicColimitAt (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O)
    (hg : g ≫ (actSub p).ι = (actSub pA).ι ≫ i) (h : collage i (𝟙 B) ⟶ C)
    (b : (Δ[0] : SSet.{u}) ⟶ (actSub p : SSet.{u})) : Prop :=
  ∃ c : simplicialJoin (relativeLink g b) Δ[0] ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}),
    c ≫ (activeSubcomplex (q ≫ r)).ι = activeFreeCone hg b ≫ h ∧ isOperadicColimit r q c

/-- Let `q : C ⟶ O` be a fibration of ∞-operads and let `h` be a map from the collage of `i : A ⟶ B`
to `C` whose restrictions to `A` and `B` preserve inert edges. If `h` sends the cones at the objects
over the one-point set to operadic colimits, then it sends the cone at each object to a weak
operadic colimit. -/
theorem exists_isWeakOperadicColimit [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} [InnerFibration q]
    (hpA : IsInfinityOperad pA) (hp : IsInfinityOperad p) (hs : IsInfinityOperad (q ≫ r))
    (hq : ConcatenatesOperadicColimits r q) (hi : IsOperadMap pA p i)
    (hg : g ≫ (actSub p).ι = (actSub pA).ι ≫ i) {h : collage i (𝟙 B) ⟶ C}
    (hh : h ≫ q ≫ r = collageToBase i (𝟙 B) ≫ p)
    (hA : ∀ e, IsInertEdge pA e → IsInertEdge (q ≫ r) (e ≫ collageInl i (𝟙 B) ≫ h))
    (hB : ∀ e, IsInertEdge p e → IsInertEdge (q ≫ r) (e ≫ collageInr i (𝟙 B) ≫ h))
    (hfree : ∀ b : (Δ[0] : SSet.{u}) ⟶ (actSub p : SSet.{u}),
      b ≫ (actSub p).ι ≫ p = SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) →
        IsOperadicColimitAt r q hg h b)
    (b : (Δ[0] : SSet.{u}) ⟶ (actSub p : SSet.{u})) :
    ∃ c : simplicialJoin (relativeLink g b) Δ[0] ⟶ (activeSubcomplex (q ≫ r) : SSet.{u}),
      c ≫ (activeSubcomplex (q ≫ r)).ι = activeFreeCone hg b ≫ h ∧
        isWeakOperadicColimit r q c := by
  obtain ⟨n, hn⟩ := exists_sequence hp b
  obtain ⟨U⟩ := nonempty_universalConcatenation hpA n
  obtain ⟨U'⟩ := nonempty_universalConcatenation hp n
  obtain ⟨v, rfl, hv⟩ := hn U'
  choose d hd hd' using fun k : Fin n ↦ hfree (v ≫ U'.member (some k)) (by
    rw [(isPullback_activeProjection p).w, Category.assoc,
      IsConcatenationFamily.member_activeProjection_assoc, reassoc_of% hv]
    exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl)))
  obtain ⟨c, hc⟩ := exists_activeFreeCone_lift hg hh (v ≫ U'.member none)
  have hc' : (c ≫ (activeSubcomplexIso (q ≫ r)).inv) ≫ (activeSubcomplex (q ≫ r)).ι =
      activeFreeCone hg _ ≫ h := by
    rw [Category.assoc, activeSubcomplexIso_inv_ι, hc]
  refine ⟨_, hc', ?_⟩
  obtain ⟨F, hF⟩ := exists_isConcat hs n
  obtain ⟨β, l, hl, hl'⟩ := exists_isConcatenationFamily U U' hi.1 hi.2 hg v hh hA hB
  refine (isWeakOperadicColimit_iff_of_isCofinal _ (isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (U.categoricalEquivalences_slice U' i hi.1 hi.2 g hg v hpA hp hv))) _).1
        ((isWeakOperadicColimit_iff_of_areHomotopic ?_).1
          ((isWeakOperadicColimit_iff_of_isCofinal _ (isCofinal_of_trivialKanFibrations
            (U.trivialKanFibrations_slice U' i hi.1 hi.2 g hg v)) _).2
              ((hq n _ d hd' F hF).isWeakOperadicColimit hs)))
  have h₂ := (hasProjectionData_of_isConcat hF).precomp (Pi.lift fun k ↦ hl.member (some k))
  simp only [Limits.Pi.lift_comp_π] at h₂
  have e₁ : ⋆[Pi.lift fun k ↦ U.slice U' i hi.1 hi.2 g hg v (some k), 𝟙 (Δ[0] : SSet.{u})] ≫
      (Pi.lift fun k ↦ ⋆[Pi.π _ k, 𝟙 (Δ[0] : SSet.{u})] ≫ d k ≫
        (activeSubcomplexIso (q ≫ r)).hom) = Pi.lift fun k ↦ hl.member (some k) := by
    refine Limits.Pi.hom_ext _ _ fun k ↦ (cancel_mono (actSub (q ≫ r)).ι).1 ?_
    simp only [Category.assoc, Limits.Pi.lift_comp_π_assoc, activeSubcomplexIso_hom_ι, hd]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Limits.Pi.lift_comp_π, Category.comp_id,
      hl.member_ι, hl']
  have h₃ := areHomotopic_of_projectionData hs h₂ hl.hasProjectionData
  rw [← e₁, hl', ← hc', Category.assoc] at h₃
  simp only [Category.assoc, activeSubcomplexIso_inv_ι] at h₃ ⊢
  exact h₃

end

end HigherAlgebra.Operad
