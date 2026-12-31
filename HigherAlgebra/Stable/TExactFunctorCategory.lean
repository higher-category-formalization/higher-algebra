module

public import HigherAlgebra.Stable.LeftCompletionMap
public import HigherAlgebra.Stable.BoundedObjects
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.StronglySaturatedReflections

/-!
# Quasicategories of t-exact functors

Let `C` and `D` be stable quasicategories with t-structures. The t-exact functors form a full
subcategory `tExactFunctors` of the quasicategory of functors from `C` to `D`. A functor from `K` to
this full subcategory is the same as a functor `V : C ⊗ K ⟶ D` such that `V (-, k)` is t-exact for
each object `k` of `K`.

A t-exact functor restricts to the full subcategories of left bounded objects, and it induces a
functor between the left completions. We show that both constructions come from unique functors
between the quasicategories of t-exact functors. The equations that determine them are
`IsBoundedRestriction` and `IsCompletionFunctor`. We also show that the canonical functors to the
left completions commute with families of t-exact functors up to equivalence.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.SliceClassification (areHomotopic_of_comp_fullSubcategory_ι)
open HigherAlgebra.Nerve
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C D : SSet.{u}}

/-- The full subcategory of the quasicategory of functors from `C` to `D` on the t-exact functors.
-/
@[expose] def tExactFunctors (P Q : ObjectProperty C.HomotopyCategory)
    (P' Q' : ObjectProperty D.HomotopyCategory) : ((ihom C).obj D).Subcomplex :=
  fullSubcategory ((ihom C).obj D) fun X ↦ IsTExact P Q P' Q'
    ((SSet.functionSpaceVertexEquiv C D).symm (SSet.HomotopyCategory.objEquiv X))

/-- The evaluation of t-exact functors at objects. -/
@[expose] noncomputable def tExactEval (P Q : ObjectProperty C.HomotopyCategory)
    (P' Q' : ObjectProperty D.HomotopyCategory) :
    C ⊗ (tExactFunctors P Q P' Q' : SSet.{u}) ⟶ D :=
  uncurry (tExactFunctors P Q P' Q').ι

/-- A functor `r` from the t-exact functors `C ⟶ D` to those between the full subcategories of left
bounded objects is a restriction functor if `r F` is the restriction of `F` for all `F`, naturally
in `F`. -/
@[expose] def IsBoundedRestriction (P Q : ObjectProperty C.HomotopyCategory)
    (P' Q' : ObjectProperty D.HomotopyCategory)
    (r : (tExactFunctors P Q P' Q' : SSet.{u}) ⟶ tExactFunctors (restrictClass (bounded Q) P)
      (restrictClass (bounded Q) Q) (restrictClass (bounded Q') P')
        (restrictClass (bounded Q') Q')) : Prop :=
  ((fullSubcategory C (bounded Q) : SSet.{u}) ◁ r) ≫ tExactEval _ _ _ _ ≫
      (fullSubcategory D (bounded Q')).ι =
    ((fullSubcategory C (bounded Q)).ι ▷ _) ≫ tExactEval P Q P' Q'

/-- A functor `c` from the t-exact functors `C ⟶ D` to those between the left completions is a
completion functor if `c F` sends a tower `x` to the tower `n ↦ F (x n)`, naturally in `F`. -/
@[expose] def IsCompletionFunctor (P Q : ObjectProperty C.HomotopyCategory)
    (P' Q' : ObjectProperty D.HomotopyCategory)
    (c : (tExactFunctors P Q P' Q' : SSet.{u}) ⟶ tExactFunctors (leftCompletionClass Q P)
      (leftCompletionClass Q Q) (leftCompletionClass Q' P') (leftCompletionClass Q' Q')) : Prop :=
  (intNerve ◁ (((leftCompletion Q : SSet.{u}) ◁ c) ≫ tExactEval _ _ _ _)) ≫
      uncurry (leftCompletion Q').ι =
    (α_ intNerve (leftCompletion Q : SSet.{u}) _).inv ≫ (uncurry (leftCompletion Q).ι ▷ _) ≫
      tExactEval P Q P' Q'

section Families

variable {P Q : ObjectProperty C.HomotopyCategory} {P' Q' : ObjectProperty D.HomotopyCategory}
  {K : SSet.{u}}

/-- The members of a family of t-exact functors are t-exact. -/
theorem isTExact_uncurry [D.Quasicategory] (f : K ⟶ tExactFunctors P Q P' Q') (k : K _⦋0⦌) :
    IsTExact P Q P' Q'
      (lift (𝟙 C) (SSet.const k) ≫ uncurry (f ≫ (tExactFunctors P Q P' Q').ι)) := by
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have h : IsTExact P Q P' Q' ((SSet.functionSpaceVertexEquiv C D).symm _) :=
    (mem_fullSubcategory_obj_zero _ _).1 (f.app (op ⦋0⦌) k).2
  exact (congrArg (IsTExact P Q P' Q') (LocalEquivalences.functionSpaceVertexEquiv_symm_app
    (f ≫ (tExactFunctors P Q P' Q').ι) k)).mp h

/-- The members of the universal family of t-exact functors are t-exact. -/
theorem isTExact_tExactEval [D.Quasicategory] (k : (tExactFunctors P Q P' Q' : SSet.{u}) _⦋0⦌) :
    IsTExact P Q P' Q' (lift (𝟙 C) (SSet.const k) ≫ tExactEval P Q P' Q') := by
  have := isTExact_uncurry (𝟙 (tExactFunctors P Q P' Q' : SSet.{u})) k
  rwa [Category.id_comp] at this

/-- A family of t-exact functors over `K` is a functor from `K` to `tExactFunctors`. -/
theorem exists_uncurry_comp_ι_eq [D.Quasicategory] (V : C ⊗ K ⟶ D)
    (h : ∀ k : K _⦋0⦌, IsTExact P Q P' Q' (lift (𝟙 C) (SSet.const k) ≫ V)) :
    ∃ f : K ⟶ tExactFunctors P Q P' Q', uncurry (f ≫ (tExactFunctors P Q P' Q').ι) = V := by
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine ⟨SSet.Subcomplex.lift (curry V) (range_le_fullSubcategory_of_vertices _ _ fun k ↦ ?_), ?_⟩
  · have e := LocalEquivalences.functionSpaceVertexEquiv_symm_app (curry V) k
    rw [uncurry_curry] at e
    exact (congrArg (IsTExact P Q P' Q') e).mpr (h k)
  · exact (congrArg uncurry (SSet.Subcomplex.lift_ι _ _)).trans (uncurry_curry V)

/-- A functor to `tExactFunctors` is determined by its family. -/
theorem tExactFunctors_ext {f g : K ⟶ tExactFunctors P Q P' Q'}
    (h : uncurry (f ≫ (tExactFunctors P Q P' Q').ι) =
      uncurry (g ≫ (tExactFunctors P Q P' Q').ι)) : f = g :=
  (cancel_mono (tExactFunctors P Q P' Q').ι).1 (uncurry_injective h)

/-- Functors to `tExactFunctors` are equivalent if their families are equivalent. -/
theorem areHomotopic_of_uncurry [D.Quasicategory] {f g : K ⟶ tExactFunctors P Q P' Q'}
    (h : AreHomotopic (uncurry (f ≫ (tExactFunctors P Q P' Q').ι))
      (uncurry (g ≫ (tExactFunctors P Q P' Q').ι))) : AreHomotopic f g := by
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_
  rwa [← areHomotopic_curry_iff, curry_uncurry, curry_uncurry] at h

/-- The equation of a restriction functor in terms of its family. -/
theorem isBoundedRestriction_iff {r} : IsBoundedRestriction P Q P' Q' r ↔
    uncurry (r ≫ (tExactFunctors (restrictClass (bounded Q) P) (restrictClass (bounded Q) Q)
      (restrictClass (bounded Q') P') (restrictClass (bounded Q') Q')).ι) ≫
        (fullSubcategory D (bounded Q')).ι =
      ((fullSubcategory C (bounded Q)).ι ▷ _) ≫ tExactEval P Q P' Q' := by
  rw [IsBoundedRestriction, uncurry_natural_left, Category.assoc, tExactEval]

/-- The equation of a completion functor in terms of its family. -/
theorem isCompletionFunctor_iff {c} : IsCompletionFunctor P Q P' Q' c ↔
    uncurry (uncurry (c ≫ (tExactFunctors (leftCompletionClass Q P) (leftCompletionClass Q Q)
      (leftCompletionClass Q' P') (leftCompletionClass Q' Q')).ι) ≫ (leftCompletion Q').ι) =
      (α_ intNerve (leftCompletion Q : SSet.{u}) _).inv ≫ (uncurry (leftCompletion Q).ι ▷ _) ≫
        tExactEval P Q P' Q' := by
  rw [IsCompletionFunctor, uncurry_natural_left c, tExactEval,
    uncurry_natural_left ((leftCompletion Q : SSet.{u}) ◁ c ≫ uncurry _) (leftCompletion Q').ι]

end Families

variable [C.Quasicategory] [D.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {P' Q' : ObjectProperty D.HomotopyCategory}

/-- A family of t-exact functors restricts to the left bounded objects. -/
private theorem exists_bounded_family (hC : IsStable C) (hD : IsStable D) (h : IsTStructure P Q)
    (h' : IsTStructure P' Q') {K : SSet.{u}} (V : C ⊗ K ⟶ D)
    (hV : ∀ k : K _⦋0⦌, IsTExact P Q P' Q' (lift (𝟙 C) (SSet.const k) ≫ V)) :
    ∃ V₁ : (fullSubcategory C (bounded Q) : SSet.{u}) ⊗ K ⟶
        (fullSubcategory D (bounded Q') : SSet.{u}),
      V₁ ≫ (fullSubcategory D (bounded Q')).ι = ((fullSubcategory C (bounded Q)).ι ▷ K) ≫ V ∧
        ∀ k : K _⦋0⦌, IsTExact (restrictClass (bounded Q) P) (restrictClass (bounded Q) Q)
          (restrictClass (bounded Q') P') (restrictClass (bounded Q') Q')
            (lift (𝟙 _) (SSet.const k) ≫ V₁) := by
  refine ⟨SSet.Subcomplex.lift (((fullSubcategory C (bounded Q)).ι ▷ K) ≫ V)
    (range_le_fullSubcategory_of_vertices _ _ ?_), SSet.Subcomplex.lift_ι _ _, fun k ↦ ?_⟩
  · rintro ⟨x, k⟩
    obtain ⟨n, hn⟩ := (mem_fullSubcategory_obj_zero _ _).1 x.2
    have e : (SSet.const k : C ⟶ K).app (op ⦋0⦌) x.1 = k := by simp
    refine ⟨n, (congrArg (fun k' ↦ shift Q' n (mk (V.app (op ⦋0⦌) (x.1, k')))) e).mp ?_⟩
    exact (hV k).shift_right hC hD h'.2.1 hn
  · refine IsTExact.of_comp_ι ?_
    rw [Category.assoc, SSet.Subcomplex.lift_ι]
    exact (IsTExact.ι hC (h.isClosedUnderFiberSequences_bounded_right hC)).comp (hV k)

/-- There is exactly one restriction functor to the left bounded objects. -/
theorem existsUnique_isBoundedRestriction (hC : IsStable C) (hD : IsStable D)
    (h : IsTStructure P Q) (h' : IsTStructure P' Q') : ∃! r, IsBoundedRestriction P Q P' Q' r := by
  obtain ⟨V, e, hV⟩ := exists_bounded_family hC hD h h' (tExactEval P Q P' Q') isTExact_tExactEval
  have : (fullSubcategory D (bounded Q') : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨r, hr⟩ := exists_uncurry_comp_ι_eq V hV
  refine ⟨r, isBoundedRestriction_iff.2 (by rw [hr, e]), fun r' h₁ ↦ tExactFunctors_ext ?_⟩
  rw [hr, ← cancel_mono (fullSubcategory D (bounded Q')).ι, isBoundedRestriction_iff.1 h₁, e]

/-- A family of t-exact functors induces a family of functors between the left completions. -/
private theorem exists_completion_family (hC : IsStable C) (hD : IsStable D) (h : IsTStructure P Q)
    (h' : IsTStructure P' Q') {K : SSet.{u}} (V : C ⊗ K ⟶ D)
    (hV : ∀ k : K _⦋0⦌, IsTExact P Q P' Q' (lift (𝟙 C) (SSet.const k) ≫ V)) :
    ∃ V₂ : (leftCompletion Q : SSet.{u}) ⊗ K ⟶ leftCompletion Q',
      uncurry (V₂ ≫ (leftCompletion Q').ι) =
        (α_ intNerve _ K).inv ≫ (uncurry (leftCompletion Q).ι ▷ K) ≫ V ∧
      ∀ k : K _⦋0⦌, IsTExact (leftCompletionClass Q P) (leftCompletionClass Q Q)
        (leftCompletionClass Q' P') (leftCompletionClass Q' Q')
          (lift (𝟙 _) (SSet.const k) ≫ V₂) := by
  have : ((ihom intNerve.{u}).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let W := curry ((α_ intNerve (leftCompletion Q : SSet.{u}) K).inv ≫
    (uncurry (leftCompletion Q).ι ▷ K) ≫ V)
  have hW (k : K _⦋0⦌) : lift (𝟙 _) (SSet.const k) ≫ W =
      (leftCompletion Q).ι ≫ (ihom intNerve).map (lift (𝟙 C) (SSet.const k) ≫ V) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
    rfl
  obtain ⟨V₂, e⟩ : ∃ V₂ : (leftCompletion Q : SSet.{u}) ⊗ K ⟶ leftCompletion Q',
      V₂ ≫ (leftCompletion Q').ι = W := by
    refine ⟨SSet.Subcomplex.lift W (range_le_fullSubcategory_of_vertices _ _ ?_),
      SSet.Subcomplex.lift_ι _ _⟩
    rintro ⟨x, k⟩
    obtain ⟨F, hF⟩ := (hV k).exists_leftCompletion hC hD h h'
    have h₁ := ConcreteCategory.congr_hom (congr_app (hF.trans (hW k).symm) (op ⦋0⦌)) x
    have h₂ : (SSet.const k : (leftCompletion Q : SSet.{u}) ⟶ K).app (op ⦋0⦌) x = k := by simp
    refine (congrArg (fun k' ↦ IsTower Q' ((SSet.functionSpaceVertexEquiv intNerve D).symm
      (W.app (op ⦋0⦌) (x, k')))) h₂).mp ?_
    exact (congrArg (fun y ↦ IsTower Q' ((SSet.functionSpaceVertexEquiv intNerve D).symm y))
      h₁).mp ((mem_fullSubcategory_obj_zero _ _).1 (F.app (op ⦋0⦌) x).2)
  refine ⟨V₂, by rw [e, uncurry_curry], fun k ↦ (hV k).isTExact_leftCompletion hC hD h h' ?_⟩
  rw [Category.assoc, e, hW]

/-- There is exactly one completion functor. -/
theorem existsUnique_isCompletionFunctor (hC : IsStable C) (hD : IsStable D)
    (h : IsTStructure P Q) (h' : IsTStructure P' Q') : ∃! c, IsCompletionFunctor P Q P' Q' c := by
  obtain ⟨V, e, hV⟩ :=
    exists_completion_family hC hD h h' (tExactEval P Q P' Q') isTExact_tExactEval
  have : ((ihom intNerve.{u}).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (leftCompletion Q' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨c, hc⟩ := exists_uncurry_comp_ι_eq V hV
  refine ⟨c, isCompletionFunctor_iff.2 (by rw [hc, e]), fun c' h₁ ↦ tExactFunctors_ext ?_⟩
  rw [hc, ← cancel_mono (leftCompletion Q').ι]
  apply uncurry_injective
  rw [isCompletionFunctor_iff.1 h₁, e]

/-- The canonical functors to the left completions commute with a completion functor, up to
equivalence and naturally in the t-exact functor. -/
theorem IsCompletionFunctor.areHomotopic (hC : IsStable C) (hD : IsStable D)
    (h : IsTStructure P Q) (h' : IsTStructure P' Q') {c} (hc : IsCompletionFunctor P Q P' Q' c)
    {θ : C ⟶ leftCompletion Q} (hθ : IsLeftCompletionFunctor Q θ)
    {θ' : D ⟶ leftCompletion Q'} (hθ' : IsLeftCompletionFunctor Q' θ') :
    AreHomotopic ((θ ▷ (tExactFunctors P Q P' Q' : SSet.{u})) ≫
        uncurry (c ≫ (tExactFunctors (leftCompletionClass Q P) (leftCompletionClass Q Q)
          (leftCompletionClass Q' P') (leftCompletionClass Q' Q')).ι))
      (tExactEval P Q P' Q' ≫ θ') := by
  have : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (tExactFunctors P Q P' Q' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨η, hη⟩ := hθ
  let T : SSet.{u} := tExactFunctors P Q P' Q'
  have : (C ⊗ T).Quasicategory := SSet.quasicategory_of_innerFibration (snd C T)
  let H : (intNerve.{u} ⊗ (C ⊗ T)) ⊗ (Δ[1] : SSet.{u}) ⟶ D :=
    lift (lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ fst _ _)) (snd _ _) ≫ η.h)
      (fst _ _ ≫ snd _ _ ≫ snd _ _) ≫ tExactEval P Q P' Q'
  have h₀ : SSet.ι₀ ≫ H = snd _ _ ≫ tExactEval P Q P' Q' := by
    have : SSet.ι₀ ≫ H = lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ SSet.ι₀ ≫ η.h)
      (snd _ _ ≫ snd _ _) ≫ tExactEval P Q P' Q' := rfl
    rw [this, η.h₀]
    rfl
  have h₁ : SSet.ι₁ ≫ H = uncurry (((θ ▷ T) ≫ uncurry (c ≫ (tExactFunctors _ _ _ _).ι)) ≫
      (leftCompletion Q').ι) := by
    have : SSet.ι₁ ≫ H = lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ SSet.ι₁ ≫ η.h)
      (snd _ _ ≫ snd _ _) ≫ tExactEval P Q P' Q' := rfl
    rw [this, η.h₁, Category.assoc, uncurry_natural_left (θ ▷ T), isCompletionFunctor_iff.1 hc,
      uncurry_natural_left θ]
    rfl
  refine hθ'.areHomotopic_comp hD h' ⟨H, h₀, h₁, ((SSet.Subcomplex.isInitialBot
    (X := intNerve.{u} ⊗ (C ⊗ T))).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _⟩ ?_
  rintro n ⟨x, k⟩
  have : lift (SSet.const ((intVertex n, (x, k)) : (intNerve.{u} ⊗ (C ⊗ T) : SSet.{u}) _⦋0⦌))
      (𝟙 (Δ[1] : SSet.{u})) ≫ H =
        (lift (SSet.const ((intVertex n, x) : (intNerve.{u} ⊗ C : SSet.{u}) _⦋0⦌))
          (𝟙 (Δ[1] : SSet.{u})) ≫ η.h) ≫ lift (𝟙 C) (SSet.const k) ≫ tExactEval P Q P' Q' := rfl
  exact (congrArg (IsLocalizationMorphism _) this).mpr
    ((isTExact_tExactEval k).isLocalizationMorphism hC hD h h' (hη n x))

end HigherAlgebra.Stable
