module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.OperadicColimitsConverse
-- Reuse the private lemma that an equivalence in a nerve is an isomorphism.
import all HigherAlgebra.FactorizationSystems.Nerve
import HigherAlgebra.FinitePointed.Active
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Equivalent cones and weak operadic colimits

The active subcomplex of a simplicial set over the category of finite pointed sets contains each
equivalence which starts in it. Hence two maps to the active subcomplex are homotopic if their
composites with the inclusion are homotopic. We use this to show that the property to be a weak
operadic colimit cone relative to an inner fibration depends only on the cone up to equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory (AreHomotopic IsEquivalenceEdge IsRightAnodyne
  areHomotopic_iff_areLeftHomotopic coherentIsoCylinder isIso_homMk_iff_nonempty_invStruct
  isRightAnodyne_coherentIso_endpoint nerveEdge trivialKanFibrations
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne
  trivialKanFibrations_simplicialUndercategoryRestrict)
open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinInl)
open scoped Simplicial

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

section Active

variable {X : SSet.{u}} [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u})

omit [X.Quasicategory] in
private theorem range_le_activeSubcomplex {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsEquivalenceEdge e) :
    Subcomplex.range e ≤ activeSubcomplex p := by
  obtain ⟨M, N, f, hf⟩ := HigherToposTheory.NerveSimplices.edge_exists (e ≫ p)
  have : IsIso f := FactorizationSystems.isIso_of_isEquivalenceEdge
    (show IsEquivalenceEdge (nerveEdge f) from
      (show nerveEdge f = e ≫ p from hf) ▸
        HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor he p)
  rintro n _ ⟨x, rfl⟩ θ
  let y := (Δ[1] : SSet.{u}).map θ.op x
  have hy : p.app _ (X.map θ.op (e.app _ x)) = (nerveEdge f).app _ y := by
    rw [show nerveEdge f = e ≫ p from hf]
    exact congrArg (p.app _) (NatTrans.naturality_apply e θ.op x).symm
  have hg {a b : Fin 2} (g : a ⟶ b) : IsIso ((ComposableArrows.mk₁ f).map g) := by
    have hab := leOfHom g
    fin_cases a <;> fin_cases b
    · exact inferInstanceAs (IsIso (𝟙 M))
    · exact inferInstanceAs (IsIso f)
    · exact absurd hab (by decide)
    · exact inferInstanceAs (IsIso (𝟙 N))
  refine ⟨_, _, _, hy.trans (ComposableArrows.mk₁_hom (C := FinitePointed.{u}) _).symm, ?_⟩
  rw [isActive_iff_preimage]
  have h := hg (((SSet.stdSimplex.objEquiv y).toOrderHom.monotone (Fin.zero_le 1)).hom)
  exact FinitePointed.active_iso _ _ (asIso _)

/-- The inclusion of the active subcomplex is a categorical fibration. -/
theorem categoricalFibrations_activeSubcomplex_ι :
    categoricalFibrations (activeSubcomplex p).ι := by
  refine (categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).2
    ⟨innerFibration_activeSubcomplex p, fun a e hae he ↦ ?_⟩
  have he' : IsEquivalenceEdge e := (isIso_homMk_iff_nonempty_invStruct _).2 he
  let l := Subcomplex.lift e (range_le_activeSubcomplex p he')
  have : InnerFibration (activeSubcomplex p).ι := innerFibration_activeSubcomplex p
  have : (activeSubcomplex p : SSet.{u}).Quasicategory :=
    quasicategory_of_innerFibration (activeSubcomplex p).ι
  refine ⟨l, ?_, Subcomplex.lift_ι _ _, (isIso_homMk_iff_nonempty_invStruct _).1
    (isEquivalenceEdge_activeSubcomplex p l ?_)⟩
  · rw [← cancel_mono (activeSubcomplex p).ι, Category.assoc, Subcomplex.lift_ι, hae]
  · rwa [Subcomplex.lift_ι]

variable {p}

/-- Two homotopic maps with values in the active subcomplex are the ends of a cylinder on the
coherent interval with values in the active subcomplex. -/
private theorem exists_coherentCylinder_active {D : SSet.{u}}
    {f g : D ⟶ (activeSubcomplex p : SSet.{u})}
    (h : AreHomotopic (f ≫ (activeSubcomplex p).ι) (g ≫ (activeSubcomplex p).ι)) :
    ∃ K : D ⊗ coherentIso.{u} ⟶ (activeSubcomplex p : SSet.{u}),
      lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ K = f ∧
      lift (𝟙 D) (SSet.const coherentIso.x₁) ≫ K = g := by
  obtain ⟨K, h₀, h₁⟩ : ∃ K : D ⊗ coherentIso.{u} ⟶ X,
      lift (𝟙 D) (SSet.const coherentIso.x₀) ≫ K = f ≫ (activeSubcomplex p).ι ∧
      lift (𝟙 D) (SSet.const coherentIso.x₁) ≫ K = g ≫ (activeSubcomplex p).ι :=
    LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let i : D ⟶ D ⊗ coherentIso.{u} := lift (𝟙 D) (SSet.const coherentIso.x₀)
  have : Mono i := mono_of_mono_fac (CartesianMonoidalCategory.lift_fst _ _ : i ≫ fst D _ = 𝟙 D)
  have : HasLiftingProperty i (activeSubcomplex p).ι := categoricalFibrations_activeSubcomplex_ι p _
    ⟨this, coherentIso.categoricalEquivalence_cylinder_endpoint D coherentIso.x₀⟩
  let sq : CommSq f i (activeSubcomplex p).ι K := ⟨h₀.symm⟩
  refine ⟨sq.lift, sq.fac_left, ?_⟩
  rw [← cancel_mono (activeSubcomplex p).ι, Category.assoc, sq.fac_right, h₁]

/-- Two maps to the active subcomplex are homotopic if their composites with the inclusion are
homotopic. -/
theorem areHomotopic_of_comp_activeSubcomplex_ι {D : SSet.{u}}
    {f g : D ⟶ (activeSubcomplex p : SSet.{u})}
    (h : AreHomotopic (f ≫ (activeSubcomplex p).ι) (g ≫ (activeSubcomplex p).ι)) :
    AreHomotopic f g := by
  obtain ⟨K, h₀, h₁⟩ := exists_coherentCylinder_active h
  have : InnerFibration (activeSubcomplex p).ι := innerFibration_activeSubcomplex p
  have : (activeSubcomplex p : SSet.{u}).Quasicategory :=
    quasicategory_of_innerFibration (activeSubcomplex p).ι
  exact (areHomotopic_iff_areLeftHomotopic f g).2 ⟨coherentIsoCylinder D, K, h₀, h₁⟩

end Active

variable {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

/-- The property to be a weak operadic colimit cone relative to an inner fibration is invariant
under equivalence of cones. -/
theorem isWeakOperadicColimit_iff_of_areHomotopic [InnerFibration q] {K : SSet.{u}}
    {p₀ p₁ : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})}
    (h : AreHomotopic (p₀ ≫ (activeSubcomplex (q ≫ r)).ι)
      (p₁ ≫ (activeSubcomplex (q ≫ r)).ι)) :
    isWeakOperadicColimit r q p₀ ↔ isWeakOperadicColimit r q p₁ := by
  have : InnerFibration (activeSubcomplex (q ≫ r)).ι := innerFibration_activeSubcomplex (q ≫ r)
  have : InnerFibration (activeSubcomplex r).ι := innerFibration_activeSubcomplex r
  have : (activeSubcomplex (q ≫ r) : SSet.{u}).Quasicategory :=
    quasicategory_of_innerFibration (activeSubcomplex (q ≫ r)).ι
  have : (activeSubcomplex r : SSet.{u}).Quasicategory :=
    quasicategory_of_innerFibration (activeSubcomplex r).ι
  have : InnerFibration (activeMap (pX := q ≫ r) (pY := r) q rfl) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (isPullback_activeSubcomplex r q) (mem_innerFibrations q))
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_active h
  let A := simplicialJoin K (Δ[0] : SSet.{u})
  let k : K ⟶ A := simplicialJoinInl K (Δ[0] : SSet.{u})
  let j : K ⊗ coherentIso.{u} ⟶ A ⊗ coherentIso.{u} := k ▷ _
  have : Mono k := LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  have : Mono j := ⟨fun a b hab ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · rw [← cancel_mono k]
      simpa [j] using congrArg (· ≫ fst _ _) hab
    · simpa [j] using congrArg (· ≫ CartesianMonoidalCategory.snd _ _) hab⟩
  have key (v : coherentIso.{u} _⦋0⦌) :
      trivialKanFibrations (restrictedUnder j H (activeMap q rfl) (fiberOneSubcomplex (q ≫ r)).ι) ↔
        isWeakOperadicColimit r q (lift (𝟙 A) (SSet.const v) ≫ H) := by
    rw [isWeakOperadicColimit_iff_restrictedUnder]
    let i (B : SSet.{u}) : B ⟶ B ⊗ coherentIso.{u} := lift (𝟙 B) (SSet.const v)
    have hi (B : SSet.{u}) : Mono (i B) :=
      mono_of_mono_fac (CartesianMonoidalCategory.lift_fst _ _ : i B ≫ fst B _ = 𝟙 B)
    have hB (B : SSet.{u}) : IsRightAnodyne (i B) := isRightAnodyne_coherentIso_endpoint B v
    exact restrictedUnder_iff_of_square k j (i K) (i A)
      (by apply CartesianMonoidalCategory.hom_ext <;> simp [i, j, SSet.comp_const]) H
      (activeMap q rfl) (fiberOneSubcomplex (q ≫ r)).ι
      (trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne _
        (hB K) _ _)
      (trivialKanFibrations_simplicialUndercategoryRestrict _ (hB A) H)
      (trivialKanFibrations_simplicialUndercategoryRestrict _ (hB A) _)
  rw [← h₀, ← h₁, ← key, ← key]

end

end HigherAlgebra.Monoidal.RelativeTensorFunctor
