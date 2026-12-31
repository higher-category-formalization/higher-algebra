module

public import HigherAlgebra.Operad.CompatibleLocalization
public import HigherAlgebra.Operad.FiberwiseClass
public import HigherAlgebra.Quasicategory.FiberFullSubcategory
public import HigherAlgebra.Stable.ExactInEachVariable
public import HigherAlgebra.Stable.TStructure
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherAlgebra.Localization.FullyFaithfulRestriction
import HigherAlgebra.Localization.ProductTests
import HigherAlgebra.Operad.StableTensorFunctor
import HigherAlgebra.Operad.TensorFunctorComparison
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Stable.ExactTruncation
import HigherAlgebra.Stable.TExactFunctor
import HigherAlgebra.Stable.TruncationExchange
import HigherAlgebra.Stable.TruncationFunctors
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter7.SheafStalks

/-!
# Truncations and the operations of a coCartesian fibration of ∞-operads

Let `r : O ⟶ N(Fin∗)` be an ∞-operad and `p : X ⟶ O` a coCartesian fibration of ∞-operads. Suppose
that the fibers of `p` over the objects `T` over `⟨1⟩` are stable, with t-structures given by
classes `A T` and `B T`, that some tensor functor for each operation is exact in each variable, and
that some tensor functor carries families of objects of the classes `A` to objects of these classes.
Let `P` be a class of objects of `X` whose objects over `T` are those of `A T`, and suppose that the
restriction of `p` to the full subcategory on `P` is again a coCartesian fibration of ∞-operads and
that the inclusion preserves coCartesian edges.

A truncation functor of the fiber of `X` over `T` restricts to the fiber of the full subcategory
(`exists_comp_baseChangeMap_ι_eq_truncation`), and the restriction is a localization functor
(`isLocalizationEndofunctor_of_truncation`). We show that the family of the restrictions is
compatible with the operations of the full subcategory (`isCompatibleFamily_of_truncation`).

For the last statement it is enough to change one variable at a time. If the other variables are
constant with values in the classes `A`, then a tensor functor of `p` is an exact functor of the
remaining variable that carries `A` to `A`. Such a functor preserves the edges inverted by the
truncations.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory HigherAlgebra.Stable HomotopicalAlgebra Limits
  Opposite SSet
open HigherAlgebra.FinitePointed (allToOne)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  IsLocalizationEndofunctor IsQuasicategoryLeftAdjoint baseChangeMap essentialImageProperty
  fullSubcategory)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X O : SSet.{u}} {p : X ⟶ O} {P : ObjectProperty X.HomotopyCategory}

/-! ### Truncations of one fiber -/

section

variable [InnerFibration p] {T : O _⦋0⦌} {A B : ObjectProperty (strictFiber p T).HomotopyCategory}

/-- There is a truncation functor of the fiber over `T` that restricts to the fiber of the full
subcategory on `P`. -/
theorem exists_comp_baseChangeMap_ι_eq_truncation (hC : IsStable (strictFiber p T))
    (hT : IsTStructure A B) (hP : ∀ c : (strictFiber p T) _⦋0⦌,
      P (HomotopyCategory.mk ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) c)) ↔
        A (HomotopyCategory.mk c)) (n : ℤ) :
    ∃ (τ : strictFiber ((fullSubcategory X P).ι ≫ p) T ⟶
        strictFiber ((fullSubcategory X P).ι ≫ p) T)
      (t : strictFiber p T ⟶ (fullSubcategory (strictFiber p T) (shift B n) : SSet.{u})),
      IsQuasicategoryLeftAdjoint t (fullSubcategory (strictFiber p T) (shift B n)).ι ∧
        τ ≫ baseChangeMap rfl (SSet.const T) = baseChangeMap rfl (SSet.const T) ≫ t ≫
          (fullSubcategory (strictFiber p T) (shift B n)).ι := by
  have := quasicategory_strictFiber (p := p) T
  obtain ⟨t, ht⟩ := (hT.isTruncationPair_add_one hC n).isReflectiveSubcategory hC
  have h := hT.isTruncationPair hC 0
  rw [shift_zero hC hT.1] at h
  obtain ⟨τ, hτ⟩ := exists_comp_baseChangeMap_ι (P := P)
    (baseChangeMap rfl (SSet.const T) ≫ t ≫
      (fullSubcategory (strictFiber p T) (shift B n)).ι) fun c ↦ (hP _).2
        (h.left_app_leftAdjoint hC ((le_total _ _).imp (hT.shift_right_mono hC ·)
          (hT.shift_right_mono hC ·)) ht ((hP _).1 (prop_baseChangeMap_ι c)))
  exact ⟨τ, t, ht, hτ⟩

/-- The restriction of a truncation functor to the fiber of the full subcategory on `P` is a
localization functor. Its essential image consists of the truncated objects. -/
theorem isLocalizationEndofunctor_of_truncation (hC : IsStable (strictFiber p T))
    (hT : IsTStructure A B) {n : ℤ} {τ : strictFiber ((fullSubcategory X P).ι ≫ p) T ⟶
      strictFiber ((fullSubcategory X P).ι ≫ p) T}
    {t : strictFiber p T ⟶ (fullSubcategory (strictFiber p T) (shift B n) : SSet.{u})}
    (ht : IsQuasicategoryLeftAdjoint t (fullSubcategory (strictFiber p T) (shift B n)).ι)
    (hτ : τ ≫ baseChangeMap rfl (SSet.const T) = baseChangeMap rfl (SSet.const T) ≫ t ≫
      (fullSubcategory (strictFiber p T) (shift B n)).ι) :
    IsLocalizationEndofunctor τ ∧ ∀ c, essentialImageProperty τ (HomotopyCategory.mk c) ↔
      shift B n (HomotopyCategory.mk ((baseChangeMap rfl (SSet.const T)).app (op ⦋0⦌) c)) := by
  have := quasicategory_strictFiber (p := p) T
  have : InnerFibration ((fullSubcategory X P).ι ≫ p) := innerFibration_fullSubcategory_ι_comp
  have := quasicategory_strictFiber (p := (fullSubcategory X P).ι ≫ p) T
  have := isClosedUnderIsomorphisms_shift hC hT.2.1 n
  exact Localization.isLocalizationEndofunctor_of_comp_isFullyFaithful
    (isFullyFaithful_baseChangeMap_ι T) ht hτ

end

/-! ### Compatibility with the operations -/

/-- The map from a factor to the product that is constant in the other variables. -/
private theorem exists_section {J : Type u} {C : J → SSet.{u}} (j : J) (c : ∀ i, (C i) _⦋0⦌) :
    ∃ s : C j ⟶ ∏ᶜ C, s ≫ Pi.π C j = 𝟙 _ ∧ ∀ i, i ≠ j → s ≫ Pi.π C i = SSet.const (c i) := by
  classical
  refine ⟨Pi.lift fun i ↦ if h : i = j then eqToHom (congrArg C h.symm) else SSet.const (c i), ?_,
    fun i hi ↦ ?_⟩
  · rw [Limits.Pi.lift_comp_π]
    exact dite_eq_left rfl
  · rw [Limits.Pi.lift_comp_π]
    exact dite_eq_right hi

/-- The truncations of the objects of the classes `A T` are compatible with the operations. -/
theorem isCompatibleFamily_of_truncation [X.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}}
    (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r))
    (hp' : IsCocartesianFibration ((fullSubcategory X P).ι ≫ p))
    (hq' : IsInfinityOperad (((fullSubcategory X P).ι ≫ p) ≫ r))
    (hι : ∀ e : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u}),
      IsCocartesianEdge ((fullSubcategory X P).ι ≫ p) e →
        IsCocartesianEdge p (e ≫ (fullSubcategory X P).ι))
    {A B : ∀ T : O _⦋0⦌, ObjectProperty (strictFiber p T).HomotopyCategory}
    (hP : ∀ T, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      ∀ c : (strictFiber p T) _⦋0⦌, P (HomotopyCategory.mk
        ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) c)) ↔ A T (HomotopyCategory.mk c))
    (hS : ∀ T, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      IsStable (strictFiber p T) ∧ IsTStructure (A T) (B T))
    (hE : ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
      (g : ∀ i, Edge T (T' i)) (f : Edge T U), IsDirectSum r T' T g → EdgeOver r f (allToOne N) →
        ∃ G, IsTensorFunctor p g f G ∧ IsExactInEachVariable G)
    (hA : IsFiberwiseStable r p A) (n : ℤ)
    {τ : ∀ T : O _⦋0⦌, strictFiber ((fullSubcategory X P).ι ≫ p) T ⟶
      strictFiber ((fullSubcategory X P).ι ≫ p) T}
    (hτ : ∀ T, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      ∃ t : strictFiber p T ⟶ (fullSubcategory (strictFiber p T) (shift (B T) n) : SSet.{u}),
        IsQuasicategoryLeftAdjoint t (fullSubcategory (strictFiber p T) (shift (B T) n)).ι ∧
          τ T ≫ baseChangeMap rfl (SSet.const T) = baseChangeMap rfl (SSet.const T) ≫ t ≫
            (fullSubcategory (strictFiber p T) (shift (B T) n)).ι) :
    IsCompatibleFamily r ((fullSubcategory X P).ι ≫ p) τ := by
  have : InnerFibration p :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : InnerFibration ((fullSubcategory X P).ι ≫ p) := innerFibration_fullSubcategory_ι_comp
  have qf := quasicategory_strictFiber (p := p)
  have qf' := quasicategory_strictFiber (p := (fullSubcategory X P).ι ≫ p)
  let i (T : O _⦋0⦌) : strictFiber ((fullSubcategory X P).ι ≫ p) T ⟶ strictFiber p T :=
    baseChangeMap rfl (SSet.const T)
  intro N T' T U g f hg hf
  have hT' (j) := (hg.2 j).1.target
  have hU := hf.target
  obtain ⟨G', hG'⟩ := hr.exists_isTensorFunctor hp' hq' hg f
  obtain ⟨G, hG, hGe⟩ := hE N T' T U g f hg hf
  obtain ⟨G₁, hG₁, hGA⟩ := hA N T' T U g f hg hf
  obtain ⟨t, ht, htτ⟩ := hτ U hU
  refine ⟨G', hG', ?_⟩
  simp only [Category.assoc]
  refine (Localization.invertsFamilies_iff_oneVariable (fun j ↦ τ (T' j)) (G' ≫ τ U)).2
    fun j k hk hj ↦ ?_
  -- Only the variable `j` changes. The values of the other variables are the objects `c l`.
  rw [← isEquivalenceEdge_comp_baseChangeMap_ι_iff, Category.assoc, Category.assoc, htτ,
    ← Category.assoc G', ← Category.assoc]
  refine (HigherToposTheory.isEquivalenceEdge_iff_of_areHomotopic
    (((hG'.areHomotopic_comp_baseChangeMap hr hp hp' hq' rfl hι hg hG).comp_left
      (Pi.lift k)).comp_right (t ≫ (fullSubcategory _ _).ι))).2 ?_
  let c (l) : (strictFiber p (T' l)) _⦋0⦌ :=
    (i (T' l)).app (op ⦋0⦌) ((k l).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  have hc (l) : A (T' l) (HomotopyCategory.mk (c l)) :=
    (hP _ (hT' l) _).1 (prop_baseChangeMap_ι _)
  obtain ⟨s, hs, hs'⟩ := exists_section (C := fun l ↦ strictFiber p (T' l)) j c
  have hks : Pi.lift k ≫ Limits.Pi.map (fun l ↦ i (T' l)) = (k j ≫ i (T' j)) ≫ s := by
    refine Limits.Pi.hom_ext _ _ fun l ↦ ?_
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc]
    by_cases hl : l = j
    · subst hl
      rw [hs, Category.comp_id]
    · obtain ⟨d, hd⟩ := hk l hl
      rw [hs' l hl, SSet.comp_const, hd, SSet.const_comp]
      refine congrArg SSet.const (congrArg _ ?_)
      rw [hd]
      simp [SSet.const]
  have hsA (x : (strictFiber p (T' j)) _⦋0⦌) (hx : A (T' j) (HomotopyCategory.mk x)) :
      A U (HomotopyCategory.mk ((s ≫ G).app (op ⦋0⦌) x)) := by
    obtain ⟨e⟩ := hG₁.nonempty_iso_app hr hp hq hg hG (s.app (op ⦋0⦌) x)
    refine (hS U hU).2.1.of_iso e (hGA _ fun l ↦ ?_)
    by_cases hl : l = j
    · subst hl
      exact (congrArg (fun F : strictFiber p (T' l) ⟶ strictFiber p (T' l) ↦
        A (T' l) (HomotopyCategory.mk (F.app (op ⦋0⦌) x))) hs).mpr hx
    · refine (congrArg (fun F : strictFiber p (T' j) ⟶ strictFiber p (T' l) ↦
        A (T' l) (HomotopyCategory.mk (F.app (op ⦋0⦌) x))) (hs' l hl)).mpr ?_
      simpa [SSet.const] using hc l
  obtain ⟨t', ht', htτ'⟩ := hτ _ (hT' j)
  have hkj : IsEquivalenceEdge ((k j ≫ i (T' j)) ≫ t' ≫ (fullSubcategory _ _).ι) := by
    rw [Category.assoc, ← htτ', ← Category.assoc]
    exact (isEquivalenceEdge_comp_baseChangeMap_ι_iff _).2 hj
  obtain ⟨hSj, hAj⟩ := hS _ (hT' j)
  obtain ⟨hSU, hAU⟩ := hS U hU
  have hF := hGe j s hs fun l hl ↦ ⟨_, hs' l hl⟩
  rw [← Category.assoc (Pi.lift k), hks, Category.assoc (k j ≫ _)]
  exact hF.isEquivalenceEdge_comp_leftAdjoint hSj hSU (hAj.isTruncationPair_add_one hSj n)
    (hAU.isTruncationPair_add_one hSU n) (fun x ↦ (restrictsTo_iff_map_objects _ _ _).1
      ((restrictsTo_suspension_shifts_iff hSj hSU hF _ _).1
        (fun X ↦ hsA (HomotopyCategory.objEquiv X)) (n + 1)) (HomotopyCategory.mk x)) ht' ht hkj

end HigherAlgebra.Operad
