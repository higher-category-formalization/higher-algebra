module

public import HigherAlgebra.Stable.LeftCompletionFunctor
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Stable.ConstantDiagrams
import HigherAlgebra.Stable.FullSubcategory
import HigherAlgebra.Stable.FunctorCategory
import HigherAlgebra.Stable.LeftCompletionComparison
import HigherAlgebra.Stable.SequentialLimits
import HigherAlgebra.Stable.TruncationFunctors

/-!
# Left complete t-structures

Let `C` be a stable quasicategory with a t-structure, and suppose that `C` has countable products
and that `C≥0` is closed under them. We prove that `C` is left complete if and only if every object
that lies in `C≥n` for all `n` is zero.

If `C` is left complete, then an object that lies in `C≥n` for all `n` has zero truncations, so its
image in the left completion is zero. Conversely, assume the condition on the objects. The countable
products give limits of diagrams indexed by the integers. If `F` is a diagram such that `F m` lies
in `C≥k` for all small `m`, then its limit lies in `C≥k-1`. So the limit of `F` is zero if this
holds for every `k`. It remains to show that the maps from the limit `x` of a tower `y` to the
objects `y n` are the truncations `τ≤-n`. Let `w` be the cofiber of the map from the
constant diagram on `x` to `y`. The limit of `w` is zero, and the maps `w m ⟶ w n` have cofibers in
`C≥2-n`. The diagram
`m ↦ w (min m n)` also has limit zero, so `w n` is the limit of the cofibers of the maps
`w (min m n) ⟶ w n`, and it lies in `C≥1-n`. From this it follows that `w n` lies in `C≥2-n`, and
the fiber of `x ⟶ y n` lies in `C≥1-n`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open HigherToposTheory.WeakExponentialLimit (constantDiagrams)
open HigherAlgebra.Nerve HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero)
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}

omit [C.Quasicategory] in
private theorem reindexDiagram_id_app (x : ((ihom intNerve.{u}).obj C) _⦋0⦌) :
    (reindexDiagram C id monotone_id).app (op ⦋0⦌) x = x := by
  rw [reindexDiagram, intMap_id, pre_id]
  rfl

omit [C.Quasicategory] in
private theorem reindexDiagram_const_app (n : ℤ) (x : ((ihom intNerve.{u}).obj C) _⦋0⦌) :
    (reindexDiagram C (fun _ ↦ n) monotone_const).app (op ⦋0⦌) x =
      (constantDiagrams intNerve C).app (op ⦋0⦌) (towerValue x n) := by
  rw [← evalAtVertex_constantDiagrams, NatTrans.comp_app, ConcreteCategory.comp_apply,
    evalAtVertex_app_eq_towerValue]

/-- For monotone functions `v ≤ w` there is a fiber sequence `x (v n) ⟶ x (w n) ⟶ r n`, natural in
`n`. -/
private theorem exists_hasFiberSequence_reindexDiagram (hC : IsStable C) (v w : ℤ → ℤ)
    (hv : Monotone v) (hw : Monotone w) (h : ∀ n, v n ≤ w n)
    {x y y' : ((ihom intNerve.{u}).obj C) _⦋0⦌}
    (hy : (reindexDiagram C v hv).app (op ⦋0⦌) x = y)
    (hy' : (reindexDiagram C w hw).app (op ⦋0⦌) x = y') :
    ∃ (r : ((ihom intNerve.{u}).obj C) _⦋0⦌) (a : Edge y y') (b : Edge y' r),
      HasFiberSequence a b ∧
      ∀ n, Nonempty (mk (towerValue r n) ≅ mk ((hC.stepCofiber (h n)).app (op ⦋0⦌) x)) := by
  have hE := hC.functorCategory intNerve.{u}
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  subst hy hy'
  obtain ⟨η, hη⟩ := exists_homotopy_reindexDiagram C v w hv hw h
  obtain ⟨r, g, hg⟩ := hE.exists_hasFiberSequence_right (homEdge η x)
  refine ⟨r, _, g, hg, fun n ↦ ?_⟩
  obtain ⟨g', hg'⟩ := hC.exists_hasFiberSequence_stepCofiber (h n) x
  rw [← evalAtVertex_app_eq_towerValue]
  refine (hg.map (isExact_evalAtVertex hC (intVertex n))).nonempty_iso_last hC hg'
    (SSet.yonedaEquiv.symm.injective ?_)
  rw [yonedaEquiv_symm_edge_map, homEdge_yoneda, Category.assoc, hη]

/-- The existence of limits of sequences, with the bound for the class `P`. -/
private abbrev HasSequentialLimits (P : ObjectProperty C.HomotopyCategory) : Prop :=
  ∀ F : ((ihom intNerve.{u}).obj C) _⦋0⦌,
    ∃ (x : C _⦋0⦌) (e : Edge ((constantDiagrams intNerve C).app (op ⦋0⦌) x) F),
      IsUniversalConstant e ∧ ∀ N : ℤ, (∀ m, m ≤ N → P (mk (towerValue F m))) → shift P (-1) (mk x)

/-- A diagram whose values become arbitrarily connective at small integers has no nonzero maps from
constant diagrams. -/
private theorem subsingleton_hom_of_connective (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms)
    (H : HasSequentialLimits P) (hz : ∀ x : C _⦋0⦌, (∀ n, shift P n (mk x)) → IsZero C x)
    {F : ((ihom intNerve.{u}).obj C) _⦋0⦌}
    (hF : ∀ k, ∃ N, ∀ m, m ≤ N → shift P k (mk (towerValue F m))) (z : C _⦋0⦌) :
    Subsingleton (mk ((constantDiagrams intNerve C).app (op ⦋0⦌) z) ⟶ mk F) := by
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨x, e, he, -⟩ := H F
  have hx : IsZero C x := hz x fun n ↦ by
    obtain ⟨N, hN⟩ := hF (n + 1)
    have := he.shift_of_le hC hP H hN
    rwa [add_sub_cancel_right] at this
  have hx' := (isExact_constantDiagrams intNerve hC).isZero_app hx
  refine ⟨fun φ ψ ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := (he z).2 φ
  obtain ⟨ψ, rfl⟩ := (he z).2 ψ
  exact congrArg (· ≫ homMk e) (hom_ext_of_isZero_right hx' φ ψ)

/-- Let `w` be a diagram without nonzero maps from constant diagrams such that the maps `w m ⟶ w n`
have cofibers in `P[2-n]`. Then the diagram `m ↦ w (min m n)` also has no nonzero maps from constant
diagrams. -/
private theorem subsingleton_hom_reindexDiagram_min (hC : IsStable C) (h : IsTStructure P Q)
    (H : HasSequentialLimits P) (hz : ∀ x : C _⦋0⦌, (∀ n, shift P n (mk x)) → IsZero C x)
    {w : ((ihom intNerve.{u}).obj C) _⦋0⦌}
    (hw : ∀ z, Subsingleton (mk ((constantDiagrams intNerve C).app (op ⦋0⦌) z) ⟶ mk w))
    (hw' : cofiberShift hC P 2 (mk w)) (n : ℤ) (hv : Monotone fun m : ℤ ↦ min m n) (z : C _⦋0⦌) :
    Subsingleton (mk ((constantDiagrams intNerve C).app (op ⦋0⦌) z) ⟶
      mk ((reindexDiagram C (fun m ↦ min m n) hv).app (op ⦋0⦌) w)) := by
  have hE := hC.functorCategory intNerve.{u}
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [cofiberShift_iff] at hw'
  obtain ⟨r, a, b, hab, hr⟩ := exists_hasFiberSequence_reindexDiagram hC _ id hv monotone_id
    (fun m ↦ min_le_left m n) (Eq.refl _) (reindexDiagram_id_app w)
  have hr' := subsingleton_hom_of_connective hC h.1 H hz (F := r) fun k ↦ ⟨2 - k, fun m hm ↦
    (isClosedUnderIsomorphisms_shift hC h.1 k).of_iso (hr m).some.symm
      (h.shift_le_shift hC (show k ≤ 2 - m by omega) _ (hw' _ m _))⟩
  obtain ⟨d, k, hk, hs⟩ := hab.exists_rotate_back hE
  obtain ⟨z', hz'⟩ := hC.exists_isSuspension z
  exact hk.subsingleton_hom ((hz'.map hC hE
    (isExact_constantDiagrams _ hC)).subsingleton_hom_left hE hs (hr' z')) (hw z)

/-- Let `w` be a diagram without nonzero maps from constant diagrams. If the maps `w m ⟶ w n` have
cofibers in `P[2-n]`, then `w n` lies in `P[1-n]`. -/
private theorem shift_towerValue (hC : IsStable C) (h : IsTStructure P Q)
    (H : HasSequentialLimits P) (hz : ∀ x : C _⦋0⦌, (∀ n, shift P n (mk x)) → IsZero C x)
    {w : ((ihom intNerve.{u}).obj C) _⦋0⦌}
    (hw : ∀ z, Subsingleton (mk ((constantDiagrams intNerve C).app (op ⦋0⦌) z) ⟶ mk w))
    (hw' : cofiberShift hC P 2 (mk w)) (n : ℤ) : shift P (1 - n) (mk (towerValue w n)) := by
  have hE := hC.functorCategory intNerve.{u}
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hv : Monotone fun m : ℤ ↦ min m n := monotone_id.min monotone_const
  have hv' := subsingleton_hom_reindexDiagram_min hC h H hz hw hw' n hv
  rw [cofiberShift_iff] at hw'
  -- The object `w n` is the limit of the cofibers of the maps `w (min m n) ⟶ w n`.
  obtain ⟨r, a, b, hab, hr⟩ := exists_hasFiberSequence_reindexDiagram hC _ (fun _ ↦ n) hv
    monotone_const (fun m ↦ min_le_right m n) (Eq.refl _) (reindexDiagram_const_app n w)
  obtain ⟨c, l, hl, hs⟩ := hab.exists_rotate hE
  have hb : IsUniversalConstant b := .of_hasFiberSequence hC
    (fun F ↦ (H F).imp fun _ ↦ Exists.imp fun _ h ↦ h.1) hl fun z ↦ by
      obtain ⟨z', hz'⟩ := hC.exists_isSuspension_left z
      exact ((hz'.map hC hE (isExact_constantDiagrams _ hC)).subsingleton_hom_iff hE hs).2 (hv' z')
  have := hb.shift_of_le hC h.1 H (k := 2 - n) (N := 0) fun m _ ↦
    (isClosedUnderIsomorphisms_shift hC h.1 _).of_iso (hr m).some.symm (hw' _ n _)
  rwa [show 2 - n - 1 = 1 - n by ring] at this

/-- Let `w` be a diagram without nonzero maps from constant diagrams. If the maps `w m ⟶ w n` have
cofibers in `P[2-n]`, then `w n` lies in `P[2-n]`. -/
private theorem diagonalShift_of_cofiberShift (hC : IsStable C) (h : IsTStructure P Q)
    (H : HasSequentialLimits P) (hz : ∀ x : C _⦋0⦌, (∀ n, shift P n (mk x)) → IsZero C x)
    {w : ((ihom intNerve.{u}).obj C) _⦋0⦌}
    (hw : ∀ z, Subsingleton (mk ((constantDiagrams intNerve C).app (op ⦋0⦌) z) ⟶ mk w))
    (hw' : cofiberShift hC P 2 (mk w)) : diagonalShift P 2 (mk w) := by
  refine diagonalShift_iff.2 fun n ↦ ?_
  obtain ⟨g, hg⟩ := hC.exists_hasFiberSequence_stepCofiber (sub_one_lt n).le w
  refine h.shift_middle hC hg ?_ ((cofiberShift_iff hC).1 hw' _ n _)
  rw [show 2 - n = 1 - (n - 1) by ring]
  exact shift_towerValue hC h H hz hw hw' (n - 1)

/-- **Limits of towers.** Every tower `y` receives a map from a constant diagram whose value at each
`n` is a localization with respect to `Q[-n]`. -/
private theorem exists_edge_tower (hC : IsStable C) (h : IsTStructure P Q)
    (H : HasSequentialLimits P) (hz : ∀ x : C _⦋0⦌, (∀ n, shift P n (mk x)) → IsZero C x)
    {y : ((ihom intNerve.{u}).obj C) _⦋0⦌} (hy : y ∈ (leftCompletion Q).obj (op ⦋0⦌)) :
    ∃ (x : C _⦋0⦌) (e : Edge ((constantDiagrams intNerve C).app (op ⦋0⦌) x) y),
      ∀ n : ℤ, IsLocalizationMorphism (shift Q (-n))
        (SSet.yonedaEquiv.symm (e.map (evalAtVertex (intVertex n) C)).edge) := by
  have hE := hC.functorCategory intNerve.{u}
  have : ((ihom intNerve.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨hy, hy'⟩ := (mem_leftCompletion_iff hC h y).1 hy
  obtain ⟨x, e, he, -⟩ := H y
  obtain ⟨w, g, hg⟩ := hE.exists_hasFiberSequence_right e
  have hx : cofiberShift hC P 1 (mk ((constantDiagrams intNerve C).app (op ⦋0⦌) x)) := by
    rw [constantDiagrams_app]
    exact h.cofiberShift_const hC 1 x
  have hw := diagonalShift_iff.1 (diagonalShift_of_cofiberShift hC h H hz (he.subsingleton_hom hC
    (fun F ↦ (H F).imp fun _ ↦ Exists.imp fun _ h ↦ h.1) hg) (h.cofiberShift_last hC hg hx hy'))
  refine ⟨x, e, fun n ↦ ?_⟩
  obtain ⟨d, k, hk, hs⟩ := (hg.map (isExact_evalAtVertex hC (intVertex n))).exists_rotate_back hC
  refine (h.isTruncationPair_add_one hC (-n)).isLocalizationMorphism hC hk ?_ ?_
  · refine (hs.shift_one_iff hC (isClosedUnderIsomorphisms_shift hC h.1 _)).1 ?_
    rw [shift_shift hC h.1, evalAtVertex_app_eq_towerValue, show -n + 1 + 1 = 2 - n by ring]
    exact hw n
  · rw [evalAtVertex_app_eq_towerValue, ← zero_sub]
    exact diagonalShift_iff.1 hy n

/-- **Criterion for left completeness.** Let `C` be a stable quasicategory with a t-structure such
that `C` has countable products and `C≥0` is closed under them. Then `C` is left complete if and
only if every object that lies in `C≥n` for all `n` is zero. -/
theorem IsTStructure.isLeftComplete_iff (hC : IsStable C) (h : IsTStructure P Q)
    (hp : ∀ (J : Type u) [Countable J] (q : (SimplicialObject.const (Type u)).obj J ⟶ C),
      ∃ p : simplicialJoin (Δ[0] : SSet.{u}) ((SimplicialObject.const (Type u)).obj J) ⟶ C,
        IsLimitDiagram p ∧ simplicialJoinInr _ _ ≫ p = q)
    (hP : ∀ (J : Type u) [Countable J]
      (p : simplicialJoin (Δ[0] : SSet.{u}) ((SimplicialObject.const (Type u)).obj J) ⟶ C),
      IsLimitDiagram p → SSet.Subcomplex.range (simplicialJoinInr _ _ ≫ p) ≤ fullSubcategory C P →
        SSet.Subcomplex.range p ≤ fullSubcategory C P) :
    IsLeftComplete Q ↔ ∀ x : C _⦋0⦌, (∀ n, shift P n (mk x)) → IsZero C x := by
  constructor
  · rintro ⟨θ, hθ, he⟩ x hx
    have : (leftCompletion Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    refine (isZero_app_iff_of_categoricalEquivalences he x).1
      (isZero_of_isZero_fullSubcategory_ι ((isZero_functionSpace_iff hC _).2 fun k ↦ ?_))
    obtain ⟨n, rfl⟩ : ∃ n, intVertex n = k := ⟨_, intVertex_level k⟩
    rw [evalAtVertex_app_eq_towerValue]
    obtain ⟨e, he⟩ := hθ.exists_edge x n
    obtain ⟨a, k, hk⟩ := hC.exists_hasFiberSequence_left e
    have hp := h.isTruncationPair_add_one hC (-n)
    exact hC.isZero_of_subsingleton (hp.subsingleton_hom
      (h.shift_last hC hk (hp.left_of_isLocalizationMorphism hC hk he) (hx _) |>
        h.shift_le_shift hC (Int.le_add_one le_rfl) _) he.prop_target)
  · intro hz
    have H : HasSequentialLimits P := h.exists_edge_constantDiagrams hC hp hP
    obtain ⟨θ, hθ⟩ := h.exists_isLeftCompletionFunctor hC
    refine ⟨θ, hθ, hθ.categoricalEquivalences hC h (fun c z r hr ↦ ?_)
      fun y ↦ exists_edge_tower hC h H hz⟩
    refine subsingleton_hom_of_connective hC h.1 H hz (fun k ↦ ⟨c - k, fun m hm ↦ ?_⟩) z
    exact h.shift_le_shift hC (by omega) _ (diagonalShift_iff.1 hr m)

end HigherAlgebra.Stable
