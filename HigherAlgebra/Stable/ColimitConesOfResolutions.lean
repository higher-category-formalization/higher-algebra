module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherAlgebra.Stable.FiberSequences
public import HigherAlgebra.Stable.TStructure
import HigherAlgebra.Limits.EquivalencesOnMaps
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Stable.ColimitConesOfFiberSequences
import HigherAlgebra.Stable.ConnectiveColimits
import HigherAlgebra.Stable.HomExactness
import HigherAlgebra.Stable.PointwiseSuspension
import HigherAlgebra.Stable.SuspensionLoopClass
-- For the private theorem `isZero_of_isEquivalenceEdge`.
import all HigherAlgebra.Stable.Towers
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Cones with connective resolutions are colimit cones

Let `C` be a stable quasicategory with a t-structure, such that only zero objects are in
`shift C≥0 n` for all `n`. Let `𝓚` be a class of cones of the same shape with values in `C≥0`.
Suppose that each cone `B` in `𝓚` is the last term of a fiber sequence `A ⟶ X ⟶ B` of cones, where
`A` is in `𝓚` and `X` is a colimit cone. Then all cones in `𝓚` are colimit cones.

For the proof we look at the cones `G` that are zero on the base and whose value at the cone point
is in `shift C≤0 (n - 1)`. We show by induction on `n` that there is only one map from a cone in
`𝓚` to such a `G`. There is only one map from a colimit cone to `G`. So the maps from `B` to `G` are
the maps from `A` to the loop object of `G`. Now let `W` be the cofiber of the map from the colimit
cone `L` on the base of `B` to `B`. It follows that `W` is in `shift C≥0 n` for all `n`. So `W` is
zero, and `B` is isomorphic to `L`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsZero)
open HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

section TruncationPairs

variable {C : SSet.{u}} [C.Quasicategory] {a x b t : C _⦋0⦌} {f : Edge a x} {g : Edge x b}

/-- There is only one map from the middle term of a fiber sequence to `t` if this is true for the
outer terms. -/
private theorem subsingleton_hom_of_left (hC : IsStable C) (h : HasFiberSequence f g)
    (h₀ : Subsingleton (mk a ⟶ mk t)) (h₁ : Subsingleton (mk b ⟶ mk t)) :
    Subsingleton (mk x ⟶ mk t) := by
  obtain ⟨-, ⟨_⟩⟩ := hC.hasFiniteProducts_and_nonempty_preadditive
  refine ⟨fun φ ψ ↦ ?_⟩
  have key (φ : mk x ⟶ mk t) : φ = 0 := by
    obtain ⟨χ, rfl⟩ := h.exists_eq_comp hC (h₀.elim (homMk f ≫ φ) 0)
    rw [h₁.elim χ 0, comp_zero]
  rw [key φ, key ψ]

/-- The zero objects, as a class of objects of the homotopy category. -/
private abbrev zeroObjects (C : SSet.{u}) : ObjectProperty C.HomotopyCategory := fun X ↦
  IsZero C (SSet.HomotopyCategory.objEquiv X)

private theorem isClosedUnderIsomorphisms_zeroObjects :
    (zeroObjects C).IsClosedUnderIsomorphisms where
  of_iso i h := isZero_of_nonempty_iso h ⟨i⟩

/-- The zero objects and all objects form a truncation pair. -/
private theorem isTruncationPair_zero_top (hC : IsStable C) :
    IsTruncationPair (zeroObjects C) ⊤ where
  isClosedUnderIsomorphisms_left := isClosedUnderIsomorphisms_zeroObjects
  isClosedUnderIsomorphisms_right := ⟨fun _ _ ↦ trivial⟩
  left_of_isSuspension h hx := h.isZero hC hx
  right_of_isSuspension _ _ := trivial
  subsingleton_hom hx _ := ⟨hom_ext_of_isZero_left hx⟩
  exists_hasFiberSequence x := by
    obtain ⟨z, hz⟩ := hC.1
    obtain ⟨f⟩ := nonempty_edge_of_isZero_left hz x
    obtain ⟨b, g, h⟩ := hC.exists_hasFiberSequence_right f
    exact ⟨z, b, f, g, h, hz, trivial⟩

/-- All objects and the zero objects form a truncation pair. -/
private theorem isTruncationPair_top_zero (hC : IsStable C) :
    IsTruncationPair ⊤ (zeroObjects C) where
  isClosedUnderIsomorphisms_left := ⟨fun _ _ ↦ trivial⟩
  isClosedUnderIsomorphisms_right := isClosedUnderIsomorphisms_zeroObjects
  left_of_isSuspension _ _ := trivial
  right_of_isSuspension h hy := by
    obtain ⟨z, hz⟩ := hC.1
    obtain ⟨w, hw⟩ := hC.exists_isSuspension z
    exact hC.isZero_of_subsingleton (h.subsingleton_hom_left hC h ⟨hom_ext_of_isZero_left hy⟩)
  subsingleton_hom _ hy := ⟨hom_ext_of_isZero_right hy⟩
  exists_hasFiberSequence x := by
    obtain ⟨z, hz⟩ := hC.1
    obtain ⟨g⟩ := nonempty_edge_of_isZero_right hz x
    obtain ⟨a, f, h⟩ := hC.exists_hasFiberSequence_left g
    exact ⟨a, z, f, g, h, trivial, hz⟩

end TruncationPairs

variable {C K S : SSet.{u}} [C.Quasicategory] [K.Quasicategory] [S.Quasicategory]
  {P Q : ObjectProperty C.HomotopyCategory}

omit [S.Quasicategory] in
/-- Suppose that the full subcategory of the objects in `P` has the colimits of shape `K`, and that
its inclusion preserves them. Then each cone with values in `P` receives a map from a colimit cone
that is an isomorphism on the base. -/
private theorem exists_colimit_comparison_of_fullSubcategory
    (i : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ S) [IsIso i]
    (hK : HasColimitsOfShape K (fullSubcategory C P : SSet.{u}))
    (hP : ∀ q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}),
      IsColimitDiagram q → IsColimitDiagram (q ≫ (fullSubcategory C P).ι))
    (F : ((ihom S).obj C) _⦋0⦌) (hF : ∀ s, P (mk ((evalAtVertex s C).app (op ⦋0⦌) F))) :
    ∃ (L : ((ihom S).obj C) _⦋0⦌) (l : Edge L F),
      IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm L) ∧
        ∀ k, IsIso (homMk (l.map
          (evalAtVertex ((simplicialJoinInl K Δ[0] ≫ i).app (op ⦋0⦌) k) C))) := by
  have := quasicategory_ihom S (fullSubcategory C P : SSet.{u})
  have := quasicategory_ihom K (fullSubcategory C P : SSet.{u})
  have := quasicategory_ihom S C
  let ι := (fullSubcategory C P).ι
  obtain ⟨F, rfl⟩ := (SSet.functionSpaceVertexEquiv S C).surjective F
  obtain ⟨F, rfl⟩ : ∃ F₀ : S ⟶ (fullSubcategory C P : SSet.{u}), F₀ ≫ ι = F :=
    ⟨SSet.Subcomplex.lift _ (range_le_fullSubcategory_of_vertices _ _ fun s ↦ by
        simpa only [evalAtVertex_app_functionSpaceVertexEquiv] using hF s),
      SSet.Subcomplex.lift_ι _ _⟩
  obtain ⟨L, l, hL, hl⟩ := exists_colimit_comparison i hK (SSet.functionSpaceVertexEquiv S _ F)
  obtain ⟨L, rfl⟩ := (SSet.functionSpaceVertexEquiv S _).surjective L
  rw [← SSet.functionSpaceVertexEquiv_post]
  refine ⟨((ihom S).map ι).app _ (SSet.functionSpaceVertexEquiv S _ L), l.map ((ihom S).map ι),
    ?_, fun k ↦ ?_⟩
  · rw [Equiv.symm_apply_apply] at hL
    rw [SSet.functionSpaceVertexEquiv_post, Equiv.symm_apply_apply, ← Category.assoc]
    exact hP _ hL
  · let e := l.map (evalAtVertex ((simplicialJoinInl K Δ[0] ≫ i).app (op ⦋0⦌) k)
      (fullSubcategory C P : SSet.{u}))
    have : IsIso (homMk e) := hl k
    have h : IsIso (homMk (e.map ι)) :=
      inferInstanceAs (IsIso ((SSet.mapHomotopyCategory ι).map (homMk e)))
    refine isIso_homMk_of_edge_eq _ _ ?_ h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (ihom_map_comp_evalAtVertex _ ι) (op ⦋1⦌)).symm l.edge

/-- Let `C` be a stable quasicategory with a t-structure, such that only zero objects are in
`shift P n` for all `n`. Let `S` be a cone on `K` with the cone point `t`, and suppose that the
full subcategory of the objects in `P` has the colimits of shape `K`. Let `𝓚` be a class of
functors `S ⟶ C` with values in `P`. Suppose that each `B` in `𝓚` is the last term of a fiber
sequence `A ⟶ X ⟶ B` of functors, where `A` is in `𝓚` and `X` is a colimit cone. Then all functors
in `𝓚` are colimit cones. -/
theorem IsTStructure.isColimitDiagram_of_resolutions (hC : IsStable C) (h : IsTStructure P Q)
    (h₀ : ∀ x : C _⦋0⦌, (∀ n : ℕ, shift P n (mk x)) → IsZero C x)
    (i : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ S) [IsIso i] (t : S _⦋0⦌)
    (hS : ∀ s, s = t ∨ ∃ k, (simplicialJoinInl K Δ[0] ≫ i).app (op ⦋0⦌) k = s)
    (ht : ∀ k, IsEmpty (Edge t ((simplicialJoinInl K Δ[0] ≫ i).app (op ⦋0⦌) k)))
    (hK : HasColimitsOfShape K (fullSubcategory C P : SSet.{u}))
    {𝓚 : ((ihom S).obj C) _⦋0⦌ → Prop}
    (h𝓚 : ∀ F, 𝓚 F → ∀ s, P (mk ((evalAtVertex s C).app (op ⦋0⦌) F)))
    (h𝓚' : ∀ B, 𝓚 B → ∃ (A X : ((ihom S).obj C) _⦋0⦌) (f : Edge A X) (g : Edge X B),
      HasFiberSequence f g ∧ 𝓚 A ∧
        IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm X))
    {B : ((ihom S).obj C) _⦋0⦌} (hB : 𝓚 B) :
    IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm B) := by
  classical
  have := quasicategory_ihom S C
  have := quasicategory_ihom K C
  have hD := hC.functorCategory S
  have hP : IsTruncationPair P (shift Q (0 - 1)) := by
    simpa only [shift_zero hC h.1] using h.isTruncationPair hC 0
  let b := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ i
  let base (s : S _⦋0⦌) : Prop := ∃ k, b.app (op ⦋0⦌) k = s
  have hbt : ¬ base t := fun ⟨k, hk⟩ ↦ (ht k).elim (hk ▸ .id t)
  -- The pairs of classes of functors that are given by a pair on the base and a pair at `t`.
  have pair {A₀ B₀ A₁ B₁ : ObjectProperty C.HomotopyCategory} (h₀ : IsTruncationPair A₀ B₀)
      (h₁ : IsTruncationPair A₁ B₁) (hB₀ : B₀ = ⊤) :
      IsTruncationPair (C := (ihom S).obj C)
        (pointwiseProperty fun s ↦ if base s then A₀ else A₁)
        (pointwiseProperty fun s ↦ if base s then B₀ else B₁) := by
    refine isTruncationPair_pointwiseProperty hC (fun s ↦ ?_) fun {s s'} e ↦ ?_
    · split_ifs
      exacts [h₀, h₁]
    · by_cases hs : base s
      · simp only [hs, ite_true, hB₀, le_top]
      · obtain rfl := (hS s).resolve_right hs
        have hs' : ¬ base s' := fun ⟨k, hk⟩ ↦ (ht k).elim (hk ▸ e)
        simp only [hs, hs', ite_false, le_refl]
  -- The functors that are zero on the base receive only one map from a colimit cone.
  have hL {L G : ((ihom S).obj C) _⦋0⦌}
      (hL : IsColimitDiagram (i ≫ (SSet.functionSpaceVertexEquiv S C).symm L))
      (hG : ∀ k, IsZero C ((evalAtVertex (b.app (op ⦋0⦌) k) C).app (op ⦋0⦌) G)) :
      Subsingleton (mk L ⟶ mk G) := by
    obtain ⟨Z, hZ⟩ := hD.1
    obtain ⟨q⟩ := nonempty_edge_of_isZero_left hZ G
    have hq := (isEquivalenceOnMaps_of_isColimitDiagram i hL q fun k ↦
      (isZero_homotopyCategory (isZero_app_evalAtVertex hC _ hZ)).isIso
        (isZero_homotopyCategory (hG k)) _).bijective
    exact ⟨fun φ ψ ↦ by
      obtain ⟨φ, rfl⟩ := hq.2 φ
      obtain ⟨ψ, rfl⟩ := hq.2 ψ
      exact congrArg (· ≫ homMk q) (hom_ext_of_isZero_right hZ φ ψ)⟩
  -- The maps from the functors in `𝓚`.
  have good (n : ℕ) : ∀ B, 𝓚 B → ∀ G : ((ihom S).obj C) _⦋0⦌,
      (∀ k, IsZero C ((evalAtVertex (b.app (op ⦋0⦌) k) C).app (op ⦋0⦌) G)) →
      shift Q (n - 1 : ℤ) (mk ((evalAtVertex t C).app (op ⦋0⦌) G)) →
        Subsingleton (mk B ⟶ mk G) := by
    induction n with
    | zero =>
      intro B hB G hG hG'
      refine (isTruncationPair_pointwiseProperty (K := S) hC (fun _ ↦ hP)
        fun _ ↦ le_rfl).subsingleton_hom (h𝓚 B hB) fun s ↦ ?_
      obtain rfl | ⟨k, rfl⟩ := hS s
      · exact hG'
      · exact hP.right_of_isFinal hC (hG k).2
    | succ n ih =>
      intro B hB G hG hG'
      obtain ⟨A, X, f, g, hfg, hA, hX⟩ := h𝓚' B hB
      obtain ⟨A', k, hk, hA'⟩ := hfg.exists_rotate hD
      obtain ⟨G', hG'G⟩ := hD.exists_isSuspension_left G
      have ev (s) := hG'G.map hD hC (isExact_evalAtVertex hC s)
      refine subsingleton_hom_of_left hD hk (hL hX hG) ((hA'.subsingleton_hom_iff hD hG'G).2 ?_)
      refine ih A hA G' (fun k ↦ ?_) ?_
      · exact (isTruncationPair_top_zero hC).right_of_isSuspension (ev _) (hG k)
      · have h₁ := (ev t).shift_one_iff hC
          (isClosedUnderIsomorphisms_shift hC h.2.1 (n - 1 : ℤ))
        rw [shift_shift hC h.2.1] at h₁
        exact h₁.1 (by convert hG' using 2; push_cast; ring)
  -- The cofiber of the map from the colimit cone.
  obtain ⟨L, l, hL₀, hl⟩ := exists_colimit_comparison_of_fullSubcategory i hK
    (fun q hq ↦ (hP.isColimitDiagram_comp_ι_iff hC q).2 hq) B (h𝓚 B hB)
  obtain ⟨W, w, hW⟩ := hD.exists_hasFiberSequence_right l
  have hWb (k) : IsZero C ((evalAtVertex (b.app (op ⦋0⦌) k) C).app (op ⦋0⦌) W) :=
    isZero_of_isEquivalenceEdge hC (hW.map (isExact_evalAtVertex hC _))
      ((EdgeClass.isEquivalenceEdge_edge_iff _).2 (hl k))
  have hWn (n : ℕ) : shift P n (mk ((evalAtVertex t C).app (op ⦋0⦌) W)) := by
    have hp := pair (isTruncationPair_zero_top hC) (h.isTruncationPair hC n) rfl
    have hW' := (hp.left_iff hD (x := W)).2 fun G hG ↦ by
      -- It suffices to consider functors that are zero on the base.
      have hp' := pair (isTruncationPair_zero_top hC) (isTruncationPair_top_zero hC) rfl
      obtain ⟨G₀, G₁, p, q, hpq, hG₀, hG₁⟩ := hp'.exists_hasFiberSequence G
      have hG₀' (k) : IsZero C ((evalAtVertex (b.app (op ⦋0⦌) k) C).app (op ⦋0⦌) G₀) := by
        have := hG₀ (b.app (op ⦋0⦌) k)
        beta_reduce at this
        rwa [ite_eq_left ⟨k, rfl⟩] at this
      refine hpq.subsingleton_hom ?_ (hp'.subsingleton_hom (fun s ↦ ?_) hG₁)
      · obtain ⟨L', k, hk, hL'⟩ := hW.exists_rotate hD
        refine subsingleton_hom_of_left hD hk (good n B hB G₀ hG₀' ?_)
          (hL ((hL'.isColimitDiagram_iff hC).1 hL₀) hG₀')
        have h₁ := hG₁ t
        have h₂ := hG t
        beta_reduce at h₁ h₂
        rw [ite_eq_right hbt] at h₁ h₂
        exact (h.isTruncationPair hC n).right_of_hasFiberSequence_left hC
          (hpq.map (isExact_evalAtVertex hC t)) h₂
            ((h.isTruncationPair hC n).right_of_isFinal hC h₁.2)
      · beta_reduce
        by_cases hs : base s
        · rw [ite_eq_left hs]
          obtain ⟨k, rfl⟩ := hs
          exact hWb k
        · rw [ite_eq_right hs]
          trivial
    have := hW' t
    beta_reduce at this
    rwa [ite_eq_right hbt] at this
  have hW₀ : IsZero _ W := (isZero_functionSpace_iff hC W).2 fun s ↦ by
    obtain rfl | ⟨k, rfl⟩ := hS s
    exacts [h₀ _ hWn, hWb k]
  have hLB : AreHomotopic ((SSet.functionSpaceVertexEquiv S C).symm L)
      ((SSet.functionSpaceVertexEquiv S C).symm B) := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq, SSet.functionSpaceIsoClass,
      SSet.functionSpaceIsoClass, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Quotient.sound (hW.nonempty_iso_of_isZero_right hW₀)
  exact (isColimitDiagram_iff_of_areHomotopic (hLB.comp_left i)).1 hL₀

end HigherAlgebra.Stable
