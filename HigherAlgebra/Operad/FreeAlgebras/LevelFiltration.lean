module

public import HigherAlgebra.FinitePointed.SubsetLevels
public import HigherAlgebra.Quasicategories.CollageLimits
import HigherAlgebra.Quasicategories.LiftMappingSpacesBaseChange

/-!
# Restriction of maps along the levels of a chain

Let `γ` be a chain of finite pointed sets and `g` a map to `B` from the nerve of the partially
ordered set of chosen subsets along `γ`. We consider maps from `h` to `k` on the collage of
`i : A ⟶ B` and `g`. If `h` is free and `k` takes each chosen subset to the product over its
elements, then a map from `h` to `k` is determined by its restriction to `A`. The proof adds the
indices of the chain one after the other. At each index we first add the subsets with one element,
where we use that `h` is free. Then we add the other subsets, where we use the products.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension HigherAlgebra.Quasicategory
open HigherAlgebra.Nerve
open HigherAlgebra.FinitePointed (ChosenSubset SubsetLevel)
open HigherAlgebra.FinitePointed.SubsetLevel (chosenSubsetFunctor mk_le_mk_iff)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Operad.FreeAlgebras

noncomputable section

variable {A B C O : SSet.{u}} {q : C ⟶ O} {j : B ⟶ O} {i : A ⟶ B} {h : collage i (𝟙 B) ⟶ C}
  {W : (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ B) → Prop}
  {m : ℕ} {γ : ComposableArrows FinitePointed.{u} m} {g : nerve (SubsetLevel γ) ⟶ B}

/-- The pairs with an index below `k`. -/
private def below (γ : ComposableArrows FinitePointed.{u} m) (k : ℕ) : Set (SubsetLevel γ) :=
  {a | a.level.val < k}

/-- The pairs with an index below `k` and the pairs with index `k` and one chosen element. -/
private def single (γ : ComposableArrows FinitePointed.{u} m) (k : ℕ) : Set (SubsetLevel γ) :=
  {a | a.level.val < k ∨ a.level.val = k ∧ ∃ x, a.subset = {x}}

private theorem below_subset_single (k : ℕ) : below γ k ⊆ single γ k := fun _ h ↦ Or.inl h

private theorem single_subset_below (k : ℕ) : single γ k ⊆ below γ (k + 1) := by
  rintro a (h | ⟨h, -⟩)
  · exact Nat.lt_succ_of_lt h
  · exact h ▸ Nat.lt_succ_self _

private theorem isInverseImageMap_id (a : SubsetLevel γ) (h : a ≤ a) :
    ChosenSubset.IsInverseImageMap ((chosenSubsetFunctor γ).map (homOfLE h)) := by
  rw [show (chosenSubsetFunctor γ).map (homOfLE h) = 𝟙 _ from (chosenSubsetFunctor γ).map_id a]
  exact fun x ↦ ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ (Option.some.inj hxy).symm ▸ hy⟩

/-- The elements with one chosen element above an element with the same index. -/
private theorem exists_of_single {k : ℕ} {y z : SubsetLevel γ} (hy : y.level.val = k)
    (hz : z ∈ single γ k) (hyz : y ≤ z) : ∃ x ∈ y.subset, z = ⟨y.level, {x}⟩ := by
  obtain hz | ⟨hz, x, hx⟩ := hz
  · exact absurd (Fin.val_le_of_le hyz.1) (by omega)
  · obtain ⟨l, S⟩ := y
    obtain ⟨l', S'⟩ := z
    obtain rfl : l = l' := Fin.ext (hy.trans hz.symm)
    exact ⟨x, mk_le_mk_iff.1 hyz ((Set.ext_iff.1 hx x).2 rfl), congrArg (SubsetLevel.mk l) hx⟩

private theorem constant_subsetInclusion {T : Set (SubsetLevel γ)} (a : T) :
    constant (Δ[0] : SSet.{u}) a ≫ subsetInclusion T = constant _ a.1 :=
  hom_ext_of_posetNerveEval fun v ↦ by rw [posetNerveEval_subsetInclusion, posetNerveEval_constant,
    posetNerveEval_constant]

private theorem isIso_collageInl_of_isEmpty {T : Set (SubsetLevel γ)} (hT : T = ∅) :
    IsIso (collageInl i (subsetInclusion T ≫ g)) := by
  obtain ⟨a, ha⟩ := exists_collageInl_of_vertices (𝟙 (collage i (subsetInclusion T ≫ g)))
    fun v ↦ by
      obtain h | ⟨z, -⟩ := collage_vertex_cases v
      · exact h
      · exact (Set.eq_empty_iff_forall_notMem.1 hT _ (z.obj 0 : T).2).elim
  have := IsSplitEpi.mk' ⟨a, ha⟩
  exact isIso_of_mono_of_isSplitEpi _

private theorem isIso_subsetInclusion {T : Set (SubsetLevel γ)} (hT : T = Set.univ) :
    IsIso (subsetInclusion T) := by
  obtain ⟨f, hf⟩ := exists_lift_subsetInclusion (S := T) (𝟙 (nerve (SubsetLevel γ)))
    fun v ↦ by rw [hT]; exact Set.mem_univ _
  have := IsSplitEpi.mk' ⟨f, hf⟩
  exact isIso_of_mono_of_isSplitEpi _

/-- Let `h` be free, and let `k` take each chosen subset to the product over its elements. Then the
restriction of maps from `h` to `k` from the collage to `A` is a trivial Kan fibration. -/
theorem trivialKanFibrations_liftHomMap_collageInl [A.Quasicategory] [B.Quasicategory]
    [C.Quasicategory] [O.Quasicategory] (hq : categoricalFibrations q)
    (hh : h ≫ q = collageToBase i (𝟙 B) ≫ j)
    (hfree : ∀ a : SubsetLevel γ, IsFreeAt q j i h W (constant Δ[0] a ≫ g))
    (hW : ∀ (a b : SubsetLevel γ) (hab : a ≤ b),
      ChosenSubset.IsInverseImageMap ((chosenSubsetFunctor γ).map (homOfLE hab)) →
        ∀ ε : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ nerve (SubsetLevel γ),
          simplicialJoinInl _ _ ≫ ε = constant _ a → simplicialJoinInr _ _ ≫ ε = constant _ b →
            (∃ x, b.subset = {x}) → W (ε ≫ g))
    {h' k : collage i g ⟶ C} (hh' : collageMap i g (Category.comp_id _) ≫ h = h')
    (w : h' ≫ q = k ≫ q)
    (hlim : ∀ (a : SubsetLevel γ)
      (c : simplicialLeftCone (nerve (Discrete a.subset)) ⟶ nerve (SubsetLevel γ)),
        simplicialLeftConePoint.app _ ≫ c = constant _ a →
          (∀ x, discreteVertex x ≫ simplicialLeftConeDiagram.app _ ≫ c =
            constant _ ⟨a.level, {x.1}⟩) → IsRelativeLimitDiagram q (c ≫ collageInr i _ ≫ k)) :
    trivialKanFibrations (liftHomMap w (collageInl i g) (Category.comp_id _)) := by
  let y (T : Set (SubsetLevel γ)) : subsetCollage i g T ⟶ collage i g :=
    collageMap i (subsetInclusion T) rfl
  have hw (T : Set (SubsetLevel γ)) : (y T ≫ h') ≫ q = (y T ≫ k) ≫ q := by
    rw [Category.assoc, w, Category.assoc]
  have hinl (T : Set (SubsetLevel γ)) : collageInl i _ ≫ y T = collageInl i g := collageInl_map _ _
  have step {T T' : Set (SubsetLevel γ)} (hT : T ⊆ T')
      (h₀ : trivialKanFibrations (liftHomMap w (collageInl i _) (hinl T)))
      (h₁ : trivialKanFibrations
        (liftHomMap (hw T') (subsetCollageMap i g hT) (Category.comp_id _))) :
      trivialKanFibrations (liftHomMap w (collageInl i _) (hinl T')) := by
    have hy : subsetCollageMap i g hT ≫ y T' = y T := by
      refine (collageMap_comp _ _ _ _ (congrArg (· ≫ g) (subsetMap_inclusion hT))).trans ?_
      congr 1
      exact subsetMap_inclusion hT
    have h₃ := trivialKanFibrations.comp_mem _ _ ((trivialKanFibrations_liftHomMap_iff_of_comp w
      (y T') (hw T') rfl rfl _ hy (Category.comp_id _) (Category.id_comp _)).2 h₁) h₀
    rw [liftHomMap_comp] at h₃
    rwa [liftHomMap_congr w (collageInl_map _ _).symm (hinl _)]
  have H (n : ℕ) : trivialKanFibrations (liftHomMap w (collageInl i _) (hinl (below γ n))) := by
    induction n with
    | zero =>
      have := isIso_collageInl_of_isEmpty (i := i) (g := g) (T := below γ 0)
        (Set.eq_empty_of_forall_notMem fun a ha ↦ Nat.not_lt_zero _ ha)
      have := isIso_liftHomMap w (collageInl i _) (hinl (below γ 0))
      exact trivialKanFibrations.of_isIso _
    | succ n hn =>
      refine step (single_subset_below n) (step (below_subset_single n) hn ?_) ?_
      · have hh'' : collageMap i (subsetInclusion _ ≫ g) (Category.comp_id _) ≫ h =
            y (single γ n) ≫ h' := by
          rw [← hh', ← Category.assoc]
          congr 1
          exact (collageMap_comp _ _ _ _ rfl).symm
        refine trivialKanFibrations_liftHomMap_subsetCollageMap (W := W) hq hh g _
          (fun y hy hy' ↦ ?_) hh'' (hw _) _
        obtain ⟨hyk, x, hx⟩ := hy.resolve_left hy'
        refine ⟨fun z hz hyz ↦ ?_, {t | ∃ (l : Fin (m + 1)) (hl : l ≤ y.level), l.val + 1 = n ∧
          t = y.restrict hl}, ?_, fun p hp hpy _ ↦ ?_, fun a _ ↦ hfree a, fun ε hb' ↦ ?_⟩
        · obtain ⟨x', hx', rfl⟩ := exists_of_single hyk hz hyz
          rw [hx] at hx'
          rw [hx', ← hx]
        · rintro t ⟨l, hl, hlk, rfl⟩
          change l.val < n
          omega
        · have hp' : p.level.val < n := hp
          have hk : n - 1 < m + 1 := by have := y.level.2; omega
          have hl : (⟨n - 1, hk⟩ : Fin (m + 1)) ≤ y.level := Fin.mk_le_of_le_val (by omega)
          refine ⟨y.restrict hl, ⟨_, hl, by change n - 1 + 1 = n; omega, rfl⟩,
            SubsetLevel.le_restrict hpy hl (Fin.le_def.2 (by change _ ≤ n - 1; omega)),
            y.restrict_le hl, ?_⟩
          rintro t' ⟨l', hl', hlk', rfl⟩ - -
          obtain rfl : l' = ⟨n - 1, hk⟩ := Fin.ext (by change _ = n - 1; omega)
          rfl
        · have z : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
          obtain ⟨⟨a, ha⟩, ha'⟩ : ∃ a, simplicialJoinInl _ _ ≫ ε = constant _ a :=
            ⟨_, (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (yonedaEquiv_symm_eq_constant _)⟩
          have hab : a ≤ y := by
            have := posetNerveEval_le_of_join ε z z
            rwa [ha', hb', posetNerveEval_constant, posetNerveEval_constant] at this
          rw [← Category.assoc]
          refine hW a y hab ?_ (ε ≫ subsetInclusion _) ?_ ?_ ⟨x, hx⟩
          · obtain rfl | ⟨l, hl, hlk, rfl⟩ := ha
            · exact isInverseImageMap_id _ _
            · exact SubsetLevel.isInverseImageMap_restrict y hl
          · rw [← Category.assoc, ha', constant_subsetInclusion]
          · rw [← Category.assoc, hb', constant_subsetInclusion]
      · refine trivialKanFibrations_liftHomMap_subsetCollageMap_of_limits hq g _ (hw _)
          (fun y hy ↦ ?_) _
        have hyk : y.1.level.val = n := by
          have h₁ : y.1.level.val < n + 1 := y.2
          have h₂ : ¬ y.1.level.val < n := fun h ↦ hy (Or.inl h)
          omega
        have ha (x) : (⟨y.1.level, {x}⟩ : SubsetLevel γ) ∈ single γ n := Or.inr ⟨hyk, x, rfl⟩
        refine ⟨y.1.subset, fun x ↦ ⟨⟨y.1.level, {x.1}⟩, ha x⟩, fun x ↦ ?_, ?_, fun x x' h ↦ ?_, ?_⟩
        · exact mk_le_mk_iff.2 (Set.singleton_subset_iff.2 x.2)
        · rintro ⟨z, hz⟩ hyz
          have hyz' : y.1 ≤ z := hyz
          obtain ⟨x, hx, rfl⟩ := exists_of_single hyk hz hyz'
          exact ⟨⟨x, hx⟩, rfl⟩
        · have h' : (⟨y.1.level, {x.1}⟩ : SubsetLevel γ) ≤ ⟨y.1.level, {x'.1}⟩ := h
          exact Subtype.ext (Set.singleton_subset_singleton.1 (mk_le_mk_iff.1 h')).symm
        intro c hc hc'
        have key := hlim y.1 (c ≫ subsetInclusion _)
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ subsetInclusion _) hc).trans
            (constant_subsetInclusion _)))
          fun x ↦ (congrArg (· ≫ subsetInclusion _) (hc' x)).trans (constant_subsetInclusion _)
        rw [Category.assoc] at key
        rwa [collageInr_map_assoc]
  have := isIso_subsetInclusion (γ := γ) (T := below γ (m + 1))
    (Set.eq_univ_of_forall fun a ↦ a.level.2)
  have : IsIso (y (below γ (m + 1))) := isIso_collageMap _ _
  have := isIso_liftHomMap w (y (below γ (m + 1))) (Category.comp_id _)
  have h₃ := trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso
    (liftHomMap w (y (below γ (m + 1))) (Category.comp_id _))) (H (m + 1))
  rw [liftHomMap_comp] at h₃
  rwa [liftHomMap_congr w (hinl (below γ (m + 1))).symm (Category.comp_id _)]

end

end HigherAlgebra.Operad.FreeAlgebras
