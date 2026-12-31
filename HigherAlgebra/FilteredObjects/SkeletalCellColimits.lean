module

public import HigherAlgebra.FilteredObjects.SkeletalCells
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Limits.KanExtensionHomotopies
import HigherAlgebra.Pointed.CofiberDiagrams
import HigherAlgebra.Stable.ColimitsOfCofiberDiagrams
-- The map of `simplicialHomotopyOfCylinder` has no public description, so its definition is
-- unfolded.
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Colimits and transformations of cells

Let `B` be an `n`-th cell of a simplicial object `X` in a stable quasicategory. So `B` is a diagram
of cofiber sequences on the ordinals `[m]` with `-1 ≤ m ≤ n`. We prove two statements.

* Each of the four functors of `B` is a left Kan extension from the nonempty ordinals
  (`IsSkeletalCell.isPointwiseLeftKan_inclusionAt`). So its value at the empty ordinal is a colimit.
* A transformation `F ⟶ F'` and a compatible transformation `σ ⟶ σ'` of the squares at the empty
  ordinal come from a transformation between the cells (`IsSkeletalCell.exists_homotopy`).

For the first statement we begin with the top edges of `B`. They are a left Kan extension of a
restriction of the functor `F`, and `F` is a left Kan extension from the nonempty ordinals. This
gives the functors at the corners 00 and 10. The functor at the corner 01 is zero, and the functor
at the corner 11 is the cofiber.

For the second statement we first extend the given transformation of `F` to the top edges, which are
a left Kan extension. Then we extend it to the cofiber sequences.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open HigherAlgebra.Stable
open CartesianMonoidalCategory (lift)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FilteredObjects

variable {C : SSet.{u}} [C.Quasicategory] {n : ℕ} {X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
  {F : smallNerve.{u} strictPairs.FullSubcategory ⟶ C}

/-! ### Kan extensions from the nonempty ordinals -/

/-- The nonempty ordinals `[m]` with `m ≤ n`. -/
private abbrev nonempty (n : ℕ) : ObjectProperty (ordinalsLE n).FullSubcategory := fun a ↦
  nonemptyOrdinals a.obj

/-- The pairs `([m], e)` with `0 ≤ m < n + e`. -/
private abbrev lowerNonempty (n : ℕ) : ObjectProperty ((ordinalsLE n).FullSubcategory × Fin 2) :=
  fun a ↦ lowerPairs n a ∧ nonempty n a.1

/-- At a pair `([m], e)` with `m < n + e`, the Kan extension condition comes from the condition for
`F` at the pair `(n + e, [m])`. -/
private theorem isLeftKanAt_lowerNonempty
    {E : smallNerve.{u} ((ordinalsLE n).FullSubcategory × Fin 2) ⟶ C}
    (hE : smallNerveMap (lowerPairs n).ι ≫ E = smallNerveMap (lowerPairsToStrict n) ≫ F)
    (hF : IsPointwiseLeftKan (smallProperty fun a : strictPairs.FullSubcategory ↦
      0 ≤ a.obj.degree) F) (d : (ordinalsLE n).FullSubcategory × Fin 2) (hd : lowerPairs n d) :
    IsLeftKanAt (lowerNonempty n) E d := by
  let d' : (lowerPairs n).FullSubcategory := ⟨d, hd⟩
  have h₁ := isLeftKanAt_comp_iff_of_full (r := (lowerPairs n).ι)
    (P' := fun a ↦ nonempty n a.obj.1) (P := lowerNonempty n) (e := d')
    (fun z hz ↦ ⟨z.property, hz⟩) (fun y hy _ ↦ ⟨⟨y, hy.1⟩, hy.2, rfl⟩) E
  refine h₁.1 ?_
  rw [hE]
  refine (isLeftKanAt_comp_iff (r := lowerPairsToStrict n)
    (P := fun a : strictPairs.FullSubcategory ↦ 0 ≤ a.obj.degree)
    (fun _ hz ↦ hz) (fun y hy f ↦ ?_) F).2 (hF _)
  obtain ⟨⟨m, b⟩, hb : augmentedSimplexDegree b.unop < m⟩ := y
  have hm : m ≤ n + d.2.val := leOfHom f.hom.1
  have hd₂ := d.2.isLt
  obtain ⟨e, he, he', hu⟩ : ∃ e : Fin 2, m ≤ n + e.val ∧ e ≤ d.2 ∧
      ∀ e' : Fin 2, m ≤ n + e'.val → e ≤ e' := by
    by_cases h : m ≤ n
    · exact ⟨0, h, Fin.zero_le _, fun _ _ ↦ Fin.zero_le _⟩
    · refine ⟨d.2, hm, le_rfl, fun e' h' ↦ ?_⟩
      have := e'.isLt
      exact Fin.le_def.2 (by lia)
  have hb' : augmentedSimplexDegree b.unop < (n + e.val : ℕ) := by lia
  have hb'' : augmentedSimplexDegree b.unop ≤ n := by
    have := e.isLt
    lia
  refine ⟨⟨(⟨b, hb''⟩, e), hb'⟩, hy, ObjectProperty.homMk (homOfLE he, 𝟙 b),
    ObjectProperty.homMk (ObjectProperty.homMk f.hom.2, homOfLE he'), ?_, fun z' _ g' k' h ↦
      ⟨ObjectProperty.homMk (ObjectProperty.homMk g'.hom.2, homOfLE (hu _ (leOfHom g'.hom.1))),
        ⟨?_, ?_⟩, fun l hl ↦ ?_⟩⟩
  · exact ObjectProperty.hom_ext _ (Prod.ext (Subsingleton.elim _ _) (Category.id_comp _))
  · exact ObjectProperty.hom_ext _ (Prod.ext (Subsingleton.elim _ _) (Category.id_comp _))
  · exact ObjectProperty.hom_ext _ (Prod.ext
      (ObjectProperty.hom_ext _ (congrArg (fun q ↦ q.hom.2) h)) (Subsingleton.elim _ _))
  · exact ObjectProperty.hom_ext _ (Prod.ext (ObjectProperty.hom_ext _
      ((Category.id_comp _).symm.trans (congrArg (fun q ↦ q.hom.2) hl.1))) (Subsingleton.elim _ _))

/-- If `E` is a left Kan extension from the pairs `([m], e)` with `m < n + e`, then its restrictions
to `e = 0` and `e = 1` are left Kan extensions from the nonempty ordinals. -/
private theorem isPointwiseLeftKan_top
    {E : smallNerve.{u} ((ordinalsLE n).FullSubcategory × Fin 2) ⟶ C}
    (hE : smallNerveMap (lowerPairs n).ι ≫ E = smallNerveMap (lowerPairsToStrict n) ≫ F)
    (hE' : IsPointwiseLeftKan (smallProperty (lowerPairs n)) E)
    (hF : IsPointwiseLeftKan (smallProperty fun a : strictPairs.FullSubcategory ↦
      0 ≤ a.obj.degree) F) (e : Fin 2) :
    IsPointwiseLeftKan (smallProperty (nonempty n)) (smallNerveMap (inclusionAt _ e) ≫ E) := by
  have h₁ : IsPointwiseLeftKan (smallProperty (lowerNonempty n)) E :=
    (isPointwiseLeftKan_smallProperty_iff_of_le (fun _ hd ↦ hd.1)
      (isLeftKanAt_lowerNonempty hE hF)).1 hE'
  have h₂ : IsPointwiseLeftKan (smallProperty fun a : (ordinalsLE n).FullSubcategory × Fin 2 ↦
      nonempty n a.1) E :=
    (isPointwiseLeftKan_smallProperty_iff_of_le (fun _ hd ↦ hd.2) (fun d _ ↦ h₁ _)).2 h₁
  refine isPointwiseLeftKan_iff_isLeftKanAt.2 fun a ↦ ?_
  refine (isLeftKanAt_comp_iff (r := inclusionAt _ e)
    (P := fun a : (ordinalsLE n).FullSubcategory × Fin 2 ↦ nonempty n a.1)
    (fun _ hz ↦ hz) (fun y hy f ↦ ?_) E).2 (h₂ _)
  refine ⟨y.1, hy, (𝟙 _, f.2), f.1, Prod.ext (Category.id_comp _) (Subsingleton.elim _ _),
    fun z' _ g' k' h ↦ ⟨g'.1, ⟨Prod.ext (Category.id_comp _) (Subsingleton.elim _ _),
      congrArg (fun q ↦ q.1) h⟩, fun l hl ↦ ?_⟩⟩
  exact (Category.id_comp _).symm.trans (congrArg (fun q ↦ q.1) hl.1)

/-- The four functors of a cell are left Kan extensions from the nonempty ordinals. -/
theorem IsSkeletalCell.isPointwiseLeftKan_inclusionAt (hC : IsStable C)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {B : smallNerve.{u} ((ordinalsLE n).FullSubcategory × (Fin 2 × Fin 2)) ⟶ C}
    (h : IsSkeletalCell F n σ B) (hF : IsStrictlyAssociated X F) (p : Fin 2 × Fin 2) :
    IsPointwiseLeftKan
      (smallProperty fun a : (ordinalsLE n).FullSubcategory ↦ nonemptyOrdinals a.obj)
      (smallNerveMap (inclusionAt _ p) ≫ B) := by
  have h₀₀ := isPointwiseLeftKan_top h.1 h.2.1 hF.2 0
  have h₁₀ := isPointwiseLeftKan_top h.1 h.2.1 hF.2 1
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j
  · exact h₀₀
  · exact isPointwiseLeftKan_iff_isLeftKanAt.2 fun d ↦ isLeftKanAt_of_isZero fun a ↦
      (h.isCofiberSequence a).1
  · exact h₁₀
  · exact isPointwiseLeftKan_iff_isLeftKanAt.2 fun d ↦
      (isLeftKanAt_middle_iff hC h.isCofiberSequence (h₀₀ _)).1 (h₁₀ _)

/-! ### Transformations -/

/-- Let `B` and `B'` be `n`-th cells of `F` and `F'` with the squares `σ` and `σ'`. Let `β` be a
transformation from `F` to `F'`, and let `γ` be a transformation from `σ` to `σ'` which agrees with
`β` on the top edge. Then there is a transformation from `B` to `B'` which agrees with `β` on the
pairs `([m], e)` with `m < n + e`. Its components on the square at the empty ordinal are those of
`γ` in the homotopy category. -/
theorem IsSkeletalCell.exists_homotopy (hC : IsStable C)
    {F' : smallNerve.{u} strictPairs.FullSubcategory ⟶ C}
    {σ σ' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {B B' : smallNerve.{u} ((ordinalsLE n).FullSubcategory × (Fin 2 × Fin 2)) ⟶ C}
    (h : IsSkeletalCell F n σ B) (h' : IsSkeletalCell F' n σ' B') (β : SSet.Homotopy F F')
    (γ : SSet.Homotopy σ σ')
    (hγ : (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ γ.h =
      SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map (homOfLE n.le_succ))).edge ▷ Δ[1] ≫
        smallNerveMap strictRow ▷ Δ[1] ≫ β.h) :
    ∃ H : SSet.Homotopy B B',
      smallNerveMap ((lowerPairs n).ι ⋙ topInclusion _) ▷ Δ[1] ≫ H.h =
        smallNerveMap (lowerPairsToStrict n) ▷ Δ[1] ≫ β.h ∧
      ∀ i j : Fin 2, Represents (lift (SSet.const (squareShapeVertex i j)) (𝟙 _) ≫ γ.h)
        (homMk (homEdge H (nerveEquiv.symm (AsSmall.up.obj (emptyOrdinal n, (i, j)))))) := by
  obtain ⟨h₁, h₂, h₃, rfl⟩ := h
  obtain ⟨h₁', h₂', h₃', rfl⟩ := h'
  obtain ⟨H₀, hH₀⟩ := (isFullInclusion_ι.{u} (lowerPairs n)).exists_homotopy
    (G := smallNerveMap (topInclusion _) ≫ B') h₂
    (simplicialHomotopyOfCylinder (smallNerveMap (lowerPairsToStrict n) ▷ Δ[1] ≫ β.h)
      ((congrArg (smallNerveMap (lowerPairsToStrict n) ≫ ·) β.h₀).trans h₁.symm)
      ((congrArg (smallNerveMap (lowerPairsToStrict n) ≫ ·) β.h₁).trans h₁'.symm))
  obtain ⟨H, hH, hH'⟩ := exists_homotopy_cofiberDiagram hC.1 hC.hasCofiber h₃ h₃' H₀
  refine ⟨H, (congrArg (smallNerveMap (lowerPairs n).ι ▷ Δ[1] ≫ ·) hH).trans hH₀, fun i j ↦ ?_⟩
  have key := hH' (emptyOrdinal n) γ (hγ.trans ?_) (squareShapeVertex i j)
  · have hv : (squareInclusion.{u} (emptyOrdinal n)).app (op ⦋0⦌) (squareShapeVertex i j) =
        nerveEquiv.symm (AsSmall.up.obj (emptyOrdinal n, (i, j))) := ComposableArrows.ext₀ rfl
    have hr : Represents (lift (SSet.const (squareShapeVertex i j)) (𝟙 _) ≫ γ.h) (homMk (homEdge H
        ((squareInclusion.{u} (emptyOrdinal n)).app (op ⦋0⦌) (squareShapeVertex i j)))) :=
      ⟨homEdge γ _, homEdge_yoneda _ _, key.symm⟩
    rwa [hv] at hr
  · let f : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le _)
    have e₁ := yonedaEquiv_symm_edgeMk_comp_smallNerveMap.{u} (emptyPairs n ⋙ (lowerPairs n).ι) f
    have e₂ := yonedaEquiv_symm_edgeMk_comp_smallNerveMap.{u} (addFunctor n) f
    refine (congrArg (· ▷ (Δ[1] : SSet.{u}) ≫ smallNerveMap strictRow ▷ Δ[1] ≫ β.h) e₂).symm.trans
      (Eq.trans ?_ (congrArg (· ▷ (Δ[1] : SSet.{u}) ≫ H₀.h) e₁))
    exact (congrArg (SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map f)).edge ▷ Δ[1] ≫
      smallNerveMap (emptyPairs n) ▷ Δ[1] ≫ ·) hH₀).symm

end HigherAlgebra.FilteredObjects
