module

public import HigherAlgebra.FinitePointed.InverseImageMaps
public import HigherAlgebra.Operad.ActiveJoins
public import HigherAlgebra.Operad.OperadFibration
public import HigherAlgebra.Quasicategories.FreeCones
public import HigherAlgebra.Quasicategories.LiftMappingSpaces
import HigherAlgebra.FinitePointed.SubsetReflectionMaps
import HigherAlgebra.Operad.FreeAlgebras.LevelFiltration
import HigherAlgebra.Operad.FreeAlgebras.RestrictionOverSimplices
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Quasicategories.LiftMappingSpacesBaseChange
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

/-!
# Maps from a free algebra are determined by the generators

Let `q : C ⟶ O` be a fibration of ∞-operads, `i : A ⟶ B` and `j : B ⟶ O` maps, and `h` a diagram on
the collage of `i` whose values on `B` are free: they are colimits relative to `q`, tested along
active maps with one output, of the values on `A`. Let `F : B ⟶ C` be a `B`-algebra
over `j`. Then maps over `O`
from `h` to the diagram given by `F` are determined by their restriction to `A`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherAlgebra.Quasicategory HigherAlgebra.Nerve
open HigherAlgebra.FinitePointed
open HigherAlgebra.FinitePointed.SubsetLevel (chosenSubsetFunctor exists_nerveEdge_levelMap
  mk_le_mk_iff)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Operad.FreeAlgebras

noncomputable section

/-- An edge of `B`, written as a map from the join of two points, is an active edge with one output
if its image is the edge of an active map to the pointed set with one further element. -/
@[expose] def IsUnaryActiveJoin {B : SSet.{u}} (p : B ⟶ FinitePointed.nerve.{u})
    (ε : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ B) : Prop :=
  IsActiveEdge (coneEdge (𝟙 _) ≫ ε ≫ p) ∧
    simplicialJoinInr _ _ ≫ ε ≫ p = SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))

section

variable {P : Type u} [PartialOrder P] {a b : P}

private theorem constant_eq (T : SSet.{u}) (a : P) :
    constant T a = SSet.const (ComposableArrows.mk₀ a) :=
  (const_eq_constant (ComposableArrows.mk₀ a)).symm

/-- An edge of the nerve of a partially ordered set is determined by its endpoints. -/
private theorem eq_nerveEdge (hab : a ≤ b) (e : (Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve P)
    (ha : stdSimplex.δ 1 ≫ e = constant _ a) (hb : stdSimplex.δ 0 ≫ e = constant _ b) :
    e = nerveEdge (homOfLE hab) := by
  have key {k : Fin 2} (h : stdSimplex.δ k ≫ e = stdSimplex.δ k ≫ nerveEdge (homOfLE hab)) :=
    congrArg (posetNerveEval · (stdSimplex.obj₀Equiv.symm 0)) h
  simp only [posetNerveEval_comp] at key
  have h₀ := key (ha.trans ((constant_eq _ _).trans (δ_one_nerveEdge _).symm))
  have h₁ := key (hb.trans ((constant_eq _ _).trans (δ_zero_nerveEdge _).symm))
  refine hom_ext_of_posetNerveEval fun v ↦ ?_
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases k
  · convert h₀ using 2 <;> exact stdSimplex.obj₀Equiv.injective (by decide)
  · convert h₁ using 2 <;> exact stdSimplex.obj₀Equiv.injective (by decide)

end

variable {A B C O : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
  [O.Quasicategory] {p : B ⟶ FinitePointed.nerve.{u}} {s : C ⟶ FinitePointed.nerve.{u}}
  {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} {i : A ⟶ B} {j : B ⟶ O}

/-- Let `h` be a diagram on the collage of `i : A ⟶ B` which is free at every object of `B`, tested
along active maps with one output, and let `F` be a `B`-algebra over `j`. Then the restriction to
`A` is a trivial Kan fibration on the space of maps over `O` from `h` to the diagram given by
`F`. -/
theorem trivialKanFibrations_liftHomMap_collageInl_of_isFreeAt (hp : HasInertLifts p)
    (hs₁ : HasInertLifts s) (hs₂ : HasSegalMappingSpaces s) (hr₁ : HasInertLifts r)
    (hr₂ : HasSegalMappingSpaces r) (hq : IsOperadFibration s r q)
    {h : collage i (𝟙 B) ⟶ C} (hh : h ≫ q = collageToBase i (𝟙 B) ≫ j)
    (hfree : ∀ b : (Δ[0] : SSet.{u}) ⟶ B, IsFreeAt q j i h (IsUnaryActiveJoin p) b)
    {F : B ⟶ C} (hF : IsOperadMap p s F)
    (w : h ≫ q = (collageToBase i (𝟙 B) ≫ F) ≫ q) :
    trivialKanFibrations
      (liftHomMap w (collageInl i (𝟙 B)) (Category.comp_id _)) := by
  have hq' : categoricalFibrations q :=
    (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1 hq.2
  have : InnerFibration p := (innerFibration_nerve_iff_quasicategory p).2 ‹_›
  obtain ⟨R, g, hR, hg, hgp, hgc⟩ := exists_subsetCoverMap p hp
  let r' : collage i g ⟶ collage i (𝟙 B) := collageMap i g (Category.comp_id _)
  have hw : (r' ≫ h) ≫ q = (r' ≫ collageToBase i (𝟙 B) ≫ F) ≫ q := by
    simp only [Category.assoc, w]
  refine trivialKanFibrations_liftHomMap_of_retract w (collageMap i (subsetCoverSection p) hg) r'
    ?_ (Category.comp_id _) _ _ (collageInl_map _ _) _ (collageInl_map _ _) ?_
  · refine (collageMap_comp _ _ _ _ (by rw [Category.comp_id, hg])).trans ?_
    refine collage_hom_ext ?_ ?_
    · rw [collageMap_toJoin, Category.id_comp, hg]
      exact (congrArg (_ ≫ ·) (simplicialJoinBifunctor.map_id _)).trans (Category.comp_id _)
    · rw [collageMap_toBase, Category.id_comp]
  refine (trivialKanFibrations_liftHomMap_iff_of_comp w r' hw rfl rfl _ _ (Category.comp_id _)
    (Category.id_comp _)).2 ?_
  refine trivialKanFibrations_liftHomMap_subsetCover p hq' g hw fun m x ↦ ?_
  let c := collageMap i (levelToCover p x) (g := g) rfl
  have hw' : (c ≫ r' ≫ h) ≫ q = (c ≫ r' ≫ collageToBase i (𝟙 B) ≫ F) ≫ q := by
    rw [Category.assoc, hw]
    simp only [Category.assoc]
  refine (trivialKanFibrations_liftHomMap_iff_of_comp hw c hw' rfl rfl _ _ (Category.comp_id _)
    (Category.id_comp _)).2 ?_
  have hx : (levelToCover p x ≫ g) ≫ p =
      nerveMap (chosenSubsetFunctor (simplexChain p x) ⋙ R.functor) := by
    rw [Category.assoc, hgp, levelToCover_snd_assoc]
    rfl
  refine trivialKanFibrations_liftHomMap_collageInl (W := IsUnaryActiveJoin p) hq' hh
    (fun a ↦ hfree _) (fun a b hab hf ε ha hb hb' ↦ ?_) ?_ hw' fun a c' hc hc' ↦ ?_
  · have h {Z : SSet.{u}} (t : Z ⟶ _) : t ≫ (ε ≫ levelToCover p x ≫ g) ≫ p =
        (t ≫ ε) ≫ nerveMap (chosenSubsetFunctor (simplexChain p x) ⋙ R.functor) := by
      rw [← hx]
      simp only [Category.assoc]
    have he : coneEdge (𝟙 _) ≫ ε = nerveEdge (homOfLE hab) := eq_nerveEdge hab _
      (by rw [← Category.assoc, coneEdge_source, Category.id_comp, ha])
      (by rw [← Category.assoc, coneEdge_target, hb])
    refine ⟨?_, ?_⟩
    · rw [h, he, nerveEdge_comp_nerveMap]
      exact isActiveEdge_nerveEdge_iff.2 (isActive_reflection_map R hR hf)
    · rw [h, hb, constant_eq]
      refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
      exact ComposableArrows.ext₀ (congrArg FinitePointed.obj (arity_reflection_eq_one R hR hb'))
  · rw [← Category.assoc]
    congr 1
    exact (collageMap_comp _ _ _ _ (Category.comp_id _)).symm
  · let S := chosenSubsetFunctor (simplexChain p x)
    have hle (t : a.subset) : a ≤ ⟨a.level, {t.1}⟩ :=
      mk_le_mk_iff.2 (Set.singleton_subset_iff.2 t.2)
    have hleg (t : a.subset) : discreteConeLeg t ≫ c' = nerveEdge (homOfLE (hle t)) :=
      eq_nerveEdge (hle t) _
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c') (δ_one_discreteConeLeg t))).trans hc)
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c') (δ_zero_discreteConeLeg t))).trans
          ((Category.assoc _ _ _).trans (hc' t)))
    have hid (t : a.subset) : (S.map (homOfLE (hle t))).1 = 𝟙 _ := (simplexChain p x).map_id _
    obtain ⟨α, hα⟩ := exists_reflection_equiv R hR (fun t ↦ S.map (homOfLE (hle t))) hid
    have hedge (t : a.subset) : ((discreteConeLeg t ≫ c') ≫ levelToCover p x ≫ g) ≫ p =
        nerveEdge (R.functor.map (S.map (homOfLE (hle t)))) := by
      rw [Category.assoc, hx, hleg]
      exact nerveEdge_comp_nerveMap _ _
    have hinert (t : a.subset) : IsInertEdge p
        ((discreteConeLeg t ≫ c') ≫ levelToCover p x ≫ g) := by
      refine ⟨⟨_, _, _, hedge t, isInert_reflection_map R hR ?_⟩, ?_⟩
      · rw [hid t]
        exact inert.id_mem _
      · obtain ⟨y, hy⟩ := exists_nerveEdge_levelMap (hle t) rfl
        have h : ((discreteConeLeg t ≫ c') ≫ levelToCover p x) ≫ pullback.fst _ _ =
            SSet.const (x.app _ y) := by
          rw [Category.assoc, levelToCover_fst, hleg, reassoc_of% hy, SSet.const_comp]
        rw [← Category.assoc]
        exact hgc _ _ h
    have e : c' ≫ collageInr i _ ≫ c ≫ r' ≫ collageToBase i (𝟙 B) ≫ F =
        (c' ≫ levelToCover p x ≫ g) ≫ F := by
      simp only [c, r', collageInr_map_assoc, collageInr_toBase_assoc, Category.assoc,
        Category.id_comp]
    rw [e]
    refine hq.isRelativeLimitDiagram_of_isInertEdge
      (K := fun t : a.subset ↦ R.obj (S.obj ⟨a.level, {t.1}⟩)) (N := R.obj (S.obj a))
      (g := fun t ↦ R.functor.map (S.map (homOfLE (hle t)))) hs₁ hs₂ hr₁ hr₂ α hα
      (x := ((levelToCover p x ≫ g) ≫ F).app _ (ComposableArrows.mk₀ a)) ?_ ?_ (fun t ↦ ?_)
      fun t ↦ ?_
    · have h : ((levelToCover p x ≫ g) ≫ F) ≫ s =
          nerveMap (chosenSubsetFunctor (simplexChain p x) ⋙ R.functor) := by
        rw [Category.assoc, hF.1, hx]
      refine (congrArg (fun t ↦ t.app (op ⦋0⦌) (ComposableArrows.mk₀ a)) h).trans ?_
      exact ComposableArrows.ext₀ rfl
    · simp only [Category.assoc]
      rw [reassoc_of% hc, constant_eq]
      exact SSet.const_comp _ _
    · exact (congrArg (IsInertEdge s) (by simp only [Category.assoc])).mp (hF.2 _ (hinert t))
    · refine Eq.trans ?_ (hedge t)
      simp only [Category.assoc, hF.1]

end

end HigherAlgebra.Operad.FreeAlgebras
