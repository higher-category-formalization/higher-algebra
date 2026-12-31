module

public import HigherAlgebra.FinitePointed.Defs
public import HigherAlgebra.FiniteSpaces.Defs
public import HigherAlgebra.Spectra.Defs
public import HigherToposTheory.Chapter1.DiscreteSimplicialCategory
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter1.SimplicialCategoryProducts
public import HigherToposTheory.Chapter1.SimplicialNerve
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
public import HigherToposTheory.Chapter4.CoherentRealizationProducts
public import HigherToposTheory.Chapter5.ColimitClosure
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import HigherToposTheory.Chapter7.PointedObjects
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherAlgebra.FiniteSpaces (finiteSpaces pointedFiniteSpaces)
open HigherAlgebra.Spectra (spectrumObjects)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration
  IsPullbackSquare IsPushoutSquare IsQuasicategoryLeftAdjoint SmallSimplicialCategory
  coherentNerveProductIso discreteSimplicialCategory discreteSimplicialHom_restrict
  discreteSimplicialNerveIso evalAtVertex fullSubcategory nerveEdge onePointSpaceVertex
  pointedObjectsTarget simplicialNerveFunctor simplicialNerveFunctorIso
  simplicialNerveVertexEquiv spaces squareShapeVertex toColimitClosure)
open HigherToposTheory.ColimitPreservingBifunctors (PreservesSmallColimitsSeparately)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal IsZero
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u v

namespace HASpec

namespace AlgebraConnectiveCover

noncomputable section

theorem fp_id_toFun (M : FinitePointed.{v}) (x) :
    Pointed.Hom.toFun (𝟙 M) x = x := rfl

/-- Rectilinear embeddings of little `k`-cubes over a morphism in `Fin∗`
(HA Definitions 5.1.0.1–5.1.0.2). -/
abbrev RectHom (k : ℕ) (M N : FinitePointed.{v}) : Type v :=
  { p : TopCat.discrete.obj (M ⟶ N) × ULift.{v} (Fin M.arity → Fin k → ℝ × ℝ) //
    (∀ i, p.1.toFun (some ⟨i⟩) = none → ∀ r, p.2.down i r = (1, 0)) ∧
    (∀ i j, p.1.toFun (some ⟨i⟩) = some j → ∀ r,
      0 < (p.2.down i r).1 ∧ -1 ≤ (p.2.down i r).2 - (p.2.down i r).1 ∧
      (p.2.down i r).2 + (p.2.down i r).1 ≤ 1) ∧
    (∀ i₁ i₂ j, i₁ ≠ i₂ → p.1.toFun (some ⟨i₁⟩) = some j → p.1.toFun (some ⟨i₂⟩) = some j →
      ∃ r : Fin k,
        (p.2.down i₁ r).2 + (p.2.down i₁ r).1 ≤ (p.2.down i₂ r).2 - (p.2.down i₂ r).1 ∨
        (p.2.down i₂ r).2 + (p.2.down i₂ r).1 ≤ (p.2.down i₁ r).2 - (p.2.down i₁ r).1) }

def rectId (k : ℕ) (M : FinitePointed.{v}) : RectHom k M M :=
  ⟨(𝟙 M, ⟨fun _ _ ↦ (1, 0)⟩), by
    refine ⟨?_, ?_, ?_⟩
    · intro i h; cases h
    · intro _ _ _ _; exact ⟨by norm_num, by norm_num, by norm_num⟩
    · intro i₁ i₂ _ hne h₁ h₂
      have : some (ULift.up i₁) = some (ULift.up i₂) := h₁.trans h₂.symm
      exact absurd (congrArg ULift.down (Option.some.inj this)) hne⟩

def rectComp {k : ℕ} {L M N : FinitePointed.{v}}
    (f : RectHom k L M) (g : RectHom k M N) : RectHom k L N :=
  ⟨(f.1.1 ≫ g.1.1, ⟨fun i r ↦
    match f.1.1.toFun (some ⟨i⟩) with
    | none => (1, 0)
    | some j =>
      match g.1.1.toFun (some j) with
      | none => (1, 0)
      | some _ =>
        ((g.1.2.down j.down r).1 * (f.1.2.down i r).1,
         (g.1.2.down j.down r).1 * (f.1.2.down i r).2 + (g.1.2.down j.down r).2)⟩), by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi r
      change g.1.1.toFun (f.1.1.toFun (some ⟨i⟩)) = none at hi
      cases hfi : f.1.1.toFun (some ⟨i⟩) with
      | none => simp [hfi]
      | some j =>
        rw [hfi] at hi
        simp [hfi, hi]
    · intro i c hic r
      change g.1.1.toFun (f.1.1.toFun (some ⟨i⟩)) = some c at hic
      cases hfi : f.1.1.toFun (some ⟨i⟩) with
      | none =>
        rw [hfi, g.1.1.map_point] at hic
        cases hic
      | some j =>
        rw [hfi] at hic
        simp only [hfi, hic]
        have hf := f.2.2.1 i j hfi r
        have hg := g.2.2.1 j.down c hic r
        exact ⟨mul_pos hg.1 hf.1, by nlinarith, by nlinarith⟩
    · intro i₁ i₂ c hne h₁ h₂
      change g.1.1.toFun (f.1.1.toFun (some ⟨i₁⟩)) = some c at h₁
      change g.1.1.toFun (f.1.1.toFun (some ⟨i₂⟩)) = some c at h₂
      cases hf₁ : f.1.1.toFun (some ⟨i₁⟩) with
      | none => rw [hf₁, g.1.1.map_point] at h₁; cases h₁
      | some j₁ =>
        cases hf₂ : f.1.1.toFun (some ⟨i₂⟩) with
        | none => rw [hf₂, g.1.1.map_point] at h₂; cases h₂
        | some j₂ =>
          rw [hf₁] at h₁; rw [hf₂] at h₂
          by_cases hj : j₁ = j₂
          · subst hj
            obtain ⟨r, hr⟩ := f.2.2.2 i₁ i₂ j₁ hne hf₁ hf₂
            refine ⟨r, ?_⟩
            simp only [hf₁, hf₂, h₁]
            have hg := g.2.2.1 j₁.down c h₁ r
            rcases hr with hr | hr
            · left; nlinarith
            · right; nlinarith
          · have hj' : j₁.down ≠ j₂.down := fun h ↦ hj (by cases j₁; cases j₂; simp_all)
            obtain ⟨r, hr⟩ := g.2.2.2 j₁.down j₂.down c hj' h₁ h₂
            refine ⟨r, ?_⟩
            simp only [hf₁, hf₂, h₁, h₂]
            have hfa₁ := f.2.2.1 i₁ j₁ hf₁ r
            have hfa₂ := f.2.2.1 i₂ j₂ hf₂ r
            have hga₁ := g.2.2.1 j₁.down c h₁ r
            have hga₂ := g.2.2.1 j₂.down c h₂ r
            rcases hr with hr | hr
            · left; nlinarith
            · right; nlinarith⟩

theorem rectComp_continuous (k : ℕ) (L M N : FinitePointed.{v}) :
    Continuous (fun p : RectHom k L M × RectHom k M N ↦ rectComp p.1 p.2) := by
  have hvalL : Continuous (fun f : RectHom k L M ↦ f.1) := continuous_subtype_val
  have hvalM : Continuous (fun g : RectHom k M N ↦ g.1) := continuous_subtype_val
  refine Continuous.subtype_mk ?_ _
  dsimp only [rectComp]
  refine Continuous.prodMk ?_ ?_
  · have hcomp : Continuous (show ↑(TopCat.discrete.obj (L ⟶ M)) × ↑(TopCat.discrete.obj (M ⟶ N)) →
        ↑(TopCat.discrete.obj (L ⟶ N)) from fun q ↦ q.1 ≫ q.2) :=
      continuous_of_discreteTopology
    exact hcomp.comp ((continuous_fst.comp (hvalL.comp continuous_fst)).prodMk
      (continuous_fst.comp (hvalM.comp continuous_snd)))
  · refine continuous_uliftUp.comp (continuous_pi fun i ↦ continuous_pi fun r ↦ ?_)
    rw [continuous_iff_continuousAt]
    rintro ⟨f, g⟩
    have hopen : IsOpen (Set.ofPred fun q : RectHom k L M × RectHom k M N ↦
        q.1.1.1 = f.1.1 ∧ q.2.1.1 = g.1.1) :=
      ((isOpen_discrete {f.1.1}).preimage
        (continuous_fst.comp (hvalL.comp continuous_fst))).inter
        ((isOpen_discrete {g.1.1}).preimage
        (continuous_fst.comp (hvalM.comp continuous_snd)))
    have hmem : (f, g) ∈ (Set.ofPred fun q : RectHom k L M × RectHom k M N ↦
        q.1.1.1 = f.1.1 ∧ q.2.1.1 = g.1.1) := ⟨rfl, rfl⟩
    cases hfi : f.1.1.toFun (some ⟨i⟩) with
    | none =>
      refine ContinuousAt.congr (continuousAt_const (y := ((1 : ℝ), (0 : ℝ))))
        (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun q hq ↦ ?_)
      simp [hq.1, hfi]
    | some j =>
      cases hgj : g.1.1.toFun (some j) with
      | none =>
        refine ContinuousAt.congr (continuousAt_const (y := ((1 : ℝ), (0 : ℝ))))
          (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun q hq ↦ ?_)
        simp [hq.1, hq.2, hfi, hgj]
      | some c =>
        have h1 : Continuous (fun q : RectHom k L M × RectHom k M N ↦ q.1.1.2.down i r) :=
          (continuous_apply r).comp ((continuous_apply i).comp
            (continuous_uliftDown.comp (continuous_snd.comp (hvalL.comp continuous_fst))))
        have h2 : Continuous (fun q : RectHom k L M × RectHom k M N ↦ q.2.1.2.down j.down r) :=
          (continuous_apply r).comp ((continuous_apply j.down).comp
            (continuous_uliftDown.comp (continuous_snd.comp (hvalM.comp continuous_snd))))
        have hc : Continuous (fun q : RectHom k L M × RectHom k M N ↦
            ((q.2.1.2.down j.down r).1 * (q.1.1.2.down i r).1,
             (q.2.1.2.down j.down r).1 * (q.1.1.2.down i r).2 + (q.2.1.2.down j.down r).2)) :=
          ((continuous_fst.comp h2).mul (continuous_fst.comp h1)).prodMk
            (((continuous_fst.comp h2).mul (continuous_snd.comp h1)).add
              (continuous_snd.comp h2))
        refine hc.continuousAt.congr
          (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun q hq ↦ ?_)
        simp [hq.1, hq.2, hfi, hgj]

def toRectMap {k : ℕ} {M N : FinitePointed.{v}} {n : SimplexCategoryᵒᵖ}
    (f : (TopCat.toSSet.obj (TopCat.of (RectHom k M N))).obj n) :
    C(SimplexCategory.toTop.{v}.obj n.unop, RectHom k M N) :=
  (show SimplexCategory.toTop.{v}.obj n.unop ⟶ TopCat.of (RectHom k M N) from f.down).hom

def ofRectMap {k : ℕ} {M N : FinitePointed.{v}} {n : SimplexCategoryᵒᵖ}
    (f : C(SimplexCategory.toTop.{v}.obj n.unop, RectHom k M N)) :
    (TopCat.toSSet.obj (TopCat.of (RectHom k M N))).obj n :=
  ULift.up (TopCat.ofHom f)

theorem rectId_comp {k : ℕ} {M N : FinitePointed.{v}} (f : RectHom k M N) :
    rectComp (rectId k M) f = f := by
  refine Subtype.ext (Prod.ext (Category.id_comp (f := f.1.1)) (ULift.ext ?_))
  funext i r
  cases h : f.1.1.toFun (some ⟨i⟩) with
  | none => simpa [rectComp, rectId, fp_id_toFun, h] using (f.2.1 i h r).symm
  | some c =>
    simp only [rectComp, rectId, fp_id_toFun, h]
    ext <;> simp

theorem rectComp_id {k : ℕ} {M N : FinitePointed.{v}} (f : RectHom k M N) :
    rectComp f (rectId k N) = f := by
  refine Subtype.ext (Prod.ext (Category.comp_id (f := f.1.1)) (ULift.ext ?_))
  funext i r
  cases h : f.1.1.toFun (some ⟨i⟩) with
  | none => simpa [rectComp, rectId, fp_id_toFun, h] using (f.2.1 i h r).symm
  | some j =>
    simp only [rectComp, rectId, fp_id_toFun, h]
    ext <;> simp

theorem rectComp_assoc {k : ℕ} {K L M N : FinitePointed.{v}}
    (f : RectHom k K L) (g : RectHom k L M) (h : RectHom k M N) :
    rectComp (rectComp f g) h = rectComp f (rectComp g h) := by
  refine Subtype.ext (Prod.ext (Category.assoc f.1.1 g.1.1 h.1.1) (ULift.ext ?_))
  funext i r
  have hfg : (f.1.1 ≫ g.1.1).toFun (some ⟨i⟩) = g.1.1.toFun (f.1.1.toFun (some ⟨i⟩)) := rfl
  cases hf : f.1.1.toFun (some ⟨i⟩) with
  | none => simp only [rectComp, hfg, hf, g.1.1.map_point]
  | some j =>
    have hgh : (g.1.1 ≫ h.1.1).toFun (some j) = h.1.1.toFun (g.1.1.toFun (some j)) := rfl
    cases hg : g.1.1.toFun (some j) with
    | none => simp only [rectComp, hfg, hgh, hf, hg, h.1.1.map_point]
    | some c =>
      cases hh : h.1.1.toFun (some c) with
      | none => simp only [rectComp, hfg, hgh, hf, hg, hh]
      | some d =>
        simp only [rectComp, hfg, hgh, hf, hg, hh]
        ext <;> ring

structure LittleCubesObj (k : ℕ) : Type v where
  pt : FinitePointed.{v}

instance littleCubesEnriched (k : ℕ) : EnrichedCategory SSet.{v} (LittleCubesObj.{v} k) where
  Hom M N := TopCat.toSSet.obj (TopCat.of (RectHom k M.pt N.pt))
  id M :=
    { app := fun _ ↦ ↾fun _ ↦ ofRectMap (ContinuousMap.const _ (rectId k M.pt))
      naturality := fun _ _ _ ↦ rfl }
  comp L M N :=
    { app := fun _ ↦ ↾fun p ↦
        ofRectMap ⟨fun t ↦ rectComp (toRectMap p.1 t) (toRectMap p.2 t),
          (rectComp_continuous k L.pt M.pt N.pt).comp
            ((toRectMap p.1).continuous.prodMk (toRectMap p.2).continuous)⟩
      naturality := fun _ _ _ ↦ rfl }
  id_comp M N := by
    ext n p; apply ULift.ext; apply TopCat.hom_ext; apply ContinuousMap.ext; intro t
    exact rectId_comp (toRectMap p t)
  comp_id M N := by
    ext n p; apply ULift.ext; apply TopCat.hom_ext; apply ContinuousMap.ext; intro t
    exact rectComp_id (toRectMap p t)
  assoc K L M N := by
    ext n p; apply ULift.ext; apply TopCat.hom_ext; apply ContinuousMap.ext; intro t
    exact rectComp_assoc (toRectMap p.1 t) (toRectMap p.2.1 t) (toRectMap p.2.2 t)

abbrev littleCubesCat (k : ℕ) : SmallSimplicialCategory.{v} :=
  EnrichedCat.of SSet.{v} (LittleCubesObj.{v} k)

abbrev ek (k : ℕ) : SSet.{v} :=
  simplicialNerveFunctor.obj (littleCubesCat.{v} k)

def toTopPoint (n : SimplexCategory) : SimplexCategory.toTop.{v}.obj n :=
  haveI : Nonempty (Convexity.StdSimplex ℝ (Fin (n.len + 1))) := PathConnectedSpace.nonempty
  ⟨Classical.arbitrary _⟩

theorem toTop_isPreconnected (n : SimplexCategory) :
    IsPreconnected (Set.univ : Set (SimplexCategory.toTop.{v}.obj n)) := by
  have hpc : IsPreconnected (Set.univ : Set (Convexity.StdSimplex ℝ (Fin (n.len + 1)))) :=
    PreconnectedSpace.isPreconnected_univ
  have hup : Continuous (ULift.up :
      Convexity.StdSimplex ℝ (Fin (n.len + 1)) → SimplexCategory.toTop.{v}.obj n) :=
    continuous_induced_rng.2 continuous_id
  have himg := hpc.image _ hup.continuousOn
  rwa [Set.image_univ, ULift.up_surjective.range_eq] at himg

def ekStructCat (k : ℕ) :
    littleCubesCat.{v} k ⟶ discreteSimplicialCategory (Cat.of FinitePointed.{v}) where
  obj M := M.pt
  map M N :=
    { app := fun n ↦ ↾fun f ↦
        (toRectMap (k := k) (M := M.pt) (N := N.pt) f (toTopPoint n.unop)).1.1
      naturality := fun m n φ ↦ by
        apply ConcreteCategory.hom_ext
        intro f
        set fm := toRectMap (k := k) (M := M.pt) (N := N.pt) f
        refine (?_ : (fm ((SimplexCategory.toTop.{v}.map φ.unop) (toTopPoint n.unop))).1.1 =
            (fm (toTopPoint m.unop)).1.1).trans
          (discreteSimplicialHom_restrict (C := Cat.of FinitePointed.{v}) (x := M.pt) (y := N.pt) φ
            (fm (toTopPoint m.unop)).1.1).symm
        have hcont : Continuous (fun t : SimplexCategory.toTop.{v}.obj m.unop ↦ (fm t).1.1) :=
          continuous_fst.comp (continuous_subtype_val.comp fm.continuous)
        have hsub : Set.univ ⊆ (Set.ofPred fun t : SimplexCategory.toTop.{v}.obj m.unop ↦
            (fm t).1.1 = (fm (toTopPoint m.unop)).1.1) :=
          (toTop_isPreconnected m.unop).subset_isClopen
            ((isClopen_discrete {(fm (toTopPoint m.unop)).1.1}).preimage hcont)
            ⟨toTopPoint m.unop, Set.mem_univ _, rfl⟩
        exact hsub (Set.mem_univ _) }
  map_id M := by ext d : 2; ext s; rfl
  map_comp L M N := by ext d : 2; ext p; rfl

def ekStruct (k : ℕ) : ek.{v} k ⟶ FinitePointed.nerve.{v} :=
  simplicialNerveFunctor.map (ekStructCat k) ≫ (discreteSimplicialNerveIso FinitePointed.{v}).inv

def pairIdx {m n : ℕ} (i : ULift.{v} (Fin m)) (j : ULift.{v} (Fin n)) :
    ULift.{v} (Fin (m * n)) := ⟨finProdFinEquiv (i.down, j.down)⟩

def smashObj (M N : FinitePointed.{v}) : FinitePointed.{v} :=
  FinitePointed.obj (M.arity * N.arity)

def smashHom {M M' N N' : FinitePointed.{v}} (f : M ⟶ M') (g : N ⟶ N') :
    smashObj M N ⟶ smashObj M' N' :=
  ⟨fun x ↦ match x with
    | none => none
    | some ij =>
      let p := finProdFinEquiv.symm ij.down
      (f.toFun (some ⟨p.1⟩)).bind fun a ↦ (g.toFun (some ⟨p.2⟩)).map fun b ↦ pairIdx a b,
    rfl⟩

theorem smashHom_id (M N : FinitePointed.{v}) :
    smashHom (𝟙 M) (𝟙 N) = 𝟙 (smashObj M N) := by
  apply Pointed.Hom.ext
  funext ij
  cases ij with
  | none => rfl
  | some ij =>
    cases ij with
    | up ij =>
      exact congrArg (fun x ↦ some (ULift.up x)) (finProdFinEquiv.apply_symm_apply ij)

theorem smashHom_comp {M₁ M₂ M₃ N₁ N₂ N₃ : FinitePointed.{v}}
    (f₁ : M₁ ⟶ M₂) (g₁ : N₁ ⟶ N₂) (f₂ : M₂ ⟶ M₃) (g₂ : N₂ ⟶ N₃) :
    smashHom (f₁ ≫ f₂) (g₁ ≫ g₂) = smashHom f₁ g₁ ≫ smashHom f₂ g₂ := by
  apply Pointed.Hom.ext
  funext ij
  cases ij with
  | none => rfl
  | some ij =>
    set q := finProdFinEquiv.symm ij.down
    have hf12 : (f₁ ≫ f₂).toFun (some ⟨q.1⟩) = f₂.toFun (f₁.toFun (some ⟨q.1⟩)) := rfl
    have hg12 : (g₁ ≫ g₂).toFun (some ⟨q.2⟩) = g₂.toFun (g₁.toFun (some ⟨q.2⟩)) := rfl
    change ((f₁ ≫ f₂).toFun (some ⟨q.1⟩)).bind
      (fun a ↦ ((g₁ ≫ g₂).toFun (some ⟨q.2⟩)).map (fun b ↦ pairIdx a b)) =
      (smashHom f₂ g₂).toFun ((smashHom f₁ g₁).toFun (some ij))
    cases hf₁ : f₁.toFun (some ⟨q.1⟩) with
    | none => simp [smashHom, hf12, q, hf₁, f₂.map_point]; rfl
    | some a₁ =>
      cases hg₁ : g₁.toFun (some ⟨q.2⟩) with
      | none =>
        simp [smashHom, Option.map, Option.bind, hf12, hg12, q, hf₁, hg₁, g₂.map_point]
        cases f₂.toFun (some a₁) <;> rfl
      | some b₁ =>
        simp [smashHom, pairIdx, Option.map, Option.bind, hf12, hg12, q, hf₁, hg₁]
        rfl

def smashComposable {n : ℕ} (a b : ComposableArrows FinitePointed.{v} n) :
    ComposableArrows FinitePointed.{v} n where
  obj i := smashObj (a.obj i) (b.obj i)
  map f := smashHom (a.map f) (b.map f)
  map_id i := by
    rw [a.map_id, b.map_id]
    exact smashHom_id _ _
  map_comp f g := by
    rw [a.map_comp, b.map_comp]
    exact smashHom_comp _ _ _ _

def smashNerve : FinitePointed.nerve.{v} ⊗ FinitePointed.nerve.{v} ⟶ FinitePointed.nerve.{v} where
  app n := ↾fun p ↦ smashComposable
    ((fst FinitePointed.nerve.{v} FinitePointed.nerve.{v}).app n p)
    ((snd FinitePointed.nerve.{v} FinitePointed.nerve.{v}).app n p)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

def rectProd {k k' : ℕ} {M M' N N' : FinitePointed.{v}}
    (f : RectHom k M M') (g : RectHom k' N N') :
    RectHom (k + k') (smashObj M N) (smashObj M' N') :=
  ⟨(smashHom f.1.1 g.1.1, ⟨fun ij r ↦
    let p := finProdFinEquiv.symm ij
    match f.1.1.toFun (some ⟨p.1⟩), g.1.1.toFun (some ⟨p.2⟩) with
    | some _, some _ =>
      Fin.addCases (fun r₁ ↦ f.1.2.down p.1 r₁) (fun r₂ ↦ g.1.2.down p.2 r₂) r
    | _, _ => (1, 0)⟩), by
    refine ⟨?_, ?_, ?_⟩
    · intro ij hij r
      change ((f.1.1.toFun (some ⟨(finProdFinEquiv.symm ij).1⟩)).bind fun a ↦
        (g.1.1.toFun (some ⟨(finProdFinEquiv.symm ij).2⟩)).map fun b ↦ pairIdx a b) = none at hij
      cases hf : f.1.1.toFun (some ⟨(finProdFinEquiv.symm ij).1⟩) with
      | none => simp [hf]
      | some a =>
        cases hg : g.1.1.toFun (some ⟨(finProdFinEquiv.symm ij).2⟩) with
        | none => simp [hf, hg]
        | some b => simp [hf, hg] at hij
    · intro ij c hic r
      change ((f.1.1.toFun (some ⟨(finProdFinEquiv.symm ij).1⟩)).bind fun a ↦
        (g.1.1.toFun (some ⟨(finProdFinEquiv.symm ij).2⟩)).map fun b ↦ pairIdx a b) = some c at hic
      cases hf : f.1.1.toFun (some ⟨(finProdFinEquiv.symm ij).1⟩) with
      | none => simp [hf] at hic
      | some a =>
        cases hg : g.1.1.toFun (some ⟨(finProdFinEquiv.symm ij).2⟩) with
        | none => simp [hf, hg] at hic
        | some b =>
          simp only [hf, hg]
          refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r
          · simpa using f.2.2.1 _ a hf r₁
          · simpa using g.2.2.1 _ b hg r₂
    · intro ij₁ ij₂ c hne h₁ h₂
      set p₁ := finProdFinEquiv.symm ij₁
      set p₂ := finProdFinEquiv.symm ij₂
      change ((f.1.1.toFun (some ⟨p₁.1⟩)).bind fun a ↦
        (g.1.1.toFun (some ⟨p₁.2⟩)).map fun b ↦ pairIdx a b) = some c at h₁
      change ((f.1.1.toFun (some ⟨p₂.1⟩)).bind fun a ↦
        (g.1.1.toFun (some ⟨p₂.2⟩)).map fun b ↦ pairIdx a b) = some c at h₂
      cases hf₁ : f.1.1.toFun (some ⟨p₁.1⟩) with
      | none => simp [hf₁] at h₁
      | some a₁ =>
        cases hg₁ : g.1.1.toFun (some ⟨p₁.2⟩) with
        | none => simp [hf₁, hg₁] at h₁
        | some b₁ =>
          cases hf₂ : f.1.1.toFun (some ⟨p₂.1⟩) with
          | none => simp [hf₂] at h₂
          | some a₂ =>
            cases hg₂ : g.1.1.toFun (some ⟨p₂.2⟩) with
            | none => simp [hf₂, hg₂] at h₂
            | some b₂ =>
              simp [hf₁, hg₁] at h₁
              simp [hf₂, hg₂] at h₂
              have hab : (a₁.down, b₁.down) = (a₂.down, b₂.down) := by
                have hpair : finProdFinEquiv (a₁.down, b₁.down) =
                    finProdFinEquiv (a₂.down, b₂.down) :=
                  congrArg ULift.down (Option.some.inj (h₁.trans h₂.symm))
                exact finProdFinEquiv.injective hpair
              have ha : a₁ = a₂ := by cases a₁; cases a₂; simp_all
              have hb : b₁ = b₂ := by cases b₁; cases b₂; simp_all
              subst ha; subst hb
              by_cases hp1 : p₁.1 ≠ p₂.1
              · obtain ⟨r₁, hr₁⟩ := f.2.2.2 p₁.1 p₂.1 a₁ hp1 hf₁ hf₂
                refine ⟨Fin.castAdd k' r₁, ?_⟩
                simpa [p₁, p₂, hf₁, hg₁, hf₂, hg₂] using hr₁
              · push Not at hp1
                have hp2 : p₁.2 ≠ p₂.2 := fun h ↦ hne (finProdFinEquiv.symm.injective
                  (Prod.ext hp1 h))
                obtain ⟨r₂, hr₂⟩ := g.2.2.2 p₁.2 p₂.2 b₁ hp2 hg₁ hg₂
                refine ⟨Fin.natAdd k r₂, ?_⟩
                simpa [p₁, p₂, hf₁, hg₁, hf₂, hg₂] using hr₂⟩

theorem rectProd_continuous (k k' : ℕ) (M M' N N' : FinitePointed.{v}) :
    Continuous (fun p : RectHom k M M' × RectHom k' N N' ↦ rectProd p.1 p.2) := by
  have hvalM : Continuous (fun f : RectHom k M M' ↦ f.1) := continuous_subtype_val
  have hvalN : Continuous (fun g : RectHom k' N N' ↦ g.1) := continuous_subtype_val
  refine Continuous.subtype_mk ?_ _
  dsimp only [rectProd]
  refine Continuous.prodMk ?_ ?_
  · have hcomp : Continuous (show ↑(TopCat.discrete.obj (M ⟶ M')) × ↑(TopCat.discrete.obj (N ⟶ N')) →
        ↑(TopCat.discrete.obj (smashObj M N ⟶ smashObj M' N')) from fun q ↦ smashHom q.1 q.2) :=
      continuous_of_discreteTopology
    exact hcomp.comp ((continuous_fst.comp (hvalM.comp continuous_fst)).prodMk
      (continuous_fst.comp (hvalN.comp continuous_snd)))
  · refine continuous_uliftUp.comp (continuous_pi fun ij ↦ continuous_pi fun r ↦ ?_)
    rw [continuous_iff_continuousAt]
    rintro ⟨f, g⟩
    have hopen : IsOpen (Set.ofPred fun q : RectHom k M M' × RectHom k' N N' ↦
        q.1.1.1 = f.1.1 ∧ q.2.1.1 = g.1.1) :=
      ((isOpen_discrete {f.1.1}).preimage
        (continuous_fst.comp (hvalM.comp continuous_fst))).inter
        ((isOpen_discrete {g.1.1}).preimage
        (continuous_fst.comp (hvalN.comp continuous_snd)))
    have hmem : (f, g) ∈ (Set.ofPred fun q : RectHom k M M' × RectHom k' N N' ↦
        q.1.1.1 = f.1.1 ∧ q.2.1.1 = g.1.1) := ⟨rfl, rfl⟩
    set p := finProdFinEquiv.symm ij
    cases hf : f.1.1.toFun (some ⟨p.1⟩) with
    | none =>
      refine ContinuousAt.congr (continuousAt_const (y := ((1 : ℝ), (0 : ℝ))))
        (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun q hq ↦ ?_)
      simp [p, hq.1, hf]
    | some a =>
      cases hg : g.1.1.toFun (some ⟨p.2⟩) with
      | none =>
        refine ContinuousAt.congr (continuousAt_const (y := ((1 : ℝ), (0 : ℝ))))
          (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun q hq ↦ ?_)
        simp [p, hq.1, hq.2, hf, hg]
      | some b =>
        refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r
        · have hc : Continuous (fun q : RectHom k M M' × RectHom k' N N' ↦
              q.1.1.2.down p.1 r₁) :=
            (continuous_apply r₁).comp ((continuous_apply p.1).comp
              (continuous_uliftDown.comp (continuous_snd.comp (hvalM.comp continuous_fst))))
          refine hc.continuousAt.congr
            (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun q hq ↦ ?_)
          simp [p, hq.1, hq.2, hf, hg]
        · have hc : Continuous (fun q : RectHom k M M' × RectHom k' N N' ↦
              q.2.1.2.down p.2 r₂) :=
            (continuous_apply r₂).comp ((continuous_apply p.2).comp
              (continuous_uliftDown.comp (continuous_snd.comp (hvalN.comp continuous_snd))))
          refine hc.continuousAt.congr
            (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun q hq ↦ ?_)
          simp [p, hq.1, hq.2, hf, hg]

theorem rectProd_id (k k' : ℕ) (M N : FinitePointed.{v}) :
    rectProd (rectId k M) (rectId k' N) = rectId (k + k') (smashObj M N) := by
  refine Subtype.ext (Prod.ext (smashHom_id M N) (ULift.ext ?_))
  funext ij r
  refine Fin.addCases (fun r₁ ↦ by simp [rectProd, rectId, fp_id_toFun])
    (fun r₂ ↦ by simp [rectProd, rectId, fp_id_toFun]) r

theorem rectProd_comp {k k' : ℕ} {M₁ M₂ M₃ N₁ N₂ N₃ : FinitePointed.{v}}
    (f₁ : RectHom k M₁ M₂) (g₁ : RectHom k' N₁ N₂)
    (f₂ : RectHom k M₂ M₃) (g₂ : RectHom k' N₂ N₃) :
    rectProd (rectComp f₁ f₂) (rectComp g₁ g₂) = rectComp (rectProd f₁ g₁) (rectProd f₂ g₂) := by
  refine Subtype.ext (Prod.ext (smashHom_comp f₁.1.1 g₁.1.1 f₂.1.1 g₂.1.1) (ULift.ext ?_))
  funext ij r
  set q := finProdFinEquiv.symm ij
  have hf12 : (f₁.1.1 ≫ f₂.1.1).toFun (some ⟨q.1⟩) =
      f₂.1.1.toFun (f₁.1.1.toFun (some ⟨q.1⟩)) := rfl
  have hg12 : (g₁.1.1 ≫ g₂.1.1).toFun (some ⟨q.2⟩) =
      g₂.1.1.toFun (g₁.1.1.toFun (some ⟨q.2⟩)) := rfl
  cases hf₁ : f₁.1.1.toFun (some ⟨q.1⟩) with
  | none => simp [rectProd, rectComp, smashHom, hf12, q, hf₁, f₂.1.1.map_point]
  | some a₁ =>
    cases hg₁ : g₁.1.1.toFun (some ⟨q.2⟩) with
    | none =>
      simp [rectProd, rectComp, smashHom, Option.map, Option.bind,
        hf12, hg12, q, hf₁, hg₁, g₂.1.1.map_point]
    | some b₁ =>
      cases hf₂ : f₂.1.1.toFun (some a₁) with
      | none =>
        simp [rectProd, rectComp, smashHom, pairIdx, Option.map, Option.bind,
          hf12, hg12, q, hf₁, hg₁, hf₂]
      | some a₂ =>
        cases hg₂ : g₂.1.1.toFun (some b₁) with
        | none =>
          simp [rectProd, rectComp, smashHom, pairIdx, Option.map, Option.bind,
            hf12, hg12, q, hf₁, hg₁, hf₂, hg₂]
        | some b₂ =>
          refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r
          · simp [rectProd, rectComp, smashHom, pairIdx, Option.map, Option.bind,
              hf12, hg12, q, hf₁, hg₁, hf₂, hg₂]
          · simp [rectProd, rectComp, smashHom, pairIdx, Option.map, Option.bind,
              hf12, hg12, q, hf₁, hg₁, hf₂, hg₂]

def ekBifunctorCat (k k' : ℕ) :
    HigherToposTheory.SimplicialCategoryProduct.obj (littleCubesCat.{v} k) (littleCubesCat.{v} k') ⟶
      littleCubesCat.{v} (k + k') where
  obj p := ⟨smashObj p.1.pt p.2.pt⟩
  map x y :=
    { app := fun _ ↦ ↾fun p ↦
        ofRectMap ⟨fun t ↦
            rectProd (toRectMap (k := k) (M := x.1.pt) (N := y.1.pt) p.1 t)
              (toRectMap (k := k') (M := x.2.pt) (N := y.2.pt) p.2 t),
          (rectProd_continuous k k' x.1.pt y.1.pt x.2.pt y.2.pt).comp
            ((toRectMap (k := k) (M := x.1.pt) (N := y.1.pt) p.1).continuous.prodMk
              (toRectMap (k := k') (M := x.2.pt) (N := y.2.pt) p.2).continuous)⟩
      naturality := fun _ _ _ ↦ rfl }
  map_id x := by
    ext n u; apply ULift.ext; apply TopCat.hom_ext; apply ContinuousMap.ext; intro t
    exact rectProd_id k k' x.1.pt x.2.pt
  map_comp x y z := by
    ext n p; apply ULift.ext; apply TopCat.hom_ext; apply ContinuousMap.ext; intro t
    exact rectProd_comp
      (toRectMap (k := k) (M := x.1.pt) (N := y.1.pt) p.1.1 t)
      (toRectMap (k := k') (M := x.2.pt) (N := y.2.pt) p.1.2 t)
      (toRectMap (k := k) (M := y.1.pt) (N := z.1.pt) p.2.1 t)
      (toRectMap (k := k') (M := y.2.pt) (N := z.2.pt) p.2.2 t)

def ekMul (k k' : ℕ) : ek.{v} k ⊗ ek.{v} k' ⟶ ek.{v} (k + k') :=
  (coherentNerveProductIso (littleCubesCat.{v} k) (littleCubesCat.{v} k')).hom ≫
    simplicialNerveFunctor.map (ekBifunctorCat k k')

def succWithTop (k : WithTop ℕ) : WithTop ℕ :=
  match k with
  | some m => some (1 + m)
  | none => none

def ekInf (k : WithTop ℕ) : SSet.{v} :=
  match k with
  | some m => ek.{v} m
  | none => FinitePointed.nerve.{v}

def ekInfStruct (k : WithTop ℕ) : ekInf.{v} k ⟶ FinitePointed.nerve.{v} :=
  match k with
  | some m => ekStruct.{v} m
  | none => 𝟙 FinitePointed.nerve.{v}

def ekInfMul1 (k : WithTop ℕ) : ek.{v} 1 ⊗ ekInf.{v} k ⟶ ekInf.{v} (succWithTop k) :=
  match k with
  | some m => ekMul.{v} 1 m
  | none => (ekStruct.{v} 1 ▷ FinitePointed.nerve.{v}) ≫ smashNerve.{v}

structure AssocObj : Type v where
  pt : FinitePointed.{v}

abbrev AssocHom (M N : AssocObj.{v}) : Type v :=
  { p : (M.pt ⟶ N.pt) × (ULift.{v} (Fin M.pt.arity) → ULift.{v} (Fin M.pt.arity) → Prop) //
    (∀ i₁ i₂, p.2 i₁ i₂ → ∃ j, p.1.toFun (some i₁) = some j ∧ p.1.toFun (some i₂) = some j) ∧
    (∀ i j, p.1.toFun (some i) = some j → p.2 i i) ∧
    (∀ i₁ i₂ i₃, p.2 i₁ i₂ → p.2 i₂ i₃ → p.2 i₁ i₃) ∧
    (∀ i₁ i₂, p.2 i₁ i₂ → p.2 i₂ i₁ → i₁ = i₂) ∧
    (∀ i₁ i₂ j, p.1.toFun (some i₁) = some j → p.1.toFun (some i₂) = some j →
      p.2 i₁ i₂ ∨ p.2 i₂ i₁) }

instance instAssocCat : SmallCategory AssocObj.{v} where
  Hom := AssocHom
  id M := ⟨(𝟙 M.pt, fun i₁ i₂ ↦ i₁ = i₂),
    ⟨fun i₁ i₂ h ↦ ⟨i₁, rfl, h ▸ rfl⟩,
    fun _ _ _ ↦ rfl,
    fun _ _ _ h₁ h₂ ↦ h₁.trans h₂,
    fun _ _ h _ ↦ h,
    fun i₁ i₂ _ h₁ h₂ ↦ Or.inl (Option.some.inj (h₁.trans h₂.symm))⟩⟩
  comp {L M N} f g :=
    ⟨(f.1.1 ≫ g.1.1, fun i₁ i₂ ↦
      ∃ j₁ j₂ c, f.1.1.toFun (some i₁) = some j₁ ∧ f.1.1.toFun (some i₂) = some j₂ ∧
        g.1.1.toFun (some j₁) = some c ∧ g.1.1.toFun (some j₂) = some c ∧
        ((j₁ = j₂ ∧ f.1.2 i₁ i₂) ∨ (j₁ ≠ j₂ ∧ g.1.2 j₁ j₂))), by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro i₁ i₂ ⟨j₁, j₂, c, hf₁, hf₂, hg₁, hg₂, _⟩
        exact ⟨c, by change g.1.1.toFun (f.1.1.toFun (some i₁)) = some c; rw [hf₁, hg₁],
          by change g.1.1.toFun (f.1.1.toFun (some i₂)) = some c; rw [hf₂, hg₂]⟩
      · intro i c hic
        change g.1.1.toFun (f.1.1.toFun (some i)) = some c at hic
        cases hfi : f.1.1.toFun (some i) with
        | none => rw [hfi, g.1.1.map_point] at hic; cases hic
        | some j =>
          rw [hfi] at hic
          exact ⟨j, j, c, hfi, hfi, hic, hic, Or.inl ⟨rfl, f.2.2.1 i j hfi⟩⟩
      · rintro i₁ i₂ i₃ ⟨j₁, j₂, c, hf₁, hf₂, hg₁, hg₂, h12⟩
          ⟨j₂', j₃, c', hf₂', hf₃, hg₂', hg₃, h23⟩
        have hj2 : j₂ = j₂' := Option.some.inj (hf₂.symm.trans hf₂')
        subst hj2
        have hc : c = c' := Option.some.inj (hg₂.symm.trans hg₂')
        subst hc
        refine ⟨j₁, j₃, c, hf₁, hf₃, hg₁, hg₃, ?_⟩
        rcases h12 with ⟨rfl, h12⟩ | ⟨hne12, h12⟩
        · rcases h23 with ⟨rfl, h23⟩ | ⟨hne23, h23⟩
          · exact Or.inl ⟨rfl, f.2.2.2.1 _ _ _ h12 h23⟩
          · exact Or.inr ⟨hne23, h23⟩
        · rcases h23 with ⟨rfl, _⟩ | ⟨hne23, h23⟩
          · exact Or.inr ⟨hne12, h12⟩
          · by_cases h13 : j₁ = j₃
            · subst h13
              exact absurd (g.2.2.2.2.1 j₁ j₂ h12 h23) hne12
            · exact Or.inr ⟨h13, g.2.2.2.1 _ _ _ h12 h23⟩
      · rintro i₁ i₂ ⟨j₁, j₂, c, hf₁, hf₂, hg₁, hg₂, h12⟩
          ⟨j₂', j₁', c', hf₂', hf₁', hg₂', hg₁', h21⟩
        have hj1 : j₁ = j₁' := Option.some.inj (hf₁.symm.trans hf₁')
        have hj2 : j₂ = j₂' := Option.some.inj (hf₂.symm.trans hf₂')
        subst hj1; subst hj2
        rcases h12 with ⟨rfl, h12⟩ | ⟨hne12, h12⟩
        · rcases h21 with ⟨_, h21⟩ | ⟨hne, _⟩
          · exact f.2.2.2.2.1 i₁ i₂ h12 h21
          · exact absurd rfl hne
        · rcases h21 with ⟨hEq, _⟩ | ⟨_, h21⟩
          · exact absurd hEq.symm hne12
          · exact absurd (g.2.2.2.2.1 j₁ j₂ h12 h21) hne12
      · intro i₁ i₂ c h₁ h₂
        change g.1.1.toFun (f.1.1.toFun (some i₁)) = some c at h₁
        change g.1.1.toFun (f.1.1.toFun (some i₂)) = some c at h₂
        cases hf₁ : f.1.1.toFun (some i₁) with
        | none => rw [hf₁, g.1.1.map_point] at h₁; cases h₁
        | some j₁ =>
          cases hf₂ : f.1.1.toFun (some i₂) with
          | none => rw [hf₂, g.1.1.map_point] at h₂; cases h₂
          | some j₂ =>
            rw [hf₁] at h₁; rw [hf₂] at h₂
            by_cases hj : j₁ = j₂
            · subst hj
              rcases f.2.2.2.2.2 i₁ i₂ j₁ hf₁ hf₂ with h | h
              · exact Or.inl ⟨j₁, j₁, c, hf₁, hf₂, h₁, h₂, Or.inl ⟨rfl, h⟩⟩
              · exact Or.inr ⟨j₁, j₁, c, hf₂, hf₁, h₂, h₁, Or.inl ⟨rfl, h⟩⟩
            · rcases g.2.2.2.2.2 j₁ j₂ c h₁ h₂ with h | h
              · exact Or.inl ⟨j₁, j₂, c, hf₁, hf₂, h₁, h₂, Or.inr ⟨hj, h⟩⟩
              · exact Or.inr ⟨j₂, j₁, c, hf₂, hf₁, h₂, h₁, Or.inr ⟨Ne.symm hj, h⟩⟩⟩
  id_comp f := by
    refine Subtype.ext (Prod.ext (Category.id_comp _) ?_)
    funext i₁ i₂
    apply propext
    constructor
    · rintro ⟨j₁, j₂, c, hf₁, hf₂, hg₁, hg₂, h⟩
      have h1 : i₁ = j₁ := Option.some.inj hf₁
      have h2 : i₂ = j₂ := Option.some.inj hf₂
      subst h1; subst h2
      rcases h with ⟨hEq, _⟩ | ⟨_, h⟩
      · subst hEq; exact f.2.2.1 i₁ c hg₁
      · exact h
    · intro h
      obtain ⟨c, hc₁, hc₂⟩ := f.2.1 i₁ i₂ h
      by_cases heq : i₁ = i₂
      · subst heq; exact ⟨i₁, i₁, c, rfl, rfl, hc₁, hc₂, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨i₁, i₂, c, rfl, rfl, hc₁, hc₂, Or.inr ⟨heq, h⟩⟩
  comp_id f := by
    refine Subtype.ext (Prod.ext (Category.comp_id _) ?_)
    funext i₁ i₂
    apply propext
    constructor
    · rintro ⟨j₁, j₂, c, hf₁, hf₂, hg₁, hg₂, h⟩
      have h1 : j₁ = c := Option.some.inj hg₁
      have h2 : j₂ = c := Option.some.inj hg₂
      subst h1; subst h2
      rcases h with ⟨_, h⟩ | ⟨hne, _⟩
      · exact h
      · exact absurd rfl hne
    · intro h
      obtain ⟨c, hc₁, hc₂⟩ := f.2.1 i₁ i₂ h
      exact ⟨c, c, c, hc₁, hc₂, rfl, rfl, Or.inl ⟨rfl, h⟩⟩
  assoc f g h := by
    refine Subtype.ext (Prod.ext (Category.assoc _ _ _) ?_)
    funext i₁ i₂
    apply propext
    constructor
    · rintro ⟨k₁, k₂, d, hfg₁, hfg₂, hh₁, hh₂, hrel⟩
      change g.1.1.toFun (f.1.1.toFun (some i₁)) = some k₁ at hfg₁
      change g.1.1.toFun (f.1.1.toFun (some i₂)) = some k₂ at hfg₂
      cases hf₁ : f.1.1.toFun (some i₁) with
      | none => rw [hf₁, g.1.1.map_point] at hfg₁; cases hfg₁
      | some j₁ =>
        cases hf₂ : f.1.1.toFun (some i₂) with
        | none => rw [hf₂, g.1.1.map_point] at hfg₂; cases hfg₂
        | some j₂ =>
          rw [hf₁] at hfg₁; rw [hf₂] at hfg₂
          refine ⟨j₁, j₂, d, hf₁, hf₂,
            by change h.1.1.toFun (g.1.1.toFun (some j₁)) = some d; rw [hfg₁, hh₁],
            by change h.1.1.toFun (g.1.1.toFun (some j₂)) = some d; rw [hfg₂, hh₂], ?_⟩
          rcases hrel with ⟨rfl, ⟨j₁', j₂', k', hf₁', hf₂', hg₁', hg₂', hr⟩⟩ | ⟨hkne, hrel⟩
          · have h1 := Option.some.inj (hf₁.symm.trans hf₁')
            have h2 := Option.some.inj (hf₂.symm.trans hf₂')
            subst h1; subst h2
            rcases hr with ⟨rfl, hfrel⟩ | ⟨hjne, hgrel⟩
            · exact Or.inl ⟨rfl, hfrel⟩
            · exact Or.inr ⟨hjne, ⟨k₁, k₁, d, hfg₁, hfg₂, hh₁, hh₂, Or.inl ⟨rfl, hgrel⟩⟩⟩
          · have hjne : j₁ ≠ j₂ := fun heq ↦ by
              subst heq; exact hkne (Option.some.inj (hfg₁.symm.trans hfg₂))
            exact Or.inr ⟨hjne, ⟨k₁, k₂, d, hfg₁, hfg₂, hh₁, hh₂, Or.inr ⟨hkne, hrel⟩⟩⟩
    · rintro ⟨j₁, j₂, d, hf₁, hf₂, hgh₁, hgh₂, hrel⟩
      change h.1.1.toFun (g.1.1.toFun (some j₁)) = some d at hgh₁
      change h.1.1.toFun (g.1.1.toFun (some j₂)) = some d at hgh₂
      cases hg₁ : g.1.1.toFun (some j₁) with
      | none => rw [hg₁, h.1.1.map_point] at hgh₁; cases hgh₁
      | some k₁ =>
        cases hg₂ : g.1.1.toFun (some j₂) with
        | none => rw [hg₂, h.1.1.map_point] at hgh₂; cases hgh₂
        | some k₂ =>
          rw [hg₁] at hgh₁; rw [hg₂] at hgh₂
          refine ⟨k₁, k₂, d,
            by change g.1.1.toFun (f.1.1.toFun (some i₁)) = some k₁; rw [hf₁, hg₁],
            by change g.1.1.toFun (f.1.1.toFun (some i₂)) = some k₂; rw [hf₂, hg₂],
            hgh₁, hgh₂, ?_⟩
          rcases hrel with ⟨rfl, hfrel⟩ | ⟨hjne, ⟨k₁', k₂', d', hg₁', hg₂', hh₁', hh₂', hr⟩⟩
          · have hk : k₁ = k₂ := Option.some.inj (hg₁.symm.trans hg₂)
            subst hk
            exact Or.inl ⟨rfl, ⟨j₁, j₁, k₁, hf₁, hf₂, hg₁, hg₂, Or.inl ⟨rfl, hfrel⟩⟩⟩
          · have h1 := Option.some.inj (hg₁.symm.trans hg₁')
            have h2 := Option.some.inj (hg₂.symm.trans hg₂')
            subst h1; subst h2
            rcases hr with ⟨rfl, hgrel⟩ | ⟨hkne, hhrel⟩
            · exact Or.inl ⟨rfl, ⟨j₁, j₂, k₁, hf₁, hf₂, hg₁, hg₂, Or.inr ⟨hjne, hgrel⟩⟩⟩
            · exact Or.inr ⟨hkne, hhrel⟩

def rectToAssoc {M N : FinitePointed.{v}} (f : RectHom 1 M N) :
    AssocObj.mk M ⟶ AssocObj.mk N :=
  ⟨(f.1.1, fun i₁ i₂ ↦ ∃ j, f.1.1.toFun (some i₁) = some j ∧ f.1.1.toFun (some i₂) = some j ∧
    (i₁ = i₂ ∨ (f.1.2.down i₁.down 0).2 + (f.1.2.down i₁.down 0).1 ≤
      (f.1.2.down i₂.down 0).2 - (f.1.2.down i₂.down 0).1)), by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro i₁ i₂ ⟨j, h₁, h₂, _⟩; exact ⟨j, h₁, h₂⟩
    · intro i j h; exact ⟨j, h, h, Or.inl rfl⟩
    · rintro i₁ i₂ i₃ ⟨j, h₁, h₂, r12⟩ ⟨j', h₂', h₃, r23⟩
      have hj : j = j' := Option.some.inj (h₂.symm.trans h₂')
      subst hj
      refine ⟨j, h₁, h₃, ?_⟩
      rcases r12 with rfl | r12
      · exact r23
      · rcases r23 with rfl | r23
        · exact Or.inr r12
        · right
          have ha₂ := (f.2.2.1 i₂.down j h₂ 0).1
          linarith
    · rintro i₁ i₂ ⟨j, h₁, h₂, r12⟩ ⟨j', h₂', h₁', r21⟩
      rcases r12 with rfl | r12
      · rfl
      · rcases r21 with rfl | r21
        · rfl
        · have ha₁ := (f.2.2.1 i₁.down j h₁ 0).1
          have ha₂ := (f.2.2.1 i₂.down j h₂ 0).1
          linarith
    · intro i₁ i₂ j h₁ h₂
      by_cases heq : i₁ = i₂
      · exact Or.inl ⟨j, h₁, h₂, Or.inl heq⟩
      · have hne : i₁.down ≠ i₂.down := fun h ↦ heq (by cases i₁; cases i₂; simp_all)
        obtain ⟨r, hr⟩ := f.2.2.2 i₁.down i₂.down j hne h₁ h₂
        have hr0 : r = 0 := Subsingleton.elim _ _
        subst hr0
        rcases hr with hr | hr
        · exact Or.inl ⟨j, h₁, h₂, Or.inr hr⟩
        · exact Or.inr ⟨j, h₂, h₁, Or.inr hr⟩⟩

theorem rectToAssoc_comp {L M N : FinitePointed.{v}} (f : RectHom 1 L M) (g : RectHom 1 M N) :
    (rectToAssoc (rectComp f g) : AssocObj.mk L ⟶ AssocObj.mk N) =
      (rectToAssoc f : AssocObj.mk L ⟶ AssocObj.mk M) ≫
        (rectToAssoc g : AssocObj.mk M ⟶ AssocObj.mk N) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext i₁ i₂
  cases i₁ with
  | up i₁ =>
    cases i₂ with
    | up i₂ =>
      apply propext
      constructor
      · rintro ⟨c, hc₁, hc₂, hle⟩
        change g.1.1.toFun (f.1.1.toFun (some ⟨i₁⟩)) = some c at hc₁
        change g.1.1.toFun (f.1.1.toFun (some ⟨i₂⟩)) = some c at hc₂
        cases hf₁ : f.1.1.toFun (some ⟨i₁⟩) with
        | none => rw [hf₁, g.1.1.map_point] at hc₁; cases hc₁
        | some j₁ =>
          cases hf₂ : f.1.1.toFun (some ⟨i₂⟩) with
          | none => rw [hf₂, g.1.1.map_point] at hc₂; cases hc₂
          | some j₂ =>
            rw [hf₁] at hc₁; rw [hf₂] at hc₂
            refine ⟨j₁, j₂, c, hf₁, hf₂, hc₁, hc₂, ?_⟩
            by_cases hj : j₁ = j₂
            · subst hj
              left
              refine ⟨rfl, j₁, hf₁, hf₂, ?_⟩
              rcases hle with hEq | hle
              · exact Or.inl hEq
              · right
                simp only [rectComp, hf₁, hf₂, hc₁] at hle
                have hga := (g.2.2.1 j₁.down c hc₁ 0).1
                nlinarith
            · right
              refine ⟨hj, c, hc₁, hc₂, Or.inr ?_⟩
              have hjne : j₁.down ≠ j₂.down := fun h ↦ hj (by cases j₁; cases j₂; simp_all)
              obtain ⟨r, hr⟩ := g.2.2.2 j₁.down j₂.down c hjne hc₁ hc₂
              have : r = 0 := Subsingleton.elim _ _
              subst this
              rcases hr with hr | hr
              · exact hr
              · rcases hle with hEq | hle
                · exact absurd (Option.some.inj (hf₁.symm.trans (hEq ▸ hf₂))) hj
                · simp only [rectComp, hf₁, hf₂, hc₁, hc₂] at hle
                  have hfa₁ := f.2.2.1 i₁ j₁ hf₁ 0
                  have hfa₂ := f.2.2.1 i₂ j₂ hf₂ 0
                  have hga₁ := g.2.2.1 j₁.down c hc₁ 0
                  have hga₂ := g.2.2.1 j₂.down c hc₂ 0
                  nlinarith
      · rintro ⟨j₁, j₂, c, hf₁, hf₂, hc₁, hc₂, hrel⟩
        change f.1.1.toFun (some ⟨i₁⟩) = some j₁ at hf₁
        change f.1.1.toFun (some ⟨i₂⟩) = some j₂ at hf₂
        change g.1.1.toFun (some j₁) = some c at hc₁
        change g.1.1.toFun (some j₂) = some c at hc₂
        refine ⟨c, by change g.1.1.toFun (f.1.1.toFun (some ⟨i₁⟩)) = some c; rw [hf₁, hc₁],
          by change g.1.1.toFun (f.1.1.toFun (some ⟨i₂⟩)) = some c; rw [hf₂, hc₂], ?_⟩
        rcases hrel with ⟨rfl, ⟨j', hf₁', hf₂', hr⟩⟩ | ⟨hjne, ⟨c', hc₁', hc₂', hr⟩⟩
        · rcases hr with hEq | hr
          · exact Or.inl hEq
          · right
            simp only [rectComp, hf₁, hf₂, hc₁]
            have hga := (g.2.2.1 j₁.down c hc₁ 0).1
            nlinarith
        · rcases hr with hEq | hr
          · exact absurd hEq hjne
          · right
            simp only [rectComp, hf₁, hf₂, hc₁, hc₂]
            have hfa₁ := f.2.2.1 i₁ j₁ hf₁ 0
            have hfa₂ := f.2.2.1 i₂ j₂ hf₂ 0
            have hga₁ := g.2.2.1 j₁.down c hc₁ 0
            have hga₂ := g.2.2.1 j₂.down c hc₂ 0
            nlinarith

def e1ToAssocCat : littleCubesCat.{v} 1 ⟶ discreteSimplicialCategory (Cat.of AssocObj.{v}) where
  obj M := ⟨M.pt⟩
  map M N :=
    { app := fun n ↦ ↾fun f ↦
        rectToAssoc (toRectMap (k := 1) (M := M.pt) (N := N.pt) f (toTopPoint n.unop))
      naturality := fun m n φ ↦ by
        apply ConcreteCategory.hom_ext
        intro f
        set fm := toRectMap (k := 1) (M := M.pt) (N := N.pt) f
        refine (?_ : rectToAssoc (fm ((SimplexCategory.toTop.{v}.map φ.unop) (toTopPoint n.unop))) =
            rectToAssoc (fm (toTopPoint m.unop))).trans
          (discreteSimplicialHom_restrict (C := Cat.of AssocObj.{v}) (x := ⟨M.pt⟩) (y := ⟨N.pt⟩) φ
            (rectToAssoc (fm (toTopPoint m.unop)))).symm
        have hconn := toTop_isPreconnected m.unop
        have hfun : ∀ t : SimplexCategory.toTop.{v}.obj m.unop,
            (fm t).1.1 = (fm (toTopPoint m.unop)).1.1 := by
          intro t
          have hcont : Continuous (fun s : SimplexCategory.toTop.{v}.obj m.unop ↦ (fm s).1.1) :=
            continuous_fst.comp (continuous_subtype_val.comp fm.continuous)
          have hsub : Set.univ ⊆ (Set.ofPred fun s : SimplexCategory.toTop.{v}.obj m.unop ↦
              (fm s).1.1 = (fm (toTopPoint m.unop)).1.1) :=
            hconn.subset_isClopen
              ((isClopen_discrete {(fm (toTopPoint m.unop)).1.1}).preimage hcont)
              ⟨toTopPoint m.unop, Set.mem_univ _, rfl⟩
          exact hsub (Set.mem_univ t)
        have h1 : (fm ((SimplexCategory.toTop.{v}.map φ.unop) (toTopPoint n.unop))).1.1 =
            (fm (toTopPoint m.unop)).1.1 := hfun _
        refine Subtype.ext (Prod.ext h1 ?_)
        funext i₁ i₂
        apply propext
        by_cases hfib : ∃ j, (fm (toTopPoint m.unop)).1.1.toFun (some i₁) = some j ∧
            (fm (toTopPoint m.unop)).1.1.toFun (some i₂) = some j
        · rcases hfib with ⟨j, hj₁, hj₂⟩
          by_cases heq : i₁ = i₂
          · subst heq
            dsimp only [rectToAssoc]
            rw [h1, hj₁]
            simp
          · have hne : i₁.down ≠ i₂.down := fun h ↦ heq (by cases i₁; cases i₂; simp_all)
            set S := Set.ofPred fun t : SimplexCategory.toTop.{v}.obj m.unop ↦
              ((fm t).1.2.down i₁.down 0).2 + ((fm t).1.2.down i₁.down 0).1 ≤
              ((fm t).1.2.down i₂.down 0).2 - ((fm t).1.2.down i₂.down 0).1
            set T := Set.ofPred fun t : SimplexCategory.toTop.{v}.obj m.unop ↦
              ((fm t).1.2.down i₂.down 0).2 + ((fm t).1.2.down i₂.down 0).1 ≤
              ((fm t).1.2.down i₁.down 0).2 - ((fm t).1.2.down i₁.down 0).1
            have hc1 : Continuous (fun t : SimplexCategory.toTop.{v}.obj m.unop ↦
                (fm t).1.2.down i₁.down 0) :=
              (continuous_apply 0).comp ((continuous_apply i₁.down).comp
                (continuous_uliftDown.comp (continuous_snd.comp
                  (continuous_subtype_val.comp fm.continuous))))
            have hc2 : Continuous (fun t : SimplexCategory.toTop.{v}.obj m.unop ↦
                (fm t).1.2.down i₂.down 0) :=
              (continuous_apply 0).comp ((continuous_apply i₂.down).comp
                (continuous_uliftDown.comp (continuous_snd.comp
                  (continuous_subtype_val.comp fm.continuous))))
            have hScl : IsClosed S :=
              isClosed_le ((continuous_snd.comp hc1).add (continuous_fst.comp hc1))
                ((continuous_snd.comp hc2).sub (continuous_fst.comp hc2))
            have hTcl : IsClosed T :=
              isClosed_le ((continuous_snd.comp hc2).add (continuous_fst.comp hc2))
                ((continuous_snd.comp hc1).sub (continuous_fst.comp hc1))
            have hcompl : Sᶜ = T := by
              ext t
              constructor
              · intro ht
                obtain ⟨r, hr⟩ := (fm t).2.2.2 i₁.down i₂.down j hne
                  (by rw [hfun t]; exact hj₁) (by rw [hfun t]; exact hj₂)
                have : r = 0 := Subsingleton.elim _ _
                subst this
                exact hr.resolve_left ht
              · intro ht hst
                change ((fm t).1.2.down i₂.down 0).2 + ((fm t).1.2.down i₂.down 0).1 ≤
                  ((fm t).1.2.down i₁.down 0).2 - ((fm t).1.2.down i₁.down 0).1 at ht
                change ((fm t).1.2.down i₁.down 0).2 + ((fm t).1.2.down i₁.down 0).1 ≤
                  ((fm t).1.2.down i₂.down 0).2 - ((fm t).1.2.down i₂.down 0).1 at hst
                have ha₁ := ((fm t).2.2.1 i₁.down j (by rw [hfun t]; exact hj₁) 0).1
                have ha₂ := ((fm t).2.2.1 i₂.down j (by rw [hfun t]; exact hj₂) 0).1
                linarith
            have hSclopen : IsClopen S := ⟨hScl, by rw [← isClosed_compl_iff, hcompl]; exact hTcl⟩
            simp only [rectToAssoc, h1, heq, false_or]
            constructor
            · rintro ⟨j', hj₁', hj₂', hle⟩
              refine ⟨j, hj₁, hj₂, ?_⟩
              by_contra hnot
              have hsub : Set.univ ⊆ Sᶜ :=
                hconn.subset_isClopen hSclopen.compl ⟨toTopPoint m.unop, Set.mem_univ _, hnot⟩
              exact hsub (Set.mem_univ _) hle
            · rintro ⟨j', hj₁', hj₂', hle⟩
              refine ⟨j, hj₁, hj₂, ?_⟩
              have hsub : Set.univ ⊆ S :=
                hconn.subset_isClopen hSclopen ⟨toTopPoint m.unop, Set.mem_univ _, hle⟩
              exact hsub (Set.mem_univ _)
        · simp only [rectToAssoc, h1]
          constructor
          · rintro ⟨j, h₁', h₂', _⟩; exact absurd ⟨j, h₁', h₂'⟩ hfib
          · rintro ⟨j, h₁', h₂', _⟩; exact absurd ⟨j, h₁', h₂'⟩ hfib }
  map_id M := by
    ext n : 2
    ext u
    refine Subtype.ext (Prod.ext rfl ?_)
    funext i₁ i₂
    apply propext
    simp only [rectToAssoc]
    constructor
    · rintro ⟨j, h₁, h₂, _⟩
      exact Option.some.inj (h₁.trans h₂.symm)
    · rintro rfl
      exact ⟨i₁, rfl, rfl, Or.inl rfl⟩
  map_comp L M N := by
    ext n : 2
    ext p
    exact rectToAssoc_comp
      (toRectMap (k := 1) (M := L.pt) (N := M.pt) p.1 (toTopPoint n.unop))
      (toRectMap (k := 1) (M := M.pt) (N := N.pt) p.2 (toTopPoint n.unop))

def e1ToAssoc : ek.{v} 1 ⟶ nerve AssocObj.{v} :=
  simplicialNerveFunctor.map e1ToAssocCat ≫ (discreteSimplicialNerveIso AssocObj.{v}).inv

structure LMObj : Type v where
  base : AssocObj.{v}
  marked : Set (ULift.{v} (Fin base.pt.arity))

instance instLMCat : SmallCategory LMObj.{v} where
  Hom A B := { f : A.base ⟶ B.base //
    (∀ i ∈ A.marked, ∀ j, f.1.1.toFun (some i) = some j → j ∈ B.marked) ∧
    (∀ j ∈ B.marked, ∃ i ∈ A.marked, f.1.1.toFun (some i) = some j ∧
      (∀ i' ∈ A.marked, f.1.1.toFun (some i') = some j → i' = i) ∧
      (∀ i', f.1.1.toFun (some i') = some j → f.1.2 i' i)) }
  id A := ⟨𝟙 A.base,
    ⟨fun i hi j hj ↦ (Option.some.inj hj).symm ▸ hi,
    fun j hj ↦ ⟨j, hj, rfl, fun _ _ h ↦ Option.some.inj h, fun _ h ↦ Option.some.inj h⟩⟩⟩
  comp {A B C} f g := ⟨f.1 ≫ g.1, by
    refine ⟨?_, ?_⟩
    · intro i hi c hic
      change g.1.1.1.toFun (f.1.1.1.toFun (some i)) = some c at hic
      cases hfi : f.1.1.1.toFun (some i) with
      | none => rw [hfi, g.1.1.1.map_point] at hic; cases hic
      | some j =>
        rw [hfi] at hic
        exact g.2.1 j (f.2.1 i hi j hfi) c hic
    · intro c hc
      obtain ⟨j, hjB, hgj, hjuniq, hjmax⟩ := g.2.2 c hc
      obtain ⟨i, hiA, hfi, hiuniq, himax⟩ := f.2.2 j hjB
      refine ⟨i, hiA, by change g.1.1.1.toFun (f.1.1.1.toFun (some i)) = some c; rw [hfi, hgj],
        ?_, ?_⟩
      · intro i' hi' hcomp
        change g.1.1.1.toFun (f.1.1.1.toFun (some i')) = some c at hcomp
        cases hfi' : f.1.1.1.toFun (some i') with
        | none => rw [hfi', g.1.1.1.map_point] at hcomp; cases hcomp
        | some j' =>
          rw [hfi'] at hcomp
          have hjj : j' = j := hjuniq j' (f.2.1 i' hi' j' hfi') hcomp
          subst hjj
          exact hiuniq i' hi' hfi'
      · intro i' hcomp
        change g.1.1.1.toFun (f.1.1.1.toFun (some i')) = some c at hcomp
        cases hfi' : f.1.1.1.toFun (some i') with
        | none => rw [hfi', g.1.1.1.map_point] at hcomp; cases hcomp
        | some j' =>
          rw [hfi'] at hcomp
          refine ⟨j', j, c, hfi', hfi, hcomp, hgj, ?_⟩
          by_cases hjj : j' = j
          · subst hjj; exact Or.inl ⟨rfl, himax i' hfi'⟩
          · exact Or.inr ⟨hjj, hjmax j' hcomp⟩⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

def lmToAssoc : LMObj.{v} ⥤ AssocObj.{v} where
  obj A := A.base
  map f := f.1

def assocToLM : AssocObj.{v} ⥤ LMObj.{v} where
  obj M := ⟨M, ∅⟩
  map f := ⟨f, ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩⟩

def LME1 : SSet.{v} :=
  pullback (nerveMap lmToAssoc.{v}) e1ToAssoc.{v}

def lmE1ToLM : LME1.{v} ⟶ nerve LMObj.{v} :=
  pullback.fst _ _

def lmE1ToE1 : LME1.{v} ⟶ ek.{v} 1 :=
  pullback.snd _ _

def e1ToLME1 : ek.{v} 1 ⟶ LME1.{v} :=
  pullback.lift (e1ToAssoc ≫ nerveMap assocToLM) (𝟙 (ek 1)) (by
    rw [Category.assoc, Category.id_comp]
    have hcomp : nerveMap assocToLM.{v} ≫ nerveMap lmToAssoc.{v} = 𝟙 (nerve AssocObj.{v}) := by
      ext n : 2
      rfl
    rw [hcomp, Category.comp_id])

def mLMVertex : (nerve LMObj.{v}) _⦋0⦌ :=
  ComposableArrows.mk₀ ⟨⟨FinitePointed.obj 1⟩, {⟨0⟩}⟩

def isInertEdge {Y : SSet.{v}} (q : Y ⟶ FinitePointed.nerve.{v})
    (e : (Δ[1] : SSet.{v}) ⟶ Y) : Prop :=
  (∃ (M N : FinitePointed.{v}) (f : M ⟶ N), e ≫ q = nerveEdge f ∧
    ∀ i : ULift.{v} (Fin N.arity), ∃! x : Option (ULift.{v} (Fin M.arity)), f.toFun x = some i) ∧
    IsCocartesianEdge q e

theorem yonedaEquiv_symm_map_eq {X : SSet.{v}} {m n : SimplexCategoryᵒᵖ}
    (φ : m ⟶ n) (x : X.obj m) :
    SSet.stdSimplex.map φ.unop ≫ SSet.yonedaEquiv.symm x =
      SSet.yonedaEquiv.symm (X.map φ x) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  rfl

/-- Fibered left-module ∞-operad `LMod_R(C)⊗ ⟶ Eₖ⊗` for `0 ≤ k ≤ ∞`. -/
def LModOperadInf {k : WithTop ℕ} {X : SSet.{v}} (p : X ⟶ ekInf.{v} (succWithTop k))
    (R : ekInf.{v} (succWithTop k) ⟶ X) : SSet.{v} :=
  let μ : ek 1 ⊗ ekInf k ⟶ ekInf (succWithTop k) := ekInfMul1 k
  { obj := fun n ↦
      { d : (ekInf k).obj n × (LME1 ⊗ (Δ[n.unop.len] : SSet.{v}) ⟶ X) //
        d.2 ≫ p = (lmE1ToE1 ⊗ₘ SSet.yonedaEquiv.symm d.1) ≫ μ ∧
        (e1ToLME1 ▷ (Δ[n.unop.len] : SSet.{v})) ≫ d.2 =
          (𝟙 (ek 1) ⊗ₘ SSet.yonedaEquiv.symm d.1) ≫ μ ≫ R ∧
        ∀ (v0 : ⦋0⦌ ⟶ n.unop) (e : (Δ[1] : SSet.{v}) ⟶ LME1),
          isInertEdge (lmE1ToE1 ≫ ekStruct 1) e →
          isInertEdge (p ≫ ekInfStruct (succWithTop k))
            (e ≫ lift (𝟙 LME1) (stdSimplex.isTerminalObj₀.from LME1 ≫ SSet.stdSimplex.map v0) ≫ d.2) }
    map := fun {m n} φ ↦ ↾fun d ↦
      ⟨((ekInf k).map φ d.1.1, (LME1 ◁ SSet.stdSimplex.map φ.unop) ≫ d.1.2), by
        refine ⟨?_, ?_, ?_⟩
        · rw [Category.assoc, d.2.1, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
            Category.id_comp, yonedaEquiv_symm_map_eq]
        · rw [← whisker_exchange_assoc, d.2.2.1, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
            Category.id_comp, yonedaEquiv_symm_map_eq]
        · intro v0 e he
          have hv := d.2.2.2 (v0 ≫ φ.unop) e he
          have hlift : lift (𝟙 LME1.{v}) (stdSimplex.isTerminalObj₀.{v}.from LME1.{v} ≫
              SSet.stdSimplex.map v0) ≫ (LME1.{v} ◁ SSet.stdSimplex.map φ.unop) =
              lift (𝟙 LME1.{v}) (stdSimplex.isTerminalObj₀.{v}.from LME1.{v} ≫
                SSet.stdSimplex.map (v0 ≫ φ.unop)) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp [SSet.stdSimplex.map_comp, Category.assoc]
          simpa [Category.assoc, hlift] using hv⟩
    map_id := fun _ ↦ by
      apply ConcreteCategory.hom_ext
      intro d
      refine Subtype.ext (Prod.ext (by simp) ?_)
      simp
    map_comp := fun _ _ ↦ by
      apply ConcreteCategory.hom_ext
      intro d
      refine Subtype.ext (Prod.ext (by simp) ?_)
      simp [Category.assoc] }

def lmodProjInf {k : WithTop ℕ} {X : SSet.{v}} (p : X ⟶ ekInf.{v} (succWithTop k))
    (R : ekInf.{v} (succWithTop k) ⟶ X) : LModOperadInf p R ⟶ ekInf.{v} k where
  app _ := ↾fun d ↦ d.1.1
  naturality _ _ _ := rfl

def lmodForgetInfToX {k : WithTop ℕ} {X : SSet.{v}} (p : X ⟶ ekInf.{v} (succWithTop k))
    (R : ekInf.{v} (succWithTop k) ⟶ X) (m : LME1.{v} _⦋0⦌) : LModOperadInf p R ⟶ X where
  app n := ↾fun d ↦ SSet.yonedaEquiv
    (lift (SSet.const (X := (Δ[n.unop.len] : SSet.{v})) m) (𝟙 (Δ[n.unop.len] : SSet.{v})) ≫ d.1.2)
  naturality {a b} φ := by
    apply ConcreteCategory.hom_ext
    intro d
    have hlift : lift (SSet.const (X := (Δ[b.unop.len] : SSet.{v})) m)
        (𝟙 (Δ[b.unop.len] : SSet.{v})) ≫ (LME1.{v} ◁ SSet.stdSimplex.map φ.unop) =
        SSet.stdSimplex.map φ.unop ≫ lift (SSet.const (X := (Δ[a.unop.len] : SSet.{v})) m)
          (𝟙 (Δ[a.unop.len] : SSet.{v})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst, Category.assoc, CartesianMonoidalCategory.lift_fst,
          SSet.comp_const]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
          Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
    change SSet.yonedaEquiv (lift (SSet.const (X := (Δ[b.unop.len] : SSet.{v})) m)
        (𝟙 (Δ[b.unop.len] : SSet.{v})) ≫
        (LME1.{v} ◁ SSet.stdSimplex.map φ.unop) ≫ d.1.2) =
      X.map φ (SSet.yonedaEquiv (lift (SSet.const (X := (Δ[a.unop.len] : SSet.{v})) m)
        (𝟙 (Δ[a.unop.len] : SSet.{v})) ≫ d.1.2))
    rw [← Category.assoc, hlift, Category.assoc]
    exact (SSet.yonedaEquiv_naturality φ.unop
      (lift (SSet.const (X := (Δ[a.unop.len] : SSet.{v})) m)
        (𝟙 (Δ[a.unop.len] : SSet.{v})) ≫ d.1.2)).symm

/-- The ∞-category `Alg_{/O}(X)` of ∞-operad sections of `p : X ⟶ O`. -/
def AlgOver {O X : SSet.{v}} (r : O ⟶ FinitePointed.nerve.{v}) (p : X ⟶ O) : SSet.{v} :=
  { obj := fun n ↦
      { F : O ⊗ (Δ[n.unop.len] : SSet.{v}) ⟶ X //
        F ≫ p = fst O _ ∧
        ∀ (v0 : ⦋0⦌ ⟶ n.unop) (e : (Δ[1] : SSet.{v}) ⟶ O),
          isInertEdge r e →
          isInertEdge (p ≫ r)
            (e ≫ lift (𝟙 O) (stdSimplex.isTerminalObj₀.from O ≫ SSet.stdSimplex.map v0) ≫ F) }
    map := fun {m n} φ ↦ ↾fun F ↦
      ⟨(O ◁ SSet.stdSimplex.map φ.unop) ≫ F.1, by
        refine ⟨?_, ?_⟩
        · rw [Category.assoc, F.2.1, CartesianMonoidalCategory.whiskerLeft_fst]
        · intro v0 e he
          have hv := F.2.2 (v0 ≫ φ.unop) e he
          have hlift : lift (𝟙 O) (stdSimplex.isTerminalObj₀.from O ≫
              SSet.stdSimplex.map v0) ≫ (O ◁ SSet.stdSimplex.map φ.unop) =
              lift (𝟙 O) (stdSimplex.isTerminalObj₀.from O ≫
                SSet.stdSimplex.map (v0 ≫ φ.unop)) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp [SSet.stdSimplex.map_comp, Category.assoc]
          simpa [Category.assoc, hlift] using hv⟩
    map_id := fun _ ↦ by
      apply ConcreteCategory.hom_ext
      intro F
      exact Subtype.ext (by simp)
    map_comp := fun _ _ ↦ by
      apply ConcreteCategory.hom_ext
      intro F
      exact Subtype.ext (by simp [Category.assoc]) }

def algEval {O X : SSet.{v}} (r : O ⟶ FinitePointed.nerve.{v}) (p : X ⟶ O) (v0 : O _⦋0⦌) :
    AlgOver r p ⟶ X where
  app n := ↾fun F ↦ SSet.yonedaEquiv
    (lift (SSet.const (X := (Δ[n.unop.len] : SSet.{v})) v0) (𝟙 (Δ[n.unop.len] : SSet.{v})) ≫ F.1)
  naturality {a b} φ := by
    apply ConcreteCategory.hom_ext
    intro F
    have hlift : lift (SSet.const (X := (Δ[b.unop.len] : SSet.{v})) v0)
        (𝟙 (Δ[b.unop.len] : SSet.{v})) ≫ (O ◁ SSet.stdSimplex.map φ.unop) =
        SSet.stdSimplex.map φ.unop ≫ lift (SSet.const (X := (Δ[a.unop.len] : SSet.{v})) v0)
          (𝟙 (Δ[a.unop.len] : SSet.{v})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst, Category.assoc, CartesianMonoidalCategory.lift_fst,
          SSet.comp_const]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
          Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
    change SSet.yonedaEquiv (lift (SSet.const (X := (Δ[b.unop.len] : SSet.{v})) v0)
        (𝟙 (Δ[b.unop.len] : SSet.{v})) ≫ (O ◁ SSet.stdSimplex.map φ.unop) ≫ F.1) =
      X.map φ (SSet.yonedaEquiv (lift (SSet.const (X := (Δ[a.unop.len] : SSet.{v})) v0)
        (𝟙 (Δ[a.unop.len] : SSet.{v})) ≫ F.1))
    rw [← Category.assoc, hlift, Category.assoc]
    exact (SSet.yonedaEquiv_naturality φ.unop
      (lift (SSet.const (X := (Δ[a.unop.len] : SSet.{v})) v0)
        (𝟙 (Δ[a.unop.len] : SSet.{v})) ≫ F.1)).symm

def algToFiber {O X : SSet.{v}} (r : O ⟶ FinitePointed.nerve.{v}) (p : X ⟶ O) (v0 : O _⦋0⦌) :
    AlgOver r p ⟶ pullback p (SSet.const v0 : (Δ[0] : SSet.{v}) ⟶ O) :=
  pullback.lift (algEval r p v0) (stdSimplex.isTerminalObj₀.from _) (by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro F
    change SSet.yonedaEquiv (lift (SSet.const (X := (Δ[n.unop.len] : SSet.{v})) v0)
        (𝟙 (Δ[n.unop.len] : SSet.{v})) ≫ F.1 ≫ p) =
      (SSet.const (X := AlgOver r p) v0).app n F
    rw [F.2.1, CartesianMonoidalCategory.lift_fst]
    rfl)

def lmodFiberToSpFiber {k : WithTop ℕ} {SpMon : SSet.{v}}
    (q : SpMon ⟶ FinitePointed.nerve.{v})
    (R : ekInf.{v} (succWithTop k) ⟶ pullback q (ekInfStruct (succWithTop k)))
    (m : LME1.{v} _⦋0⦌) (v0 : (ekInf.{v} k) _⦋0⦌)
    (hvm : (ekInfStruct (succWithTop k)).app (op ⦋0⦌)
      ((ekInfMul1 k).app (op ⦋0⦌) (lmE1ToE1.app (op ⦋0⦌) m, v0)) =
      ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    pullback (lmodProjInf (pullback.snd q (ekInfStruct (succWithTop k))) R)
        (SSet.const v0 : (Δ[0] : SSet.{v}) ⟶ ekInf.{v} k) ⟶
      pullback q (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
        (Δ[0] : SSet.{v}) ⟶ FinitePointed.nerve.{v}) :=
  let pk := pullback.snd q (ekInfStruct (succWithTop k))
  let proj := lmodProjInf pk R
  let cv : (Δ[0] : SSet.{v}) ⟶ ekInf.{v} k := SSet.const v0
  let pFst : pullback proj cv ⟶ LModOperadInf pk R := pullback.fst proj cv
  let pSnd : pullback proj cv ⟶ (Δ[0] : SSet.{v}) := pullback.snd proj cv
  pullback.lift
    (pFst ≫ lmodForgetInfToX pk R m ≫ pullback.fst q (ekInfStruct (succWithTop k)))
    (stdSimplex.isTerminalObj₀.from _) (by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro z
      have hcond : pFst ≫ proj = pSnd ≫ cv := pullback.condition
      have hz0 : proj.app n (pFst.app n z) = cv.app n (pSnd.app n z) :=
        ConcreteCategory.congr_hom (congrArg (fun f : pullback proj cv ⟶ ekInf.{v} k ↦ f.app n) hcond) z
      set d := pFst.app n z
      have hd1 : SSet.yonedaEquiv.symm d.1.1 = SSet.const (X := (Δ[n.unop.len] : SSet.{v})) v0 := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact hz0
      have hcomm : lmodForgetInfToX pk R m ≫ pullback.fst q (ekInfStruct (succWithTop k)) ≫ q =
          lmodForgetInfToX pk R m ≫ pk ≫ ekInfStruct (succWithTop k) := by
        rw [pullback.condition]
      have hstep := ConcreteCategory.congr_hom
        (congrArg (fun f : LModOperadInf pk R ⟶ FinitePointed.nerve.{v} ↦ f.app n) hcomm) d
      change q.app n ((pullback.fst q (ekInfStruct (succWithTop k))).app n
        ((lmodForgetInfToX pk R m).app n d)) =
        (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))).app n
          ((stdSimplex.isTerminalObj₀.from _).app n z)
      refine hstep.trans ?_
      change SSet.yonedaEquiv
        (lift (SSet.const (X := (Δ[n.unop.len] : SSet.{v})) m) (𝟙 (Δ[n.unop.len] : SSet.{v})) ≫
          d.1.2 ≫ pk ≫ ekInfStruct (succWithTop k)) = _
      rw [← Category.assoc d.1.2, d.2.1, hd1]
      let w : (ek.{v} 1 ⊗ ekInf.{v} k) _⦋0⦌ := (lmE1ToE1.app (op ⦋0⦌) m, v0)
      have hl : lift (SSet.const (X := (Δ[n.unop.len] : SSet.{v})) m) (𝟙 (Δ[n.unop.len] : SSet.{v})) ≫
          (lmE1ToE1 ⊗ₘ SSet.const (X := (Δ[n.unop.len] : SSet.{v})) v0) =
          SSet.const (X := (Δ[n.unop.len] : SSet.{v})) w := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
            CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp, SSet.const_comp]; rfl
        · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
            CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp, SSet.const_comp]; rfl
      rw [← Category.assoc, ← Category.assoc, hl, SSet.const_comp, SSet.const_comp, hvm]
      rfl)

def mapEdge {X Y : SSet.{v}} (F : X ⟶ Y) {x y : X _⦋0⦌} (e : Edge x y) :
    Edge (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) where
  edge := F.app (op ⦋1⦌) e.edge
  src_eq := by
    have h := ConcreteCategory.congr_hom (F.naturality (SimplexCategory.δ (1 : Fin 2)).op) e.edge
    exact h.symm.trans (congrArg (F.app (op ⦋0⦌)) e.src_eq)
  tgt_eq := by
    have h := ConcreteCategory.congr_hom (F.naturality (SimplexCategory.δ (0 : Fin 2)).op) e.edge
    exact h.symm.trans (congrArg (F.app (op ⦋0⦌)) e.tgt_eq)

def fpEdge {M N : FinitePointed.{v}} (f : M ⟶ N) :
    Edge (X := FinitePointed.nerve.{v}) (ComposableArrows.mk₀ M) (ComposableArrows.mk₀ N) where
  edge := ComposableArrows.mk₁ f
  src_eq := by
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y g ↦ ?_)
    · match x with | ⟨0, _⟩ => rfl
    · match x, y with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        have hg : g = 𝟙 _ := Subsingleton.elim _ _
        subst hg
        refine (CategoryTheory.Functor.map_id _ _).trans ?_
        change 𝟙 M = eqToHom rfl ≫ 𝟙 M ≫ eqToHom rfl
        simp
  tgt_eq := by
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y g ↦ ?_)
    · match x with | ⟨0, _⟩ => rfl
    · match x, y with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        have hg : g = 𝟙 _ := Subsingleton.elim _ _
        subst hg
        refine (CategoryTheory.Functor.map_id _ _).trans ?_
        change 𝟙 N = eqToHom rfl ≫ 𝟙 N ≫ eqToHom rfl
        simp

def pairToPi {C : SSet.{v}} : (∏ᶜ fun _ : ULift.{v} (Fin 2) ↦ C) ⟶ C ⊗ C :=
  lift (Pi.π _ ⟨0⟩) (Pi.π _ ⟨1⟩)

end

end AlgebraConnectiveCover

open AlgebraConnectiveCover

/-- Higher Algebra, Proposition 7.1.3.13 (p. 1217).

Let `0 ≤ k ≤ ∞` (represented by `k : WithTop ℕ`, with `E_∞⊗ = N(Fin∗)` as in Definition 7.1.0.1),
and let `R ∈ Alg^{(k+1)} = Alg_{/E_{k+1}}(Sp)` be a connective `E_{k+1}`-ring spectrum in the
smash-product symmetric monoidal ∞-category `Sp⊗ ⟶ N(Fin∗)` (Corollary 4.8.2.19). Let `(P, Q)`
denote the standard t-structure on `Sp` (Proposition 1.4.3.6(2), uniquely characterized by
`Q[-1] = {X ∈ Sp | Ω∞(X) ≃ *}`), so `P = Sp^{cn}` is the class of connective spectra, and let
`s : ℤ → Sp₀` be a suspension sequence with `s 0 = S` (the sphere spectrum), so that
`π_n(X) = Hom_{hSp}(s n, X)`.

An `E_k`-algebra `A ∈ Alg_R^{(k)} = Alg_{/E_k}(LMod_R)` is connective if its underlying spectrum
lies in `P`, and a morphism `φ : A₀ → A` in `Alg_R^{(k)}` is a connective cover (Definition
7.1.3.11) if `A₀` is connective and postcomposition with `φ` induces a homotopy equivalence
`Map(A'', A₀) → Map(A'', A)` for every connective `A'' ∈ Alg_R^{(k)}`.

Then:
1. Every `E_k`-algebra `A ∈ Alg_R^{(k)}` admits a connective cover `φ : A₀ → A`.
2. An arbitrary morphism `φ : A₀ → A` in `Alg_R^{(k)}` is a connective cover of `A` if and only if
   `A₀` is connective and the induced map `π_n A₀ → π_n A` is an isomorphism (bijective) for all
   `n ≥ 0`.
3. The full subcategory inclusion `Alg_R^{(k),cn} ⊆ Alg_R^{(k)}` admits a right adjoint `G`,
   equipped with a counit homotopy `H : G ∘ inc ⇒ id` whose component at every `A ∈ Alg_R^{(k)}`
   is a connective cover of `A`. -/
noncomputable def algebraConnectiveCover : Prop :=
  let inert {M N : FinitePointed.{u + 1}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u + 1} (Fin N.arity),
      ∃! x : Option (ULift.{u + 1} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u + 1}) (i : ULift.{u + 1} (Fin N.arity)) :
      N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u + 1}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let isInfinityOperad (X : SSet.{u + 1}) [X.Quasicategory]
      (p : X ⟶ FinitePointed.nerve.{u + 1}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u + 1}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u + 1}} (f : M ⟶ N) :
        Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u + 1}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v0 : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v0.op s)) f}
        map g s hs v0 := by simpa using hs (v0 ≫ g.unop) }
    let comparison {M N : FinitePointed.{u + 1}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u + 1} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u + 1}) ⟶
          ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u + 1}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u + 1}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u + 1}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N →
        ∀ (z : ULift.{u + 1} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
          (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u + 1}) (z : ULift.{u + 1} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let isOperadMap {X Y : SSet.{u + 1}} (p : X ⟶ FinitePointed.nerve.{u + 1})
      (q : Y ⟶ FinitePointed.nerve.{u + 1}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ X, isInertEdge p e → isInertEdge q (e ≫ F)
  let isOperadCocartesianFibration {X O : SSet.{u + 1}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u + 1}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let fiber {X S : SSet.{u + 1}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u + 1} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u + 1}) ⟶ S)
  let inc {X S : SSet.{u + 1}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let one : FinitePointed.nerve.{u + 1} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let induced {X O : SSet.{u + 1}} (p : X ⟶ O) {T T' : O _⦋0⦌} (g : Edge T T')
      (F : fiber p T ⟶ fiber p T') : Prop :=
    ∃ H : fiber p T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p T ∧ ι₁ ≫ H = F ≫ inc p T' ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
      ∀ c : (fiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isBinaryTensor {X : SSet.{u + 1}} (q : X ⟶ FinitePointed.nerve.{u + 1})
      (G : fiber q one ⊗ fiber q one ⟶ fiber q one) : Prop :=
    let two : FinitePointed.nerve.{u + 1} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 2)
    let g (i : ULift.{u + 1} (Fin 2)) : Edge two one := fpEdge (ρ (FinitePointed.obj 2) i)
    let f : Edge two one := fpEdge (β (FinitePointed.obj 2))
    ∃ (F : ∀ _ : ULift.{u + 1} (Fin 2), fiber q two ⟶ fiber q one) (L : fiber q two ⟶ fiber q one),
      (∀ i, induced q (g i) (F i)) ∧ induced q f L ∧ AreHomotopic (Pi.lift F ≫ pairToPi ≫ G) L
  let sqVertex {C : SSet.{u + 1}} (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) :
      C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {C : SSet.{u + 1}} (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (sqVertex σ 0 1) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{u + 1}} (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (sqVertex σ 0 1) ∧ IsPushoutSquare σ
  let Suspension {C : SSet.{u + 1}} (x y : C _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (sqVertex σ 1 0) ∧
      sqVertex σ 0 0 = x ∧ sqVertex σ 1 1 = y
  let shift {C : SSet.{u + 1}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
      ObjectProperty C.HomotopyCategory := fun X ↦
    ∃ s : ℤ → C _⦋0⦌, (∀ j, Suspension (s j) (s (j + 1))) ∧
      P (SSet.HomotopyCategory.mk (s 0)) ∧ SSet.HomotopyCategory.mk (s n) = X
  let IsTStructure {C : SSet.{u + 1}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧ sqVertex σ 1 0 = x ∧
      P (SSet.HomotopyCategory.mk (sqVertex σ 0 0)) ∧
      shift Q (-1) (SSet.HomotopyCategory.mk (sqVertex σ 1 1))
  let Sp : SSet.{u + 1} := (spectrumObjects spaces.{u} : SSet.{u + 1})
  let ptFin : (finiteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    (toColimitClosure (fun K ↦ K.Finite) onePointSpaceVertex).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
  let ptSpace : spaces.{u} _⦋0⦌ := onePointSpaceVertex.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  ∀ (fPt : (finiteSpaces.{u} : SSet.{u + 1}) ⟶ (pointedFiniteSpaces.{u} : SSet.{u + 1})),
    IsQuasicategoryLeftAdjoint fPt (pointedObjectsTarget (finiteSpaces.{u} : SSet.{u + 1})) →
    let S0 : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ := fPt.app (op ⦋0⦌) ptFin
    let OmegaInf : Sp ⟶ spaces.{u} := (spectrumObjects spaces.{u}).ι ≫ evalAtVertex S0 spaces.{u}
    ∀ (SigmaInfPlus : spaces.{u} ⟶ Sp), IsQuasicategoryLeftAdjoint SigmaInfPlus OmegaInf →
      let S : Sp _⦋0⦌ := SigmaInfPlus.app (op ⦋0⦌) ptSpace
      ∀ (P Q : ObjectProperty Sp.HomotopyCategory),
        IsTStructure P Q →
        (∀ x : Sp _⦋0⦌, shift Q (-1) (SSet.HomotopyCategory.mk x) ↔
          IsFinal spaces.{u} (OmegaInf.app (op ⦋0⦌) x)) →
        ∀ (s : ℤ → Sp _⦋0⦌), s 0 = S → (∀ j : ℤ, Suspension (s j) (s (j + 1))) →
        ∀ (SpMon : SSet.{u + 1}) [SpMon.Quasicategory]
          (q : SpMon ⟶ FinitePointed.nerve.{u + 1}) (e : fiber q one ⟶ Sp),
          isOperadCocartesianFibration (𝟙 FinitePointed.nerve.{u + 1}) q →
          HigherToposTheory.SimplicialMap.IsCategoricalEquivalence e →
          (∀ G : fiber q one ⊗ fiber q one ⟶ fiber q one,
            isBinaryTensor q G → PreservesSmallColimitsSeparately.{u, u + 1} G) →
          (∀ (x₀ : SpMon _⦋0⦌) (u0 : (fiber q one) _⦋0⦌)
            (e₀ : Edge x₀ ((inc q one).app (op ⦋0⦌) u0)),
            q.app (op ⦋1⦌) e₀.edge = ComposableArrows.mk₁ (β (FinitePointed.obj 0)) →
            IsCocartesianEdge q (SSet.yonedaEquiv.symm e₀.edge) →
            Nonempty (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) u0) ≅ SSet.HomotopyCategory.mk S)) →
          ∀ (k : WithTop ℕ) (R : ekInf.{u + 1} (succWithTop k) ⟶ SpMon)
            (hR : isOperadMap (ekInfStruct (succWithTop k)) q R),
            (∀ (w : (ekInf.{u + 1} (succWithTop k)) _⦋0⦌) (r0 : (fiber q one) _⦋0⦌),
              (ekInfStruct (succWithTop k)).app (op ⦋0⦌) w = one →
              (inc q one).app (op ⦋0⦌) r0 = R.app (op ⦋0⦌) w →
              P (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) r0))) →
            let Xk : SSet.{u + 1} := pullback q (ekInfStruct (succWithTop k))
            let pk : Xk ⟶ ekInf.{u + 1} (succWithTop k) := pullback.snd _ _
            let Rk : ekInf.{u + 1} (succWithTop k) ⟶ Xk :=
              pullback.lift R (𝟙 _) (by simpa using hR.1)
            let LModR : SSet.{u + 1} := LModOperadInf pk Rk
            let qR : LModR ⟶ ekInf.{u + 1} k := lmodProjInf pk Rk
            let AlgR : SSet.{u + 1} := AlgOver (ekInfStruct k) qR
            (∃ (m : LME1.{u + 1} _⦋0⦌) (v0 : (ekInf.{u + 1} k) _⦋0⦌),
              lmE1ToLM.app (op ⦋0⦌) m = mLMVertex ∧
              (ekInfStruct k).app (op ⦋0⦌) v0 = one ∧
              (ekInfStruct (succWithTop k)).app (op ⦋0⦌)
                ((ekInfMul1 k).app (op ⦋0⦌) (lmE1ToE1.app (op ⦋0⦌) m, v0)) = one) ∧
            ∀ (m : LME1.{u + 1} _⦋0⦌) (v0 : (ekInf.{u + 1} k) _⦋0⦌)
              (_hm : lmE1ToLM.app (op ⦋0⦌) m = mLMVertex)
              (_hv : (ekInfStruct k).app (op ⦋0⦌) v0 = one)
              (hvm : (ekInfStruct (succWithTop k)).app (op ⦋0⦌)
                ((ekInfMul1 k).app (op ⦋0⦌) (lmE1ToE1.app (op ⦋0⦌) m, v0)) = one),
              let forgetAlgToSp : AlgR ⟶ Sp :=
                algToFiber (ekInfStruct k) qR v0 ≫ lmodFiberToSpFiber q Rk m v0 hvm ≫ e
              let isConnectiveAlg (A : AlgR _⦋0⦌) : Prop :=
                P (SSet.HomotopyCategory.mk (forgetAlgToSp.app (op ⦋0⦌) A))
              let AlgRCn := HigherToposTheory.fullSubcategory AlgR fun X ↦
                isConnectiveAlg (SSet.HomotopyCategory.objEquiv X)
              ∃ _ : AlgR.Quasicategory,
                let isConnectiveCover {A₀ A : AlgR _⦋0⦌} (φ : Edge A₀ A) : Prop :=
                  isConnectiveAlg A₀ ∧
                  ∀ A'' : AlgR _⦋0⦌, isConnectiveAlg A'' →
                    HasSimplicialHomotopyInverse (rightMappingSpacePostcompose A'' φ)
                (∀ A : AlgR _⦋0⦌, ∃ (A₀ : AlgR _⦋0⦌) (φ : Edge A₀ A), isConnectiveCover φ) ∧
                (∀ (A₀ A : AlgR _⦋0⦌) (φ : Edge A₀ A),
                  isConnectiveCover φ ↔
                    isConnectiveAlg A₀ ∧
                    ∀ n : ℕ, Function.Bijective (fun α :
                      SSet.HomotopyCategory.mk (s (n : ℤ)) ⟶
                        SSet.HomotopyCategory.mk (forgetAlgToSp.app (op ⦋0⦌) A₀) ↦
                      α ≫ SSet.HomotopyCategory.homMk (mapEdge forgetAlgToSp φ))) ∧
                (∃ (G : AlgR ⟶ (AlgRCn : SSet.{u + 1}))
                  (H : AlgR ⊗ (Δ[1] : SSet.{u + 1}) ⟶ AlgR),
                  IsQuasicategoryLeftAdjoint AlgRCn.ι G ∧
                  ι₀ ≫ H = G ≫ AlgRCn.ι ∧
                  ι₁ ≫ H = 𝟙 AlgR ∧
                  ∀ A : AlgR _⦋0⦌,
                    ∃ φ : Edge ((G ≫ AlgRCn.ι).app (op ⦋0⦌) A) A,
                      SSet.yonedaEquiv.symm φ.edge = lift (SSet.const A) (𝟙 _) ≫ H ∧
                      isConnectiveCover φ)

end HASpec
