module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.DiscreteSimplicialCategory
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter1.SimplicialCategoryProducts
public import HigherToposTheory.Chapter1.SimplicialNerve
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter4.CoherentRealizationProducts
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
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
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsColimitDiagram
  IsEquivalenceEdge SmallSimplicialCategory coherentNerveProductIso discreteSimplicialCategory
  discreteSimplicialHom_restrict discreteSimplicialNerveIso nerveEdge simplicialNerveFunctor
  simplicialNerveFunctorIso simplicialNerveVertexEquiv)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoin
  simplicialJoinInl simplicialJoinInr)
open scoped Simplicial

universe u

namespace HASpec

namespace RelativeTensorChangeOfRing

noncomputable section

theorem fp_id_toFun (M : FinitePointed.{u}) (x) :
    Pointed.Hom.toFun (𝟙 M) x = x := rfl

/-- Rectilinear embeddings of little `k`-cubes over a morphism in `Fin∗`
(HA Definitions 5.1.0.1–5.1.0.2). -/
abbrev RectHom (k : ℕ) (M N : FinitePointed.{u}) : Type u :=
  { p : TopCat.discrete.obj (M ⟶ N) × ULift.{u} (Fin M.arity → Fin k → ℝ × ℝ) //
    (∀ i, p.1.toFun (some ⟨i⟩) = none → ∀ r, p.2.down i r = (1, 0)) ∧
    (∀ i j, p.1.toFun (some ⟨i⟩) = some j → ∀ r,
      0 < (p.2.down i r).1 ∧ -1 ≤ (p.2.down i r).2 - (p.2.down i r).1 ∧
      (p.2.down i r).2 + (p.2.down i r).1 ≤ 1) ∧
    (∀ i₁ i₂ j, i₁ ≠ i₂ → p.1.toFun (some ⟨i₁⟩) = some j → p.1.toFun (some ⟨i₂⟩) = some j →
      ∃ r : Fin k,
        (p.2.down i₁ r).2 + (p.2.down i₁ r).1 ≤ (p.2.down i₂ r).2 - (p.2.down i₂ r).1 ∨
        (p.2.down i₂ r).2 + (p.2.down i₂ r).1 ≤ (p.2.down i₁ r).2 - (p.2.down i₁ r).1) }

def rectId (k : ℕ) (M : FinitePointed.{u}) : RectHom k M M :=
  ⟨(𝟙 M, ⟨fun _ _ ↦ (1, 0)⟩), by
    refine ⟨?_, ?_, ?_⟩
    · intro i h; cases h
    · intro _ _ _ _; exact ⟨by norm_num, by norm_num, by norm_num⟩
    · intro i₁ i₂ _ hne h₁ h₂
      have : some (ULift.up i₁) = some (ULift.up i₂) := h₁.trans h₂.symm
      exact absurd (congrArg ULift.down (Option.some.inj this)) hne⟩

def rectComp {k : ℕ} {L M N : FinitePointed.{u}}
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

theorem rectComp_continuous (k : ℕ) (L M N : FinitePointed.{u}) :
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

def toRectMap {k : ℕ} {M N : FinitePointed.{u}} {n : SimplexCategoryᵒᵖ}
    (f : (TopCat.toSSet.obj (TopCat.of (RectHom k M N))).obj n) :
    C(SimplexCategory.toTop.{u}.obj n.unop, RectHom k M N) :=
  (show SimplexCategory.toTop.{u}.obj n.unop ⟶ TopCat.of (RectHom k M N) from f.down).hom

def ofRectMap {k : ℕ} {M N : FinitePointed.{u}} {n : SimplexCategoryᵒᵖ}
    (f : C(SimplexCategory.toTop.{u}.obj n.unop, RectHom k M N)) :
    (TopCat.toSSet.obj (TopCat.of (RectHom k M N))).obj n :=
  ULift.up (TopCat.ofHom f)

theorem rectId_comp {k : ℕ} {M N : FinitePointed.{u}} (f : RectHom k M N) :
    rectComp (rectId k M) f = f := by
  refine Subtype.ext (Prod.ext (Category.id_comp (f := f.1.1)) (ULift.ext ?_))
  funext i r
  cases h : f.1.1.toFun (some ⟨i⟩) with
  | none => simpa [rectComp, rectId, fp_id_toFun, h] using (f.2.1 i h r).symm
  | some c =>
    simp only [rectComp, rectId, fp_id_toFun, h]
    ext <;> simp

theorem rectComp_id {k : ℕ} {M N : FinitePointed.{u}} (f : RectHom k M N) :
    rectComp f (rectId k N) = f := by
  refine Subtype.ext (Prod.ext (Category.comp_id (f := f.1.1)) (ULift.ext ?_))
  funext i r
  cases h : f.1.1.toFun (some ⟨i⟩) with
  | none => simpa [rectComp, rectId, fp_id_toFun, h] using (f.2.1 i h r).symm
  | some j =>
    simp only [rectComp, rectId, fp_id_toFun, h]
    ext <;> simp

theorem rectComp_assoc {k : ℕ} {K L M N : FinitePointed.{u}}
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

structure LittleCubesObj (k : ℕ) : Type u where
  pt : FinitePointed.{u}

instance littleCubesEnriched (k : ℕ) : EnrichedCategory SSet.{u} (LittleCubesObj.{u} k) where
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

abbrev littleCubesCat (k : ℕ) : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (LittleCubesObj.{u} k)

abbrev ek (k : ℕ) : SSet.{u} :=
  simplicialNerveFunctor.obj (littleCubesCat.{u} k)

def toTopPoint (n : SimplexCategory) : SimplexCategory.toTop.{u}.obj n :=
  haveI : Nonempty (Convexity.StdSimplex ℝ (Fin (n.len + 1))) := PathConnectedSpace.nonempty
  ⟨Classical.arbitrary _⟩

theorem toTop_isPreconnected (n : SimplexCategory) :
    IsPreconnected (Set.univ : Set (SimplexCategory.toTop.{u}.obj n)) := by
  have hpc : IsPreconnected (Set.univ : Set (Convexity.StdSimplex ℝ (Fin (n.len + 1)))) :=
    PreconnectedSpace.isPreconnected_univ
  have hup : Continuous (ULift.up :
      Convexity.StdSimplex ℝ (Fin (n.len + 1)) → SimplexCategory.toTop.{u}.obj n) :=
    continuous_induced_rng.2 continuous_id
  have himg := hpc.image _ hup.continuousOn
  rwa [Set.image_univ, ULift.up_surjective.range_eq] at himg

def ekStructCat (k : ℕ) :
    littleCubesCat.{u} k ⟶ discreteSimplicialCategory (Cat.of FinitePointed.{u}) where
  obj M := M.pt
  map M N :=
    { app := fun n ↦ ↾fun f ↦
        (toRectMap (k := k) (M := M.pt) (N := N.pt) f (toTopPoint n.unop)).1.1
      naturality := fun m n φ ↦ by
        apply ConcreteCategory.hom_ext
        intro f
        set fm := toRectMap (k := k) (M := M.pt) (N := N.pt) f
        refine (?_ : (fm ((SimplexCategory.toTop.{u}.map φ.unop) (toTopPoint n.unop))).1.1 =
            (fm (toTopPoint m.unop)).1.1).trans
          (discreteSimplicialHom_restrict (C := Cat.of FinitePointed.{u}) (x := M.pt) (y := N.pt) φ
            (fm (toTopPoint m.unop)).1.1).symm
        have hcont : Continuous (fun t : SimplexCategory.toTop.{u}.obj m.unop ↦ (fm t).1.1) :=
          continuous_fst.comp (continuous_subtype_val.comp fm.continuous)
        have hsub : Set.univ ⊆ (Set.ofPred fun t : SimplexCategory.toTop.{u}.obj m.unop ↦
            (fm t).1.1 = (fm (toTopPoint m.unop)).1.1) :=
          (toTop_isPreconnected m.unop).subset_isClopen
            ((isClopen_discrete {(fm (toTopPoint m.unop)).1.1}).preimage hcont)
            ⟨toTopPoint m.unop, Set.mem_univ _, rfl⟩
        exact hsub (Set.mem_univ _) }
  map_id M := by ext d : 2; ext s; rfl
  map_comp L M N := by ext d : 2; ext p; rfl

def ekStruct (k : ℕ) : ek.{u} k ⟶ FinitePointed.nerve.{u} :=
  simplicialNerveFunctor.map (ekStructCat k) ≫ (discreteSimplicialNerveIso FinitePointed.{u}).inv

def pairIdx {m n : ℕ} (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin n)) :
    ULift.{u} (Fin (m * n)) := ⟨finProdFinEquiv (i.down, j.down)⟩

def smashObj (M N : FinitePointed.{u}) : FinitePointed.{u} :=
  FinitePointed.obj (M.arity * N.arity)

def smashHom {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N') :
    smashObj M N ⟶ smashObj M' N' :=
  ⟨fun x ↦ match x with
    | none => none
    | some ij =>
      let p := finProdFinEquiv.symm ij.down
      (f.toFun (some ⟨p.1⟩)).bind fun a ↦ (g.toFun (some ⟨p.2⟩)).map fun b ↦ pairIdx a b,
    rfl⟩

theorem smashHom_id (M N : FinitePointed.{u}) :
    smashHom (𝟙 M) (𝟙 N) = 𝟙 (smashObj M N) := by
  apply Pointed.Hom.ext
  funext ij
  cases ij with
  | none => rfl
  | some ij =>
    cases ij with
    | up ij =>
      exact congrArg (fun x ↦ some (ULift.up x)) (finProdFinEquiv.apply_symm_apply ij)

theorem smashHom_comp {M₁ M₂ M₃ N₁ N₂ N₃ : FinitePointed.{u}}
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

def rectProd {k k' : ℕ} {M M' N N' : FinitePointed.{u}}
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

theorem rectProd_continuous (k k' : ℕ) (M M' N N' : FinitePointed.{u}) :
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

theorem rectProd_id (k k' : ℕ) (M N : FinitePointed.{u}) :
    rectProd (rectId k M) (rectId k' N) = rectId (k + k') (smashObj M N) := by
  refine Subtype.ext (Prod.ext (smashHom_id M N) (ULift.ext ?_))
  funext ij r
  refine Fin.addCases (fun r₁ ↦ by simp [rectProd, rectId, fp_id_toFun])
    (fun r₂ ↦ by simp [rectProd, rectId, fp_id_toFun]) r

theorem rectProd_comp {k k' : ℕ} {M₁ M₂ M₃ N₁ N₂ N₃ : FinitePointed.{u}}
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
    HigherToposTheory.SimplicialCategoryProduct.obj (littleCubesCat.{u} k) (littleCubesCat.{u} k') ⟶
      littleCubesCat.{u} (k + k') where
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

def ekMul (k k' : ℕ) : ek.{u} k ⊗ ek.{u} k' ⟶ ek.{u} (k + k') :=
  (coherentNerveProductIso (littleCubesCat.{u} k) (littleCubesCat.{u} k')).hom ≫
    simplicialNerveFunctor.map (ekBifunctorCat k k')

structure AssocObj : Type u where
  pt : FinitePointed.{u}

abbrev AssocHom (M N : AssocObj.{u}) : Type u :=
  { p : (M.pt ⟶ N.pt) × (ULift.{u} (Fin M.pt.arity) → ULift.{u} (Fin M.pt.arity) → Prop) //
    (∀ i₁ i₂, p.2 i₁ i₂ → ∃ j, p.1.toFun (some i₁) = some j ∧ p.1.toFun (some i₂) = some j) ∧
    (∀ i j, p.1.toFun (some i) = some j → p.2 i i) ∧
    (∀ i₁ i₂ i₃, p.2 i₁ i₂ → p.2 i₂ i₃ → p.2 i₁ i₃) ∧
    (∀ i₁ i₂, p.2 i₁ i₂ → p.2 i₂ i₁ → i₁ = i₂) ∧
    (∀ i₁ i₂ j, p.1.toFun (some i₁) = some j → p.1.toFun (some i₂) = some j →
      p.2 i₁ i₂ ∨ p.2 i₂ i₁) }

instance instAssocCat : SmallCategory AssocObj.{u} where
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

def rectToAssoc {M N : FinitePointed.{u}} (f : RectHom 1 M N) :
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

theorem rectToAssoc_comp {L M N : FinitePointed.{u}} (f : RectHom 1 L M) (g : RectHom 1 M N) :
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

def e1ToAssocCat : littleCubesCat.{u} 1 ⟶ discreteSimplicialCategory (Cat.of AssocObj.{u}) where
  obj M := ⟨M.pt⟩
  map M N :=
    { app := fun n ↦ ↾fun f ↦
        rectToAssoc (toRectMap (k := 1) (M := M.pt) (N := N.pt) f (toTopPoint n.unop))
      naturality := fun m n φ ↦ by
        apply ConcreteCategory.hom_ext
        intro f
        set fm := toRectMap (k := 1) (M := M.pt) (N := N.pt) f
        refine (?_ : rectToAssoc (fm ((SimplexCategory.toTop.{u}.map φ.unop) (toTopPoint n.unop))) =
            rectToAssoc (fm (toTopPoint m.unop))).trans
          (discreteSimplicialHom_restrict (C := Cat.of AssocObj.{u}) (x := ⟨M.pt⟩) (y := ⟨N.pt⟩) φ
            (rectToAssoc (fm (toTopPoint m.unop)))).symm
        have hconn := toTop_isPreconnected m.unop
        have hfun : ∀ t : SimplexCategory.toTop.{u}.obj m.unop,
            (fm t).1.1 = (fm (toTopPoint m.unop)).1.1 := by
          intro t
          have hcont : Continuous (fun s : SimplexCategory.toTop.{u}.obj m.unop ↦ (fm s).1.1) :=
            continuous_fst.comp (continuous_subtype_val.comp fm.continuous)
          have hsub : Set.univ ⊆ (Set.ofPred fun s : SimplexCategory.toTop.{u}.obj m.unop ↦
              (fm s).1.1 = (fm (toTopPoint m.unop)).1.1) :=
            hconn.subset_isClopen
              ((isClopen_discrete {(fm (toTopPoint m.unop)).1.1}).preimage hcont)
              ⟨toTopPoint m.unop, Set.mem_univ _, rfl⟩
          exact hsub (Set.mem_univ t)
        have h1 : (fm ((SimplexCategory.toTop.{u}.map φ.unop) (toTopPoint n.unop))).1.1 =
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
            set S := Set.ofPred fun t : SimplexCategory.toTop.{u}.obj m.unop ↦
              ((fm t).1.2.down i₁.down 0).2 + ((fm t).1.2.down i₁.down 0).1 ≤
              ((fm t).1.2.down i₂.down 0).2 - ((fm t).1.2.down i₂.down 0).1
            set T := Set.ofPred fun t : SimplexCategory.toTop.{u}.obj m.unop ↦
              ((fm t).1.2.down i₂.down 0).2 + ((fm t).1.2.down i₂.down 0).1 ≤
              ((fm t).1.2.down i₁.down 0).2 - ((fm t).1.2.down i₁.down 0).1
            have hc1 : Continuous (fun t : SimplexCategory.toTop.{u}.obj m.unop ↦
                (fm t).1.2.down i₁.down 0) :=
              (continuous_apply 0).comp ((continuous_apply i₁.down).comp
                (continuous_uliftDown.comp (continuous_snd.comp
                  (continuous_subtype_val.comp fm.continuous))))
            have hc2 : Continuous (fun t : SimplexCategory.toTop.{u}.obj m.unop ↦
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

def e1ToAssoc : ek.{u} 1 ⟶ nerve AssocObj.{u} :=
  simplicialNerveFunctor.map e1ToAssocCat ≫ (discreteSimplicialNerveIso AssocObj.{u}).inv

/-- The left-module operad `LM⊗` (HA Definition 4.2.1.7). -/
structure LMObj : Type u where
  base : AssocObj.{u}
  marked : Set (ULift.{u} (Fin base.pt.arity))

instance instLMCat : SmallCategory LMObj.{u} where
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

/-- The right-module operad `RM⊗` (HA Variant 4.2.1.36). -/
structure RMObj : Type u where
  base : AssocObj.{u}
  marked : Set (ULift.{u} (Fin base.pt.arity))

instance instRMCat : SmallCategory RMObj.{u} where
  Hom A B := { f : A.base ⟶ B.base //
    (∀ i ∈ A.marked, ∀ j, f.1.1.toFun (some i) = some j → j ∈ B.marked) ∧
    (∀ j ∈ B.marked, ∃ i ∈ A.marked, f.1.1.toFun (some i) = some j ∧
      (∀ i' ∈ A.marked, f.1.1.toFun (some i') = some j → i' = i) ∧
      (∀ i', f.1.1.toFun (some i') = some j → f.1.2 i i')) }
  id A := ⟨𝟙 A.base,
    ⟨fun i hi j hj ↦ (Option.some.inj hj).symm ▸ hi,
    fun j hj ↦ ⟨j, hj, rfl, fun _ _ h ↦ Option.some.inj h, fun _ h ↦ (Option.some.inj h).symm⟩⟩⟩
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
      obtain ⟨j, hjB, hgj, hjuniq, hjmin⟩ := g.2.2 c hc
      obtain ⟨i, hiA, hfi, hiuniq, himin⟩ := f.2.2 j hjB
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
          refine ⟨j, j', c, hfi, hfi', hgj, hcomp, ?_⟩
          by_cases hjj : j = j'
          · subst hjj; exact Or.inl ⟨rfl, himin i' hfi'⟩
          · exact Or.inr ⟨hjj, hjmin j' hcomp⟩⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The relative tensor operad `Bim⊗ ⊆ Tens⊗_{[2]}` on colors `0 = m_R = (0,1)`, `1 = a = (1,1)`,
`2 = m_L = (1,2)` (HA Definition 4.4.1.1). -/
structure BimObj : Type u where
  base : AssocObj.{u}
  color : ULift.{u} (Fin base.pt.arity) → Fin 3

instance instBimCat : SmallCategory BimObj.{u} where
  Hom A B := { f : A.base ⟶ B.base //
    (∀ i, A.color i = 0 → ∀ j, f.1.1.toFun (some i) = some j → B.color j = 0) ∧
    (∀ i, A.color i = 2 → ∀ j, f.1.1.toFun (some i) = some j → B.color j = 2) ∧
    (∀ j, B.color j = 0 → ∃ i, A.color i = 0 ∧ f.1.1.toFun (some i) = some j ∧
      (∀ i', A.color i' = 0 → f.1.1.toFun (some i') = some j → i' = i) ∧
      (∀ i', f.1.1.toFun (some i') = some j → f.1.2 i i' ∧ A.color i' ≠ 2)) ∧
    (∀ j, B.color j = 2 → ∃ i, A.color i = 2 ∧ f.1.1.toFun (some i) = some j ∧
      (∀ i', A.color i' = 2 → f.1.1.toFun (some i') = some j → i' = i) ∧
      (∀ i', f.1.1.toFun (some i') = some j → f.1.2 i' i ∧ A.color i' ≠ 0)) }
  id A := ⟨𝟙 A.base,
    ⟨fun i hi j hj ↦ (Option.some.inj hj).symm ▸ hi,
    fun i hi j hj ↦ (Option.some.inj hj).symm ▸ hi,
    fun j hj ↦ ⟨j, hj, rfl, fun _ _ h ↦ Option.some.inj h, fun i' h ↦
      ⟨(Option.some.inj h).symm, by rw [Option.some.inj h, hj]; decide⟩⟩,
    fun j hj ↦ ⟨j, hj, rfl, fun _ _ h ↦ Option.some.inj h, fun i' h ↦
      ⟨Option.some.inj h, by rw [Option.some.inj h, hj]; decide⟩⟩⟩⟩
  comp {A B C} f g := ⟨f.1 ≫ g.1, by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi c hic
      change g.1.1.1.toFun (f.1.1.1.toFun (some i)) = some c at hic
      cases hfi : f.1.1.1.toFun (some i) with
      | none => rw [hfi, g.1.1.1.map_point] at hic; cases hic
      | some j => rw [hfi] at hic; exact g.2.1 j (f.2.1 i hi j hfi) c hic
    · intro i hi c hic
      change g.1.1.1.toFun (f.1.1.1.toFun (some i)) = some c at hic
      cases hfi : f.1.1.1.toFun (some i) with
      | none => rw [hfi, g.1.1.1.map_point] at hic; cases hic
      | some j => rw [hfi] at hic; exact g.2.2.1 j (f.2.2.1 i hi j hfi) c hic
    · intro c hc
      obtain ⟨j, hjB, hgj, hjuniq, hjmin⟩ := g.2.2.2.1 c hc
      obtain ⟨i, hiA, hfi, hiuniq, himin⟩ := f.2.2.2.1 j hjB
      refine ⟨i, hiA, by change g.1.1.1.toFun (f.1.1.1.toFun (some i)) = some c; rw [hfi, hgj],
        ?_, ?_⟩
      · intro i' hi' hcomp
        change g.1.1.1.toFun (f.1.1.1.toFun (some i')) = some c at hcomp
        cases hfi' : f.1.1.1.toFun (some i') with
        | none => rw [hfi', g.1.1.1.map_point] at hcomp; cases hcomp
        | some j' =>
          rw [hfi'] at hcomp
          have hjj : j' = j := hjuniq j' (f.2.1 i' hi' j' hfi') hcomp
          subst hjj; exact hiuniq i' hi' hfi'
      · intro i' hcomp
        change g.1.1.1.toFun (f.1.1.1.toFun (some i')) = some c at hcomp
        cases hfi' : f.1.1.1.toFun (some i') with
        | none => rw [hfi', g.1.1.1.map_point] at hcomp; cases hcomp
        | some j' =>
          rw [hfi'] at hcomp
          refine ⟨⟨j, j', c, hfi, hfi', hgj, hcomp, ?_⟩, fun hcol2 ↦
            (hjmin j' hcomp).2 (f.2.2.1 i' hcol2 j' hfi')⟩
          by_cases hjj : j = j'
          · subst hjj; exact Or.inl ⟨rfl, (himin i' hfi').1⟩
          · exact Or.inr ⟨hjj, (hjmin j' hcomp).1⟩
    · intro c hc
      obtain ⟨j, hjB, hgj, hjuniq, hjmax⟩ := g.2.2.2.2 c hc
      obtain ⟨i, hiA, hfi, hiuniq, himax⟩ := f.2.2.2.2 j hjB
      refine ⟨i, hiA, by change g.1.1.1.toFun (f.1.1.1.toFun (some i)) = some c; rw [hfi, hgj],
        ?_, ?_⟩
      · intro i' hi' hcomp
        change g.1.1.1.toFun (f.1.1.1.toFun (some i')) = some c at hcomp
        cases hfi' : f.1.1.1.toFun (some i') with
        | none => rw [hfi', g.1.1.1.map_point] at hcomp; cases hcomp
        | some j' =>
          rw [hfi'] at hcomp
          have hjj : j' = j := hjuniq j' (f.2.2.1 i' hi' j' hfi') hcomp
          subst hjj; exact hiuniq i' hi' hfi'
      · intro i' hcomp
        change g.1.1.1.toFun (f.1.1.1.toFun (some i')) = some c at hcomp
        cases hfi' : f.1.1.1.toFun (some i') with
        | none => rw [hfi', g.1.1.1.map_point] at hcomp; cases hcomp
        | some j' =>
          rw [hfi'] at hcomp
          refine ⟨⟨j', j, c, hfi', hfi, hcomp, hgj, ?_⟩, fun hcol0 ↦
            (hjmax j' hcomp).2 (f.2.1 i' hcol0 j' hfi')⟩
          by_cases hjj : j' = j
          · subst hjj; exact Or.inl ⟨rfl, (himax i' hfi').1⟩
          · exact Or.inr ⟨hjj, (hjmax j' hcomp).1⟩⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

def lmToAssoc : LMObj.{u} ⥤ AssocObj.{u} where
  obj A := A.base
  map f := f.1

def assocToLM : AssocObj.{u} ⥤ LMObj.{u} where
  obj M := ⟨M, ∅⟩
  map f := ⟨f, ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩⟩

def rmToAssoc : RMObj.{u} ⥤ AssocObj.{u} where
  obj A := A.base
  map f := f.1

def assocToRM : AssocObj.{u} ⥤ RMObj.{u} where
  obj M := ⟨M, ∅⟩
  map f := ⟨f, ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩⟩

def bimToAssoc : BimObj.{u} ⥤ AssocObj.{u} where
  obj A := A.base
  map f := f.1

def rmToBim : RMObj.{u} ⥤ BimObj.{u} where
  obj A := ⟨A.base, fun i ↦ open Classical in if i ∈ A.marked then 0 else 1⟩
  map {A B} f := ⟨f.1, by
    open Classical in
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi j hj
      have hi' : i ∈ A.marked := by by_contra h; simp [h] at hi
      simp [f.2.1 i hi' j hj]
    · intro i hi
      by_cases h : i ∈ A.marked <;> simp [h] at hi
    · intro j hj
      have hj' : j ∈ B.marked := by by_contra h; simp [h] at hj
      obtain ⟨i, hi, hfi, huniq, hmin⟩ := f.2.2 j hj'
      refine ⟨i, by simp [hi], hfi, fun i' hi' hfi' ↦ ?_, fun i' hfi' ↦ ⟨hmin i' hfi', ?_⟩⟩
      · have hi'' : i' ∈ A.marked := by by_contra h; simp [h] at hi'
        exact huniq i' hi'' hfi'
      · by_cases h : i' ∈ A.marked <;> simp [h]
    · intro j hj
      by_cases h : j ∈ B.marked <;> simp [h] at hj⟩

def lmToBim : LMObj.{u} ⥤ BimObj.{u} where
  obj A := ⟨A.base, fun i ↦ open Classical in if i ∈ A.marked then 2 else 1⟩
  map {A B} f := ⟨f.1, by
    open Classical in
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h : i ∈ A.marked <;> simp [h] at hi
    · intro i hi j hj
      have hi' : i ∈ A.marked := by by_contra h; simp [h] at hi
      simp [f.2.1 i hi' j hj]
    · intro j hj
      by_cases h : j ∈ B.marked <;> simp [h] at hj
    · intro j hj
      have hj' : j ∈ B.marked := by by_contra h; simp [h] at hj
      obtain ⟨i, hi, hfi, huniq, hmax⟩ := f.2.2 j hj'
      refine ⟨i, by simp [hi], hfi, fun i' hi' hfi' ↦ ?_, fun i' hfi' ↦ ⟨hmax i' hfi', ?_⟩⟩
      · have hi'' : i' ∈ A.marked := by by_contra h; simp [h] at hi'
        exact huniq i' hi'' hfi'
      · by_cases h : i' ∈ A.marked <;> simp [h]⟩

abbrev LME1 : SSet.{u} := pullback (nerveMap lmToAssoc.{u}) e1ToAssoc.{u}
def lmE1ToLM : LME1.{u} ⟶ nerve LMObj.{u} := pullback.fst _ _
def lmE1ToE1 : LME1.{u} ⟶ ek.{u} 1 := pullback.snd _ _

def e1ToLME1 : ek.{u} 1 ⟶ LME1.{u} :=
  pullback.lift (e1ToAssoc ≫ nerveMap assocToLM) (𝟙 (ek 1)) (by
    rw [Category.assoc, Category.id_comp]
    have hcomp : nerveMap assocToLM.{u} ≫ nerveMap lmToAssoc.{u} = 𝟙 (nerve AssocObj.{u}) := by
      ext n : 2; rfl
    rw [hcomp, Category.comp_id])

abbrev RME1 : SSet.{u} := pullback (nerveMap rmToAssoc.{u}) e1ToAssoc.{u}
def rmE1ToE1 : RME1.{u} ⟶ ek.{u} 1 := pullback.snd _ _

def e1ToRME1 : ek.{u} 1 ⟶ RME1.{u} :=
  pullback.lift (e1ToAssoc ≫ nerveMap assocToRM) (𝟙 (ek 1)) (by
    rw [Category.assoc, Category.id_comp]
    have hcomp : nerveMap assocToRM.{u} ≫ nerveMap rmToAssoc.{u} = 𝟙 (nerve AssocObj.{u}) := by
      ext n : 2; rfl
    rw [hcomp, Category.comp_id])

abbrev BimE1 : SSet.{u} := pullback (nerveMap bimToAssoc.{u}) e1ToAssoc.{u}
def bimE1ToE1 : BimE1.{u} ⟶ ek.{u} 1 := pullback.snd _ _

def rmE1ToBimE1 : RME1.{u} ⟶ BimE1.{u} :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap rmToBim) (pullback.snd _ _) (by
    rw [Category.assoc]
    have h : nerveMap rmToBim.{u} ≫ nerveMap bimToAssoc.{u} = nerveMap rmToAssoc.{u} := by
      ext n : 2; rfl
    rw [h, pullback.condition])

def lmE1ToBimE1 : LME1.{u} ⟶ BimE1.{u} :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap lmToBim) (pullback.snd _ _) (by
    rw [Category.assoc]
    have h : nerveMap lmToBim.{u} ≫ nerveMap bimToAssoc.{u} = nerveMap lmToAssoc.{u} := by
      ext n : 2; rfl
    rw [h, pullback.condition])

def mLMVertex : (nerve LMObj.{u}) _⦋0⦌ :=
  ComposableArrows.mk₀ ⟨⟨FinitePointed.obj 1⟩, {⟨0⟩}⟩

def oneE1Vertex : (ek.{u} 1) _⦋0⦌ :=
  (simplicialNerveFunctorIso (ForgetEnrichment SSet.{u} (LittleCubesObj.{u} 1))).inv.app (op ⦋0⦌)
    ((simplicialNerveVertexEquiv (C := ForgetEnrichment SSet.{u} (LittleCubesObj.{u} 1))).symm
      (ForgetEnrichment.of SSet.{u} ⟨FinitePointed.obj 1⟩))

def ekInclRight (k : ℕ) : ek.{u} k ⟶ ek.{u} (1 + k) :=
  lift (SSet.const oneE1Vertex) (𝟙 (ek k)) ≫ ekMul 1 k

def isInertEdge {Y : SSet.{u}} (q : Y ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ Y) : Prop :=
  (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ q = nerveEdge f ∧
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i) ∧
    IsCocartesianEdge q e

theorem yonedaEquiv_symm_map_eq {X : SSet.{u}} {m n : SimplexCategoryᵒᵖ}
    (φ : m ⟶ n) (x : X.obj m) :
    SSet.stdSimplex.map φ.unop ≫ SSet.yonedaEquiv.symm x =
      SSet.yonedaEquiv.symm (X.map φ x) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  rfl

/-- Bar construction index functor `Δᵒᵖ ⥤ Bim⊗` (HA Notation 4.4.2.4). -/
def joinStep {a b : SimplexCategory} (ψ : a ⟶ b) (i : Fin (a.len + 3)) : Fin (b.len + 3) :=
  if h0 : i.val = 0 then ⟨0, by omega⟩
  else if h1 : i.val ≤ a.len + 1 then
    ⟨(ψ.toOrderHom ⟨i.val - 1, by omega⟩).val + 1, by
      have := (ψ.toOrderHom ⟨i.val - 1, by omega⟩).isLt; omega⟩
  else ⟨b.len + 2, by omega⟩

theorem joinStep_mono {a b : SimplexCategory} (ψ : a ⟶ b) : Monotone (joinStep ψ) := by
  intro i j hij
  have hijv : i.val ≤ j.val := hij
  dsimp only [joinStep]
  split_ifs with h0 h1 h2 h3 h4 h5
  · exact le_rfl
  · exact Fin.mk_le_mk.2 (Nat.zero_le _)
  · exact Fin.mk_le_mk.2 (Nat.zero_le _)
  · omega
  · exact Fin.mk_le_mk.2 (Nat.add_le_add_right (ψ.toOrderHom.monotone (Fin.mk_le_mk.2 (by omega))) 1)
  · have := (ψ.toOrderHom ⟨i.val - 1, by omega⟩).isLt
    exact Fin.mk_le_mk.2 (by omega)
  · omega
  · omega
  · exact le_rfl

theorem joinStep_zero {a b : SimplexCategory} (ψ : a ⟶ b) :
    (joinStep ψ ⟨0, by omega⟩).val = 0 := by
  dsimp only [joinStep]; rfl

theorem joinStep_mid {a b : SimplexCategory} (ψ : a ⟶ b) (k : ℕ) (hk : k ≤ a.len) :
    (joinStep ψ ⟨k + 1, by omega⟩).val = (ψ.toOrderHom ⟨k, by omega⟩).val + 1 := by
  unfold joinStep
  split
  · rename_i h; simp at h
  · split
    · rfl
    · rename_i h; dsimp at h; omega

theorem joinStep_top {a b : SimplexCategory} (ψ : a ⟶ b) :
    (joinStep ψ ⟨a.len + 2, by omega⟩).val = b.len + 2 := by
  unfold joinStep
  split
  · rename_i h; simp at h
  · split
    · rename_i h; dsimp at h; omega
    · rfl

theorem joinStep_id (a : SimplexCategory) (i : Fin (a.len + 3)) :
    joinStep (𝟙 a) i = i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi0, joinStep_zero]
  · by_cases h1 : i.val ≤ a.len + 1
    · have him : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [him, joinStep_mid _ (i.val - 1) (by omega)]
      change i.val - 1 + 1 = (i.val - 1) + 1
      rfl
    · have hit : i = ⟨a.len + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hit, joinStep_top]

theorem joinStep_comp {a b c : SimplexCategory} (ψ₁ : a ⟶ b) (ψ₂ : b ⟶ c)
    (i : Fin (a.len + 3)) : joinStep (ψ₁ ≫ ψ₂) i = joinStep ψ₂ (joinStep ψ₁ i) := by
  apply Fin.ext
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi0, joinStep_zero]
    have hstep : joinStep ψ₁ ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (joinStep_zero ψ₁)
    rw [hstep, joinStep_zero]
  · by_cases h1 : i.val ≤ a.len + 1
    · have him : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [him, joinStep_mid _ (i.val - 1) (by omega)]
      have hlt := (ψ₁.toOrderHom ⟨i.val - 1, by omega⟩).isLt
      have hstep : joinStep ψ₁ ⟨(i.val - 1) + 1, by omega⟩ =
          ⟨(ψ₁.toOrderHom ⟨i.val - 1, by omega⟩).val + 1, by omega⟩ :=
        Fin.ext (joinStep_mid ψ₁ (i.val - 1) (by omega))
      rw [hstep, joinStep_mid ψ₂ (ψ₁.toOrderHom ⟨i.val - 1, by omega⟩).val (by omega)]
      rfl
    · have hit : i = ⟨a.len + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hit, joinStep_top]
      have hstep : joinStep ψ₁ ⟨a.len + 2, by omega⟩ = ⟨b.len + 2, by omega⟩ :=
        Fin.ext (joinStep_top ψ₁)
      rw [hstep, joinStep_top]

theorem exists_unique_gap {a b : SimplexCategory} (ψ : a ⟶ b) (j : Fin (b.len + 2)) :
    ∃! r : Fin (a.len + 2),
      (joinStep ψ ⟨r.val, by omega⟩).val ≤ j.val ∧
      j.val < (joinStep ψ ⟨r.val + 1, by omega⟩).val := by
  have hex : ∃ r : Fin (a.len + 2),
      (joinStep ψ ⟨r.val, by omega⟩).val ≤ j.val ∧
      j.val < (joinStep ψ ⟨r.val + 1, by omega⟩).val := by
    by_contra hno
    push Not at hno
    have hind : ∀ n : ℕ, (hn : n ≤ a.len + 2) → (joinStep ψ ⟨n, by omega⟩).val ≤ j.val := by
      intro n
      induction n with
      | zero => intro _; rw [joinStep_zero]; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have hm' : m < a.len + 2 := by omega
        exact hno ⟨m, hm'⟩ (ih (by omega))
    have htop := hind (a.len + 2) le_rfl
    rw [joinStep_top] at htop
    have hj := j.isLt
    omega
  obtain ⟨r, hr⟩ := hex
  refine ⟨r, hr, fun r' hr' ↦ ?_⟩
  by_contra hne
  have hnev : r'.val ≠ r.val := fun h ↦ hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hnev with hlt | hgt
  · have hm : joinStep ψ ⟨r'.val + 1, by omega⟩ ≤ joinStep ψ ⟨r.val, by omega⟩ :=
      joinStep_mono ψ (Fin.mk_le_mk.2 (by omega))
    have : (joinStep ψ ⟨r'.val + 1, by omega⟩).val ≤ (joinStep ψ ⟨r.val, by omega⟩).val := hm
    omega
  · have hm : joinStep ψ ⟨r.val + 1, by omega⟩ ≤ joinStep ψ ⟨r'.val, by omega⟩ :=
      joinStep_mono ψ (Fin.mk_le_mk.2 (by omega))
    have : (joinStep ψ ⟨r.val + 1, by omega⟩).val ≤ (joinStep ψ ⟨r'.val, by omega⟩).val := hm
    omega

def gapMap {a b : SimplexCategory} (ψ : a ⟶ b) (j : Fin (b.len + 2)) : Fin (a.len + 2) :=
  Classical.choose (exists_unique_gap ψ j)

theorem gapMap_spec {a b : SimplexCategory} (ψ : a ⟶ b) (j : Fin (b.len + 2)) :
    (joinStep ψ ⟨(gapMap ψ j).val, by omega⟩).val ≤ j.val ∧
    j.val < (joinStep ψ ⟨(gapMap ψ j).val + 1, by omega⟩).val :=
  (Classical.choose_spec (exists_unique_gap ψ j)).1

theorem gapMap_eq_iff {a b : SimplexCategory} (ψ : a ⟶ b) (j : Fin (b.len + 2))
    (r : Fin (a.len + 2)) :
    gapMap ψ j = r ↔
      (joinStep ψ ⟨r.val, by omega⟩).val ≤ j.val ∧
      j.val < (joinStep ψ ⟨r.val + 1, by omega⟩).val :=
  ⟨fun h ↦ h ▸ gapMap_spec ψ j,
   fun h ↦ ((Classical.choose_spec (exists_unique_gap ψ j)).2 r h).symm⟩

theorem gapMap_id (a : SimplexCategory) (j : Fin (a.len + 2)) : gapMap (𝟙 a) j = j := by
  rw [gapMap_eq_iff, joinStep_id, joinStep_id]
  exact ⟨le_rfl, Nat.lt_succ_self _⟩

theorem gapMap_comp {a b c : SimplexCategory} (ψ₁ : a ⟶ b) (ψ₂ : b ⟶ c) (j : Fin (c.len + 2)) :
    gapMap (ψ₁ ≫ ψ₂) j = gapMap ψ₁ (gapMap ψ₂ j) := by
  rw [gapMap_eq_iff, joinStep_comp, joinStep_comp]
  set s := gapMap ψ₂ j
  set r := gapMap ψ₁ s
  have hs := gapMap_spec ψ₂ j
  have hr := gapMap_spec ψ₁ s
  have h1 : joinStep ψ₂ (joinStep ψ₁ ⟨r.val, by omega⟩) ≤ joinStep ψ₂ ⟨s.val, by omega⟩ :=
    joinStep_mono ψ₂ (Fin.mk_le_mk.2 hr.1)
  have h2 : joinStep ψ₂ ⟨s.val + 1, by omega⟩ ≤ joinStep ψ₂ (joinStep ψ₁ ⟨r.val + 1, by omega⟩) :=
    joinStep_mono ψ₂ (Fin.mk_le_mk.2 (Nat.succ_le_of_lt hr.2))
  exact ⟨le_trans h1 hs.1, lt_of_lt_of_le hs.2 h2⟩

theorem gapMap_mono {a b : SimplexCategory} (ψ : a ⟶ b) : Monotone (gapMap ψ) := by
  intro j₁ j₂ hle
  by_contra hnot
  have hlt : (gapMap ψ j₂).val < (gapMap ψ j₁).val := Nat.lt_of_not_ge hnot
  have h1 := gapMap_spec ψ j₁
  have h2 := gapMap_spec ψ j₂
  have hm : joinStep ψ ⟨(gapMap ψ j₂).val + 1, by omega⟩ ≤
      joinStep ψ ⟨(gapMap ψ j₁).val, by omega⟩ :=
    joinStep_mono ψ (Fin.mk_le_mk.2 (Nat.succ_le_of_lt hlt))
  have hle' : j₁.val ≤ j₂.val := hle
  have hm' : (joinStep ψ ⟨(gapMap ψ j₂).val + 1, by omega⟩).val ≤
      (joinStep ψ ⟨(gapMap ψ j₁).val, by omega⟩).val := hm
  omega

theorem gapMap_zero {a b : SimplexCategory} (ψ : a ⟶ b) :
    gapMap ψ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  rw [gapMap_eq_iff]
  change (joinStep ψ ⟨0, by omega⟩).val ≤ 0 ∧ 0 < (joinStep ψ ⟨0 + 1, by omega⟩).val
  rw [joinStep_zero, joinStep_mid ψ 0 (Nat.zero_le _)]
  omega

theorem gapMap_last {a b : SimplexCategory} (ψ : a ⟶ b) :
    gapMap ψ ⟨b.len + 1, by omega⟩ = ⟨a.len + 1, by omega⟩ := by
  rw [gapMap_eq_iff]
  change (joinStep ψ ⟨a.len + 1, by omega⟩).val ≤ b.len + 1 ∧
    b.len + 1 < (joinStep ψ ⟨a.len + 2, by omega⟩).val
  rw [joinStep_mid ψ a.len le_rfl, joinStep_top]
  have hlt := (ψ.toOrderHom ⟨a.len, by omega⟩).isLt
  omega

def monotoneTotalAssoc {m n : ℕ} (f : Fin m → Fin n) (_hf : Monotone f) :
    AssocObj.mk (FinitePointed.obj.{u} m) ⟶ AssocObj.mk (FinitePointed.obj.{u} n) :=
  ⟨(⟨Option.map fun i ↦ ULift.up (f i.down), rfl⟩,
    fun i₁ i₂ ↦ f i₁.down = f i₂.down ∧ i₁.down ≤ i₂.down),
    ⟨fun i₁ i₂ h ↦ ⟨ULift.up (f i₁.down), rfl, congrArg (fun x ↦ some (ULift.up x)) h.1.symm⟩,
     fun _ _ _ ↦ ⟨rfl, le_rfl⟩,
     fun _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, le_trans h₁.2 h₂.2⟩,
     fun _ _ h₁ h₂ ↦ ULift.ext (le_antisymm h₁.2 h₂.2),
     fun i₁ i₂ _ h₁ h₂ ↦ by
       have heq : f i₁.down = f i₂.down :=
         congrArg ULift.down (Option.some.inj (h₁.trans h₂.symm))
       rcases le_total i₁.down i₂.down with h | h
       · exact Or.inl ⟨heq, h⟩
       · exact Or.inr ⟨heq.symm, h⟩⟩⟩

theorem monotoneTotalAssoc_id (m : ℕ) :
    monotoneTotalAssoc.{u} (id : Fin m → Fin m) monotone_id =
      𝟙 (AssocObj.mk (FinitePointed.obj.{u} m)) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · apply Pointed.Hom.ext; funext x; cases x <;> rfl
  · funext i₁ i₂; apply propext
    exact ⟨fun h ↦ ULift.ext h.1, fun h ↦ by subst h; exact ⟨rfl, le_rfl⟩⟩

theorem monotoneTotalAssoc_comp {l m n : ℕ} (f : Fin l → Fin m) (hf : Monotone f)
    (g : Fin m → Fin n) (hg : Monotone g) :
    monotoneTotalAssoc.{u} (g ∘ f) (hg.comp hf) =
      monotoneTotalAssoc.{u} f hf ≫ monotoneTotalAssoc.{u} g hg := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · apply Pointed.Hom.ext; funext x; cases x <;> rfl
  · funext i₁ i₂; apply propext
    constructor
    · rintro ⟨heq, hle⟩
      refine ⟨ULift.up (f i₁.down), ULift.up (f i₂.down), ULift.up (g (f i₁.down)),
        rfl, rfl, rfl, congrArg (fun x ↦ some (ULift.up x)) heq.symm, ?_⟩
      by_cases hfEq : ULift.up.{u} (f i₁.down) = ULift.up.{u} (f i₂.down)
      · exact Or.inl ⟨hfEq, congrArg ULift.down hfEq, hle⟩
      · exact Or.inr ⟨hfEq, heq, hf hle⟩
    · rintro ⟨j₁, j₂, c, hf₁, hf₂, hg₁, hg₂, hrel⟩
      have hj1 : j₁ = ULift.up (f i₁.down) := (Option.some.inj hf₁).symm
      have hj2 : j₂ = ULift.up (f i₂.down) := (Option.some.inj hf₂).symm
      subst hj1; subst hj2
      have hgeq : g (f i₁.down) = g (f i₂.down) :=
        congrArg ULift.down (Option.some.inj (hg₁.trans hg₂.symm))
      refine ⟨hgeq, ?_⟩
      rcases hrel with ⟨_, _, hle⟩ | ⟨hne, _, hgle⟩
      · exact hle
      · by_contra hnot
        have hlt : i₂.down < i₁.down := Nat.lt_of_not_ge hnot
        have hle' : f i₂.down ≤ f i₁.down := hf (le_of_lt hlt)
        exact hne (ULift.ext (le_antisymm hgle hle'))

abbrev barBimObj (a : SimplexCategory) : BimObj.{u} :=
  ⟨⟨FinitePointed.obj.{u} (a.len + 2)⟩,
    fun i ↦ if i.down.val = 0 then 0 else if i.down.val = a.len + 1 then 2 else 1⟩

theorem barBimObj_eq_zero {a : SimplexCategory} {i : ULift.{u} (Fin (a.len + 2))}
    (h : (barBimObj a).color i = 0) : i = ULift.up ⟨0, by omega⟩ := by
  apply ULift.ext; apply Fin.ext
  dsimp only [barBimObj] at h
  split_ifs at h with h0 h1
  · exact h0
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem barBimObj_eq_two {a : SimplexCategory} {i : ULift.{u} (Fin (a.len + 2))}
    (h : (barBimObj a).color i = 2) : i = ULift.up ⟨a.len + 1, by omega⟩ := by
  apply ULift.ext; apply Fin.ext
  dsimp only [barBimObj] at h
  split_ifs at h with h0 h1
  · exact absurd h (by decide)
  · exact h1
  · exact absurd h (by decide)

def barToBim : (AsSmall.{u} SimplexCategory)ᵒᵖ ⥤ BimObj.{u} where
  obj n := barBimObj (AsSmall.down.obj n.unop)
  map {m n} φ :=
    let ψ := AsSmall.down.map φ.unop
    ⟨monotoneTotalAssoc (gapMap ψ) (gapMap_mono ψ), by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi j hj
        have hi0 := barBimObj_eq_zero hi
        rw [hi0] at hj
        have hj0 : j = ULift.up ⟨0, Nat.zero_lt_succ _⟩ := by
          have := congrArg ULift.down (Option.some.inj hj)
          exact ULift.ext (this.symm.trans (gapMap_zero ψ))
        rw [hj0]; simp
      · intro i hi j hj
        have hiL := barBimObj_eq_two hi
        rw [hiL] at hj
        have hjL : j = ULift.up ⟨(AsSmall.down.obj n.unop).len + 1, Nat.lt_succ_self _⟩ := by
          have := congrArg ULift.down (Option.some.inj hj)
          exact ULift.ext (this.symm.trans (gapMap_last ψ))
        rw [hjL]; simp
      · intro j hj
        have hj0 := barBimObj_eq_zero hj
        rw [hj0]
        refine ⟨ULift.up ⟨0, Nat.zero_lt_succ _⟩, by simp,
          congrArg (fun x ↦ some (ULift.up x)) (gapMap_zero ψ), ?_, ?_⟩
        · intro i' hi' _; exact barBimObj_eq_zero hi'
        · intro i' hfi'
          have hgi : gapMap ψ i'.down = ⟨0, Nat.zero_lt_succ _⟩ :=
            congrArg ULift.down (Option.some.inj hfi')
          refine ⟨⟨(gapMap_zero ψ).trans hgi.symm, Nat.zero_le _⟩, fun hcol2 ↦ ?_⟩
          have hiL := barBimObj_eq_two hcol2
          rw [hiL] at hgi
          have hlast := gapMap_last ψ
          have := congrArg Fin.val (hlast.symm.trans hgi)
          dsimp at this; omega
      · intro j hj
        have hjL := barBimObj_eq_two hj
        rw [hjL]
        refine ⟨ULift.up ⟨(AsSmall.down.obj m.unop).len + 1, Nat.lt_succ_self _⟩, by simp,
          congrArg (fun x ↦ some (ULift.up x)) (gapMap_last ψ), ?_, ?_⟩
        · intro i' hi' _; exact barBimObj_eq_two hi'
        · intro i' hfi'
          have hgi : gapMap ψ i'.down = ⟨(AsSmall.down.obj n.unop).len + 1, Nat.lt_succ_self _⟩ :=
            congrArg ULift.down (Option.some.inj hfi')
          refine ⟨⟨hgi.trans (gapMap_last ψ).symm, Nat.le_of_lt_succ i'.down.isLt⟩, fun hcol0 ↦ ?_⟩
          have hi0 := barBimObj_eq_zero hcol0
          rw [hi0] at hgi
          have hzero := gapMap_zero ψ
          have := congrArg Fin.val (hzero.symm.trans hgi)
          dsimp at this; omega⟩
  map_id m := Subtype.ext (by
    change monotoneTotalAssoc (gapMap (𝟙 (AsSmall.down.obj m.unop))) (gapMap_mono _) = _
    have hfun : gapMap (𝟙 (AsSmall.down.obj m.unop)) = id := funext (gapMap_id _)
    refine (?_ : monotoneTotalAssoc (gapMap (𝟙 (AsSmall.down.obj m.unop))) (gapMap_mono _) =
        monotoneTotalAssoc id monotone_id).trans (monotoneTotalAssoc_id _)
    congr 1)
  map_comp φ₁ φ₂ := Subtype.ext (by
    change monotoneTotalAssoc (gapMap (AsSmall.down.map (φ₁ ≫ φ₂).unop)) (gapMap_mono _) =
      monotoneTotalAssoc (gapMap (AsSmall.down.map φ₁.unop)) (gapMap_mono _) ≫
        monotoneTotalAssoc (gapMap (AsSmall.down.map φ₂.unop)) (gapMap_mono _)
    have hfun : gapMap (AsSmall.down.map (φ₁ ≫ φ₂).unop) =
        gapMap (AsSmall.down.map φ₂.unop) ∘ gapMap (AsSmall.down.map φ₁.unop) :=
      funext fun j ↦ gapMap_comp (AsSmall.down.map φ₂.unop) (AsSmall.down.map φ₁.unop) j
    refine (?_ : monotoneTotalAssoc (gapMap (AsSmall.down.map (φ₁ ≫ φ₂).unop)) (gapMap_mono _) =
        monotoneTotalAssoc (gapMap (AsSmall.down.map φ₂.unop) ∘ gapMap (AsSmall.down.map φ₁.unop))
          ((gapMap_mono _).comp (gapMap_mono _))).trans
      (monotoneTotalAssoc_comp _ _ _ _)
    congr 1)

/-- Natural transformation `β : U ⇒ const ⟨1⟩` in `Assoc⊗` for the two-sided bar construction
(HA Construction 4.4.2.7). -/
def activeToOne (m : ℕ) :
    AssocObj.mk (FinitePointed.obj.{u} m) ⟶ AssocObj.mk (FinitePointed.obj.{u} 1) :=
  monotoneTotalAssoc (fun _ : Fin m ↦ (0 : Fin 1)) (fun _ _ _ ↦ le_rfl)

def barBetaNatTrans :
    barToBim.{u} ⋙ bimToAssoc.{u} ⟶
      (CategoryTheory.Functor.const _).obj ⟨FinitePointed.obj.{u} 1⟩ where
  app a := activeToOne ((AsSmall.down.obj a.unop).len + 2)
  naturality _ b φ :=
    (monotoneTotalAssoc_comp (gapMap (AsSmall.down.map φ.unop)) (gapMap_mono _)
      (fun _ : Fin ((AsSmall.down.obj b.unop).len + 2) ↦ (0 : Fin 1))
      (fun _ _ _ ↦ le_rfl)).symm.trans (Category.comp_id _).symm

abbrev SimpOp : SSet.{u} := nerve (AsSmall.{u} SimplexCategory)ᵒᵖ

def barBetaAssoc : SimpOp.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ nerve AssocObj.{u} :=
  HigherToposTheory.nerveNatTransCylinder barBetaNatTrans.{u}

theorem iota0_barBetaAssoc :
    ι₀ ≫ barBetaAssoc.{u} = nerveMap barToBim.{u} ≫ nerveMap bimToAssoc.{u} := by
  rw [barBetaAssoc, HigherToposTheory.ι₀_nerveNatTransCylinder]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
    let g := ((nerveMap (barToBim ⋙ bimToAssoc)).app n a).map f
    change g = eqToHom rfl ≫ g ≫ eqToHom rfl
    simp)

/-- Fibered left-module ∞-operad `LMod_R(C)⊗ ⟶ Eₖ⊗`. -/
def LModOperad {k : ℕ} {X : SSet.{u}} (p : X ⟶ ek.{u} (1 + k)) (R : ek.{u} (1 + k) ⟶ X) :
    SSet.{u} :=
  let μ : ek 1 ⊗ ek k ⟶ ek (1 + k) := ekMul 1 k
  { obj := fun n ↦
      { d : (ek k).obj n × (LME1 ⊗ (Δ[n.unop.len] : SSet.{u}) ⟶ X) //
        d.2 ≫ p = (lmE1ToE1 ⊗ₘ SSet.yonedaEquiv.symm d.1) ≫ μ ∧
        (e1ToLME1 ▷ (Δ[n.unop.len] : SSet.{u})) ≫ d.2 =
          (𝟙 (ek 1) ⊗ₘ SSet.yonedaEquiv.symm d.1) ≫ μ ≫ R ∧
        ∀ (v : ⦋0⦌ ⟶ n.unop) (e : (Δ[1] : SSet.{u}) ⟶ LME1),
          isInertEdge (lmE1ToE1 ≫ ekStruct 1) e →
          isInertEdge (p ≫ ekStruct (1 + k))
            (e ≫ lift (𝟙 LME1) (stdSimplex.isTerminalObj₀.from LME1 ≫ SSet.stdSimplex.map v) ≫ d.2) }
    map := fun {m n} φ ↦ ↾fun d ↦
      ⟨((ek k).map φ d.1.1, (LME1 ◁ SSet.stdSimplex.map φ.unop) ≫ d.1.2), by
        refine ⟨?_, ?_, ?_⟩
        · rw [Category.assoc, d.2.1, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
            Category.id_comp, yonedaEquiv_symm_map_eq]
        · rw [← whisker_exchange_assoc, d.2.2.1, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
            Category.id_comp, yonedaEquiv_symm_map_eq]
        · intro v e he
          have hv := d.2.2.2 (v ≫ φ.unop) e he
          have hlift : lift (𝟙 LME1.{u}) (stdSimplex.isTerminalObj₀.{u}.from LME1.{u} ≫
              SSet.stdSimplex.map v) ≫ (LME1.{u} ◁ SSet.stdSimplex.map φ.unop) =
              lift (𝟙 LME1.{u}) (stdSimplex.isTerminalObj₀.{u}.from LME1.{u} ≫
                SSet.stdSimplex.map (v ≫ φ.unop)) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp [SSet.stdSimplex.map_comp, Category.assoc]
          simpa [Category.assoc, hlift] using hv⟩
    map_id := fun _ ↦ by
      apply ConcreteCategory.hom_ext; intro d; refine Subtype.ext (Prod.ext (by simp) ?_); simp
    map_comp := fun _ _ ↦ by
      apply ConcreteCategory.hom_ext; intro d; refine Subtype.ext (Prod.ext (by simp) ?_)
      simp [Category.assoc] }

def lmodProj {k : ℕ} {X : SSet.{u}} (p : X ⟶ ek.{u} (1 + k)) (R : ek.{u} (1 + k) ⟶ X) :
    LModOperad p R ⟶ ek.{u} k where
  app _ := ↾fun d ↦ d.1.1
  naturality _ _ _ := rfl

def lmodForgetToX {k : ℕ} {X : SSet.{u}} (p : X ⟶ ek.{u} (1 + k)) (R : ek.{u} (1 + k) ⟶ X)
    (m : LME1.{u} _⦋0⦌) : LModOperad p R ⟶ X where
  app n := ↾fun d ↦ SSet.yonedaEquiv
    (lift (SSet.const (X := (Δ[n.unop.len] : SSet.{u})) m) (𝟙 (Δ[n.unop.len] : SSet.{u})) ≫ d.1.2)
  naturality {a b} φ := by
    apply ConcreteCategory.hom_ext
    intro d
    have hlift : lift (SSet.const (X := (Δ[b.unop.len] : SSet.{u})) m)
        (𝟙 (Δ[b.unop.len] : SSet.{u})) ≫ (LME1.{u} ◁ SSet.stdSimplex.map φ.unop) =
        SSet.stdSimplex.map φ.unop ≫ lift (SSet.const (X := (Δ[a.unop.len] : SSet.{u})) m)
          (𝟙 (Δ[a.unop.len] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.lift_fst, Category.assoc, CartesianMonoidalCategory.lift_fst,
          SSet.comp_const]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
          Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
    change SSet.yonedaEquiv (lift (SSet.const (X := (Δ[b.unop.len] : SSet.{u})) m)
        (𝟙 (Δ[b.unop.len] : SSet.{u})) ≫
        (LME1.{u} ◁ SSet.stdSimplex.map φ.unop) ≫ d.1.2) =
      X.map φ (SSet.yonedaEquiv (lift (SSet.const (X := (Δ[a.unop.len] : SSet.{u})) m)
        (𝟙 (Δ[a.unop.len] : SSet.{u})) ≫ d.1.2))
    rw [← Category.assoc, hlift, Category.assoc]
    exact (SSet.yonedaEquiv_naturality φ.unop
      (lift (SSet.const (X := (Δ[a.unop.len] : SSet.{u})) m)
        (𝟙 (Δ[a.unop.len] : SSet.{u})) ≫ d.1.2)).symm

def lmodForgetMon {k : ℕ} {X : SSet.{u}} (p : X ⟶ ek.{u} (1 + k)) (R : ek.{u} (1 + k) ⟶ X)
    (m : LME1.{u} _⦋0⦌) (hm1 : lmE1ToE1.app (op ⦋0⦌) m = oneE1Vertex) :
    LModOperad p R ⟶ pullback p (ekInclRight k) :=
  pullback.lift (lmodForgetToX p R m) (lmodProj p R) (by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro d
    change SSet.yonedaEquiv (lift (SSet.const (X := (Δ[n.unop.len] : SSet.{u})) m)
        (𝟙 (Δ[n.unop.len] : SSet.{u})) ≫ d.1.2 ≫ p) =
      (ekInclRight k).app n d.1.1
    rw [d.2.1]
    have h1 : lift (SSet.const (X := (Δ[n.unop.len] : SSet.{u})) m)
        (𝟙 (Δ[n.unop.len] : SSet.{u})) ≫ (lmE1ToE1 ⊗ₘ SSet.yonedaEquiv.symm d.1.1) =
        SSet.yonedaEquiv.symm d.1.1 ≫ lift (SSet.const (X := ek.{u} k) oneE1Vertex) (𝟙 (ek k)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
          CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp, hm1,
          Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
      · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
          CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
          Category.assoc, CartesianMonoidalCategory.lift_snd, Category.comp_id]
    rw [← Category.assoc, h1, Category.assoc]
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm d.1.1 ≫ ekInclRight k) =
      (ekInclRight k).app n d.1.1
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])

def LModFiber {D : SSet.{u}} (q : D ⟶ ek.{u} 1) (A : ek.{u} 1 ⟶ D) : SSet.{u} :=
  { obj := fun n ↦
      { F : LME1 ⊗ (Δ[n.unop.len] : SSet.{u}) ⟶ D //
        F ≫ q = fst LME1 _ ≫ lmE1ToE1 ∧
        (e1ToLME1 ▷ (Δ[n.unop.len] : SSet.{u})) ≫ F = fst (ek 1) _ ≫ A ∧
        ∀ (v : ⦋0⦌ ⟶ n.unop) (e : (Δ[1] : SSet.{u}) ⟶ LME1),
          isInertEdge (lmE1ToE1 ≫ ekStruct 1) e →
          isInertEdge (q ≫ ekStruct 1)
            (e ≫ lift (𝟙 LME1) (stdSimplex.isTerminalObj₀.from LME1 ≫ SSet.stdSimplex.map v) ≫ F) }
    map := fun {m n} φ ↦ ↾fun F ↦
      ⟨(LME1 ◁ SSet.stdSimplex.map φ.unop) ≫ F.1, by
        refine ⟨?_, ?_, ?_⟩
        · rw [Category.assoc, F.2.1, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
        · rw [← whisker_exchange_assoc, F.2.2.1, ← Category.assoc,
            CartesianMonoidalCategory.whiskerLeft_fst]
        · intro v e he
          have hv := F.2.2.2 (v ≫ φ.unop) e he
          have hlift : lift (𝟙 LME1.{u}) (stdSimplex.isTerminalObj₀.{u}.from LME1.{u} ≫
              SSet.stdSimplex.map v) ≫ (LME1.{u} ◁ SSet.stdSimplex.map φ.unop) =
              lift (𝟙 LME1.{u}) (stdSimplex.isTerminalObj₀.{u}.from LME1.{u} ≫
                SSet.stdSimplex.map (v ≫ φ.unop)) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp [SSet.stdSimplex.map_comp, Category.assoc]
          simpa [Category.assoc, hlift] using hv⟩
    map_id := fun _ ↦ by apply ConcreteCategory.hom_ext; intro F; exact Subtype.ext (by simp)
    map_comp := fun _ _ ↦ by
      apply ConcreteCategory.hom_ext; intro F; exact Subtype.ext (by simp [Category.assoc]) }

def RModFiber {D : SSet.{u}} (q : D ⟶ ek.{u} 1) (A : ek.{u} 1 ⟶ D) : SSet.{u} :=
  { obj := fun n ↦
      { F : RME1 ⊗ (Δ[n.unop.len] : SSet.{u}) ⟶ D //
        F ≫ q = fst RME1 _ ≫ rmE1ToE1 ∧
        (e1ToRME1 ▷ (Δ[n.unop.len] : SSet.{u})) ≫ F = fst (ek 1) _ ≫ A ∧
        ∀ (v : ⦋0⦌ ⟶ n.unop) (e : (Δ[1] : SSet.{u}) ⟶ RME1),
          isInertEdge (rmE1ToE1 ≫ ekStruct 1) e →
          isInertEdge (q ≫ ekStruct 1)
            (e ≫ lift (𝟙 RME1) (stdSimplex.isTerminalObj₀.from RME1 ≫ SSet.stdSimplex.map v) ≫ F) }
    map := fun {m n} φ ↦ ↾fun F ↦
      ⟨(RME1 ◁ SSet.stdSimplex.map φ.unop) ≫ F.1, by
        refine ⟨?_, ?_, ?_⟩
        · rw [Category.assoc, F.2.1, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
        · rw [← whisker_exchange_assoc, F.2.2.1, ← Category.assoc,
            CartesianMonoidalCategory.whiskerLeft_fst]
        · intro v e he
          have hv := F.2.2.2 (v ≫ φ.unop) e he
          have hlift : lift (𝟙 RME1.{u}) (stdSimplex.isTerminalObj₀.{u}.from RME1.{u} ≫
              SSet.stdSimplex.map v) ≫ (RME1.{u} ◁ SSet.stdSimplex.map φ.unop) =
              lift (𝟙 RME1.{u}) (stdSimplex.isTerminalObj₀.{u}.from RME1.{u} ≫
                SSet.stdSimplex.map (v ≫ φ.unop)) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp [SSet.stdSimplex.map_comp, Category.assoc]
          simpa [Category.assoc, hlift] using hv⟩
    map_id := fun _ ↦ by apply ConcreteCategory.hom_ext; intro F; exact Subtype.ext (by simp)
    map_comp := fun _ _ ↦ by
      apply ConcreteCategory.hom_ext; intro F; exact Subtype.ext (by simp [Category.assoc]) }

end

end RelativeTensorChangeOfRing

open RelativeTensorChangeOfRing

/-- Higher Algebra, Proposition 7.1.3.3 (p. 1215).

Let `C` be an `E₂`-monoidal ∞-category, represented by a coCartesian fibration of ∞-operads
`p : X ⟶ E₂⊗`, such that the underlying ∞-category `C` admits geometric realizations of simplicial
objects and every induced binary tensor product `C × C ⟶ C` preserves geometric realizations
separately in each variable.

Let `R ∈ Alg_{/E₂}(C)`, so that `LMod_R(C)⊗ ⟶ E₁⊗` is an `E₁`-monoidal ∞-category with forgetful
∞-operad map `θ⊗ : LMod_R(C)⊗ ⟶ C⊗ ×_{E₂⊗} E₁⊗` over `E₁⊗`, inducing the forgetful functor
`θ : LMod_R(C) ⟶ C` on underlying fibers over `⟨1⟩`. Let `A ∈ Alg_{/E₁}(LMod_R(C))`, with image
`A₀ = A ≫ θ⊗` in `Alg_{E₁/E₂}(C)`.

Given `M ∈ RMod_A(LMod_R(C))` and `N ∈ LMod_A(LMod_R(C))`, let `F₀ : Bim_{E₁}⊗ ⟶ LMod_R(C)⊗` be
an ∞-operad lift extending `M` on `RM_{E₁}⊗` and `N` on `LM_{E₁}⊗` (Proposition 4.4.1.11). Using
the two-sided bar construction of Construction 4.4.2.7 and Theorem 4.4.2.8, a lift
`β : N(Δᵒᵖ) × Δ¹ ⟶ E₁⊗` of the bar transformation `U ⇒ const ⟨1⟩` determines:
* the bar simplicial object `Bar_A(M, N)•` in `LMod_R(C)` (via a `qR`-coCartesian natural
  transformation `H` from `F₀ ∘ U` over `β`) and its geometric realization `M ⊗_A N` (colimit
  cocone `c`);
* the bar simplicial object `Bar_{A₀}(θ_R M, θ_L N)•` in `C` (via a `p₁`-coCartesian natural
  transformation `H₀` from `θ⊗ ∘ F₀ ∘ U` over `β`) and its geometric realization
  `θ_R M ⊗_{A₀} θ_L N` (colimit cocone `c₀`);
* the canonical comparison transformation `α : Bar_{A₀}(θ_R M, θ_L N)• ⇒ θ ∘ Bar_A(M, N)•`
  from the `p₁`-coCartesian universal property of `H₀`, and the induced comparison cocone map `C`
  whose component at the cone vertex is `φ_{M,N} : θ_R M ⊗_{A₀} θ_L N → θ(M ⊗_A N)`.

Note on minor printed typo: the printed statement writes `LMod_A(C)` and `RMod_A(C)` for the
codomains of `θ_L` and `θ_R` where `LMod_{A₀}(C)` and `RMod_{A₀}(C)` are meant (as written in the
displayed formula `θ_R(M) ⊗_{A₀} θ_L(N) → θ(M ⊗_A N)`).

The proposition asserts that for every pair `(M, N)`, the canonical comparison map `φ_{M,N}` is
an equivalence in `C`. -/
noncomputable def relativeTensorChangeOfRing : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, isInertEdge p e → isInertEdge q (e ≫ F)
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let isSum {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) {N : FinitePointed.{u}}
      (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, q.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (e i).edge)
  let induced {X O : SSet.{u}} (p : X ⟶ O) {T T' : O _⦋0⦌} (g : Edge T T')
      (F : fiber p T ⟶ fiber p T') : Prop :=
    ∃ H : fiber p T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p T ∧ ι₁ ≫ H = F ≫ inc p T' ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
      ∀ c : (fiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isTensor {X O : SSet.{u}} (p : X ⟶ O) {N : FinitePointed.{u}}
      {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌} (g : ∀ i, Edge T (T' i)) (f : Edge T U)
      (G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) : Prop :=
    ∃ (F : ∀ i, fiber p T ⟶ fiber p (T' i)) (L : fiber p T ⟶ fiber p U),
      (∀ i, induced p (g i) (F i)) ∧ induced p f L ∧ AreHomotopic (Pi.lift F ≫ G) L
  let admitsGeoReal (C : SSet.{u}) : Prop :=
    ∀ d : SimpOp.{u} ⟶ C, ∃ c : simplicialJoin SimpOp.{u} (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl SimpOp.{u} Δ[0] ≫ c = d ∧ IsColimitDiagram c
  let preservesGeoReal {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    ∀ c : simplicialJoin SimpOp.{u} (Δ[0] : SSet.{u}) ⟶ C,
      IsColimitDiagram c → IsColimitDiagram (c ≫ F)
  let coneVertex : (simplicialJoin SimpOp.{u} (Δ[0] : SSet.{u})) _⦋0⦌ :=
    (simplicialJoinInr SimpOp.{u} (Δ[0] : SSet.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ ek.{u} 2),
    isOperadCocartesianFibration (ekStruct 2) p →
    (∀ T : (ek.{u} 2) _⦋0⦌, (ekStruct 2).app (op ⦋0⦌) T = one → admitsGeoReal (fiber p T)) →
    (∀ (T' : ULift.{u} (Fin 2) → (ek.{u} 2) _⦋0⦌) (T U : (ek.{u} 2) _⦋0⦌)
      (g : ∀ i, Edge T (T' i)) (f : Edge T U),
      isSum (ekStruct 2) T' T g →
      (ekStruct 2).app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β (FinitePointed.obj 2)) →
      ∀ G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U, isTensor p g f G →
        ∀ (i : ULift.{u} (Fin 2)) (s : fiber p (T' i) ⟶ ∏ᶜ fun j ↦ fiber p (T' j)),
          s ≫ Pi.π _ i = 𝟙 _ → (∀ j, j ≠ i → ∃ c, s ≫ Pi.π _ j = SSet.const c) →
            preservesGeoReal (s ≫ G)) →
    ∀ R : ek.{u} 2 ⟶ X, R ≫ p = 𝟙 (ek 2) →
      isOperadMap (ekStruct 2) (p ≫ ekStruct 2) R →
      let LModR : SSet.{u} := LModOperad (k := 1) p R
      let qR : LModR ⟶ ek.{u} 1 := lmodProj (k := 1) p R
      ∀ (mV : LME1.{u} _⦋0⦌)
        (_hm0 : lmE1ToLM.app (op ⦋0⦌) mV = mLMVertex)
        (hm1 : lmE1ToE1.app (op ⦋0⦌) mV = oneE1Vertex),
        let θMon := lmodForgetMon (k := 1) p R mV hm1
        let p1 : pullback p (ekInclRight 1) ⟶ ek.{u} 1 := pullback.snd _ _
        let θFiber : fiber qR oneE1Vertex ⟶ fiber p1 oneE1Vertex :=
          pullback.lift (inc qR oneE1Vertex ≫ θMon) (pullback.snd _ _) (by
            dsimp only [θMon, inc, qR, p1, lmodForgetMon]
            rw [Category.assoc, pullback.lift_snd, pullback.condition])
        ∀ A : ek.{u} 1 ⟶ LModR, A ≫ qR = 𝟙 (ek 1) →
          isOperadMap (ekStruct 1) (qR ≫ ekStruct 1) A →
          ∀ (M : (RModFiber qR A) _⦋0⦌) (N : (LModFiber qR A) _⦋0⦌),
            let M_map : RME1.{u} ⟶ LModR :=
              lift (𝟙 RME1.{u}) (stdSimplex.isTerminalObj₀.from RME1.{u}) ≫ M.1
            let N_map : LME1.{u} ⟶ LModR :=
              lift (𝟙 LME1.{u}) (stdSimplex.isTerminalObj₀.from LME1.{u}) ≫ N.1
            (∃ F₀ : BimE1.{u} ⟶ LModR,
              F₀ ≫ qR = bimE1ToE1 ∧
              isOperadMap (bimE1ToE1 ≫ ekStruct 1) (qR ≫ ekStruct 1) F₀ ∧
              rmE1ToBimE1 ≫ F₀ = M_map ∧ lmE1ToBimE1 ≫ F₀ = N_map) ∧
            (∃ βE1 : SimpOp.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ ek.{u} 1,
              βE1 ≫ e1ToAssoc = barBetaAssoc ∧ ι₁ ≫ βE1 = SSet.const oneE1Vertex) ∧
            ∀ (F₀ : BimE1.{u} ⟶ LModR),
              F₀ ≫ qR = bimE1ToE1 →
              isOperadMap (bimE1ToE1 ≫ ekStruct 1) (qR ≫ ekStruct 1) F₀ →
              rmE1ToBimE1 ≫ F₀ = M_map →
              lmE1ToBimE1 ≫ F₀ = N_map →
              ∀ (βE1 : SimpOp.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ ek.{u} 1)
                (hβ : βE1 ≫ e1ToAssoc = barBetaAssoc)
                (_hβ1 : ι₁ ≫ βE1 = SSet.const oneE1Vertex),
                let U_E1 : SimpOp.{u} ⟶ BimE1.{u} :=
                  pullback.lift (nerveMap barToBim.{u}) (ι₀ ≫ βE1) (by
                    rw [Category.assoc, hβ, iota0_barBetaAssoc])
                ∀ (BarA : SimpOp.{u} ⟶ fiber qR oneE1Vertex)
                  (H : SimpOp.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ LModR),
                  ι₀ ≫ H = U_E1 ≫ F₀ →
                  ι₁ ≫ H = BarA ≫ inc qR oneE1Vertex →
                  H ≫ qR = βE1 →
                  (∀ σ : SimpOp.{u} _⦋0⦌, IsCocartesianEdge qR (lift (SSet.const σ) (𝟙 _) ≫ H)) →
                  ∀ (BarA0 : SimpOp.{u} ⟶ fiber p1 oneE1Vertex)
                    (H₀ : SimpOp.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ pullback p (ekInclRight 1)),
                    ι₀ ≫ H₀ = U_E1 ≫ F₀ ≫ θMon →
                    ι₁ ≫ H₀ = BarA0 ≫ inc p1 oneE1Vertex →
                    H₀ ≫ p1 = βE1 →
                    (∀ σ : SimpOp.{u} _⦋0⦌, IsCocartesianEdge p1 (lift (SSet.const σ) (𝟙 _) ≫ H₀)) →
                    ∀ (c : simplicialJoin SimpOp.{u} (Δ[0] : SSet.{u}) ⟶ fiber qR oneE1Vertex),
                      simplicialJoinInl SimpOp.{u} Δ[0] ≫ c = BarA →
                      IsColimitDiagram c →
                      ∀ (c₀ : simplicialJoin SimpOp.{u} (Δ[0] : SSet.{u}) ⟶ fiber p1 oneE1Vertex),
                        simplicialJoinInl SimpOp.{u} Δ[0] ≫ c₀ = BarA0 →
                        IsColimitDiagram c₀ →
                        (∃ (α : SimpOp.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ fiber p1 oneE1Vertex)
                          (K : SimpOp.{u} ⊗ (Δ[2] : SSet.{u}) ⟶ pullback p (ekInclRight 1))
                          (C : simplicialJoin SimpOp.{u} (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
                            fiber p1 oneE1Vertex),
                          (SimpOp.{u} ◁ stdSimplex.map (SimplexCategory.δ 2)) ≫ K = H₀ ∧
                          (SimpOp.{u} ◁ stdSimplex.map (SimplexCategory.δ 1)) ≫ K = H ≫ θMon ∧
                          (SimpOp.{u} ◁ stdSimplex.map (SimplexCategory.δ 0)) ≫ K =
                            α ≫ inc p1 oneE1Vertex ∧
                          K ≫ p1 = (SimpOp.{u} ◁ stdSimplex.map (SimplexCategory.σ 1)) ≫ βE1 ∧
                          ι₀ ≫ C = c₀ ∧ ι₁ ≫ C = c ≫ θFiber ∧
                          (simplicialJoinInl SimpOp.{u} Δ[0] ▷ (Δ[1] : SSet.{u})) ≫ C = α) ∧
                        ∀ (α : SimpOp.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ fiber p1 oneE1Vertex)
                          (K : SimpOp.{u} ⊗ (Δ[2] : SSet.{u}) ⟶ pullback p (ekInclRight 1))
                          (C : simplicialJoin SimpOp.{u} (Δ[0] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
                            fiber p1 oneE1Vertex),
                          (SimpOp.{u} ◁ stdSimplex.map (SimplexCategory.δ 2)) ≫ K = H₀ →
                          (SimpOp.{u} ◁ stdSimplex.map (SimplexCategory.δ 1)) ≫ K = H ≫ θMon →
                          (SimpOp.{u} ◁ stdSimplex.map (SimplexCategory.δ 0)) ≫ K =
                            α ≫ inc p1 oneE1Vertex →
                          K ≫ p1 = (SimpOp.{u} ◁ stdSimplex.map (SimplexCategory.σ 1)) ≫ βE1 →
                          ι₀ ≫ C = c₀ → ι₁ ≫ C = c ≫ θFiber →
                          (simplicialJoinInl SimpOp.{u} Δ[0] ▷ (Δ[1] : SSet.{u})) ≫ C = α →
                          IsEquivalenceEdge (lift (SSet.const coneVertex) (𝟙 (Δ[1] : SSet.{u})) ≫ C)

end HASpec
