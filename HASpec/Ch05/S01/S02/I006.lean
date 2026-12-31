module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter1.CompactlyGeneratedProducts
public import HigherToposTheory.Chapter1.DiscreteNerves
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter2.CartesianEdges
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.ConeLifting
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.FreeCocompletionProperty
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (AdmitsColimitsIndexedBy AreHomotopic
  CompactlyGeneratedWeakHausdorff IsCartesianEdge IsCocartesianEdge IsCocartesianFibration
  IsLimitDiagram PreservesColimitsIndexedBy SmallQuasicategory TopologicalCategory
  ambientUniversalProjection catInfinity cgHom compactGeneration_refines
  discreteTopologicalNerveIso fullSubcategory isWeakHausdorff_of_t2 nerveEdge nerveJoinIso
  nerveProdComparison oppositeClassifier overMappingSpace simplicialJoin
  simplicialJoinBifunctor topologicalNerve topologicalNerveMap)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsFullyFaithful)
open HigherToposTheory.TopologicalCategory (discreteTopologicalCategory)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

namespace LittleCubesRightModulesSpec

noncomputable section

abbrev Cube (k : ℕ) : Type := Fin k → Set.Ioo (-1 : ℝ) 1

abbrev Rect (k : ℕ) (S : Type u) : Type u :=
  { c : S → Fin k → ℝ × ℝ //
    (∀ s i, 0 < (c s i).1 ∧ -1 ≤ (c s i).2 - (c s i).1 ∧ (c s i).2 + (c s i).1 ≤ 1) ∧
    Function.Injective (fun q : Cube k × S ↦
      fun i : Fin k ↦ (c q.2 i).1 * (q.1 i).1 + (c q.2 i).2) }

abbrev fiber {M N : FinitePointed.{u}} (α : M ⟶ N) (j : ULift.{u} (Fin N.arity)) : Type u :=
  { i : ULift.{u} (Fin M.arity) // α.toFun (some i) = some j }

abbrev HomType (k : ℕ) (M N : FinitePointed.{u}) : Type u :=
  Σ α : M ⟶ N, ∀ j : ULift.{u} (Fin N.arity), Rect k (fiber α j)

theorem homType_ext {k : ℕ} {M N : FinitePointed.{u}} {α β : M ⟶ N}
    {F : ∀ j, Rect k (fiber α j)} {G : ∀ j, Rect k (fiber β j)}
    (hα : α = β)
    (hF : ∀ (j : ULift.{u} (Fin N.arity)) (x : fiber β j) (d : Fin k),
      (F j).1 ⟨x.1, hα.symm ▸ x.2⟩ d = (G j).1 x d) :
    (⟨α, F⟩ : HomType k M N) = ⟨β, G⟩ := by
  subst hα
  congr 1
  funext j
  apply Subtype.ext
  funext x
  funext d
  exact hF j x d

def HomSpace (k : ℕ) (M N : FinitePointed.{u}) : CompactlyGeneratedWeakHausdorff.{u} :=
  ⟨CompactlyGenerated.of (HomType k M N), isWeakHausdorff_of_t2 (HomType k M N)⟩

def mid {L M N : FinitePointed.{u}} (α : L ⟶ M) (β : M ⟶ N)
    {c : ULift.{u} (Fin N.arity)} (a : fiber (α ≫ β) c) :
    Σ b : fiber β c, fiber α b.1 :=
  match h : α.toFun (some a.1) with
  | none => False.elim (by
      have ha : β.toFun (α.toFun (some a.1)) = some c := a.2
      rw [h, β.map_point] at ha
      cases ha)
  | some b => ⟨⟨b, by
      have ha : β.toFun (α.toFun (some a.1)) = some c := a.2
      rwa [h] at ha⟩, ⟨a.1, h⟩⟩

def idRect (k : ℕ) (M : FinitePointed.{u}) : HomType k M M :=
  ⟨𝟙 M, fun j ↦ ⟨fun _ _ ↦ (1, 0), by
    refine ⟨fun _ _ ↦ by norm_num, fun q₁ q₂ h ↦ ?_⟩
    apply Prod.ext
    · funext i
      apply Subtype.ext
      have hi := congrFun h i
      linarith
    · apply Subtype.ext
      exact Option.some.inj (q₁.2.2.trans q₂.2.2.symm)⟩⟩

def compRect (k : ℕ) {L M N : FinitePointed.{u}}
    (p : HomType k L M × HomType k M N) : HomType k L N :=
  ⟨p.1.1 ≫ p.2.1, fun c ↦
    ⟨fun a i ↦
      let m := mid p.1.1 p.2.1 a
      let fc := (p.1.2 m.1.1).1 m.2 i
      let gc := (p.2.2 c).1 m.1 i
      (gc.1 * fc.1, gc.1 * fc.2 + gc.2),
    by
      refine ⟨fun a i ↦ ?_, fun q₁ q₂ h ↦ ?_⟩
      · let m := mid p.1.1 p.2.1 a
        have hf := (p.1.2 m.1.1).2.1 m.2 i
        have hg := (p.2.2 c).2.1 m.1 i
        refine ⟨mul_pos hg.1 hf.1, ?_, ?_⟩ <;> nlinarith
      · let m₁ := mid p.1.1 p.2.1 q₁.2
        let m₂ := mid p.1.1 p.2.1 q₂.2
        let x₁ : Cube k := fun i ↦
          ⟨((p.1.2 m₁.1.1).1 m₁.2 i).1 * (q₁.1 i).1 + ((p.1.2 m₁.1.1).1 m₁.2 i).2, by
            have hf := (p.1.2 m₁.1.1).2.1 m₁.2 i
            have ⟨hx₁, hx₂⟩ := (q₁.1 i).2
            constructor <;> nlinarith⟩
        let x₂ : Cube k := fun i ↦
          ⟨((p.1.2 m₂.1.1).1 m₂.2 i).1 * (q₂.1 i).1 + ((p.1.2 m₂.1.1).1 m₂.2 i).2, by
            have hf := (p.1.2 m₂.1.1).2.1 m₂.2 i
            have ⟨hx₁, hx₂⟩ := (q₂.1 i).2
            constructor <;> nlinarith⟩
        have hg : (x₁, m₁.1) = (x₂, m₂.1) := (p.2.2 c).2.2 (by
          funext i
          have hi := congrFun h i
          dsimp only [x₁, x₂]
          linarith)
        have hx : x₁ = x₂ := congrArg Prod.fst hg
        have hm1 : m₁.1 = m₂.1 := congrArg Prod.snd hg
        have haux : ∀ {b₁ b₂ : fiber p.2.1 c} (hb : b₁ = b₂)
            (y₁ : fiber p.1.1 b₁.1) (y₂ : fiber p.1.1 b₂.1),
            (fun i : Fin k ↦ ((p.1.2 b₁.1).1 y₁ i).1 * (q₁.1 i).1 + ((p.1.2 b₁.1).1 y₁ i).2) =
            (fun i : Fin k ↦ ((p.1.2 b₂.1).1 y₂ i).1 * (q₂.1 i).1 + ((p.1.2 b₂.1).1 y₂ i).2) →
            q₁.1 = q₂.1 ∧ y₁.1 = y₂.1 := by
          intro b₁ b₂ hb y₁ y₂ hxy
          subst hb
          have hp' : (q₁.1, y₁) = (q₂.1, y₂) := (p.1.2 b₁.1).2.2 hxy
          exact ⟨congrArg (Prod.fst : Cube k × fiber p.1.1 b₁.1 → Cube k) hp',
            congrArg (fun z : fiber p.1.1 b₁.1 ↦ z.1)
              (congrArg (Prod.snd : Cube k × fiber p.1.1 b₁.1 → fiber p.1.1 b₁.1) hp')⟩
        have hxy : (fun i : Fin k ↦
            ((p.1.2 m₁.1.1).1 m₁.2 i).1 * (q₁.1 i).1 + ((p.1.2 m₁.1.1).1 m₁.2 i).2) =
            (fun i : Fin k ↦
            ((p.1.2 m₂.1.1).1 m₂.2 i).1 * (q₂.1 i).1 + ((p.1.2 m₂.1.1).1 m₂.2 i).2) := by
          funext i
          exact congrArg (fun y : Cube k ↦ (y i).1) hx
        obtain ⟨hq1, hq2⟩ := haux hm1 m₁.2 m₂.2 hxy
        apply Prod.ext
        · exact hq1
        · apply Subtype.ext
          have hm1a : m₁.2.1 = q₁.2.1 := by
            dsimp only [m₁, mid]
            split
            · rename_i hnone
              have ha : p.2.1.toFun (p.1.1.toFun (some q₁.2.1)) = some c := q₁.2.2
              rw [hnone, p.2.1.map_point] at ha; cases ha
            · rfl
          have hm2a : m₂.2.1 = q₂.2.1 := by
            dsimp only [m₂, mid]
            split
            · rename_i hnone
              have ha : p.2.1.toFun (p.1.1.toFun (some q₂.2.1)) = some c := q₂.2.2
              rw [hnone, p.2.1.map_point] at ha; cases ha
            · rfl
          exact hm1a.symm.trans (hq2.trans hm2a)⟩⟩

theorem compCont (k : ℕ) (L M N : FinitePointed.{u}) :
    Continuous (compRect k (L := L) (M := M) (N := N)) := by
  have h1 : Continuous (fun s : Σ α : L ⟶ M, (∀ j, Rect k (fiber α j)) × HomType k M N ↦
      compRect k (⟨s.1, s.2.1⟩, s.2.2)) := by
    refine continuous_sigma fun α ↦ ?_
    have h2 : Continuous (fun t : Σ β : M ⟶ N,
        (∀ c, Rect k (fiber β c)) × (∀ j, Rect k (fiber α j)) ↦
        compRect k (⟨α, t.2.2⟩, ⟨t.1, t.2.1⟩)) := by
      refine continuous_sigma fun β ↦ ?_
      dsimp only [compRect]
      refine continuous_sigmaMk.comp ?_
      refine continuous_pi fun c ↦ Continuous.subtype_mk ?_ _
      refine continuous_pi fun a ↦ continuous_pi fun i ↦ ?_
      let m := mid α β a
      have hf₁ : Continuous (fun q : (∀ c, Rect k (fiber β c)) × (∀ j, Rect k (fiber α j)) ↦
          ((q.2 m.1.1).1 m.2 i).1) :=
        continuous_fst.comp (((continuous_apply i).comp ((continuous_apply m.2).comp
          (continuous_subtype_val.comp ((continuous_apply m.1.1).comp continuous_snd)))))
      have hf₂ : Continuous (fun q : (∀ c, Rect k (fiber β c)) × (∀ j, Rect k (fiber α j)) ↦
          ((q.2 m.1.1).1 m.2 i).2) :=
        continuous_snd.comp (((continuous_apply i).comp ((continuous_apply m.2).comp
          (continuous_subtype_val.comp ((continuous_apply m.1.1).comp continuous_snd)))))
      have hg₁ : Continuous (fun q : (∀ c, Rect k (fiber β c)) × (∀ j, Rect k (fiber α j)) ↦
          ((q.1 c).1 m.1 i).1) :=
        continuous_fst.comp (((continuous_apply i).comp ((continuous_apply m.1).comp
          (continuous_subtype_val.comp ((continuous_apply c).comp continuous_fst)))))
      have hg₂ : Continuous (fun q : (∀ c, Rect k (fiber β c)) × (∀ j, Rect k (fiber α j)) ↦
          ((q.1 c).1 m.1 i).2) :=
        continuous_snd.comp (((continuous_apply i).comp ((continuous_apply m.1).comp
          (continuous_subtype_val.comp ((continuous_apply c).comp continuous_fst)))))
      exact (hg₁.mul hf₁).prodMk ((hg₁.mul hf₂).add hg₂)
    exact h2.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)
  exact h1.comp Homeomorph.sigmaProdDistrib.continuous

def idHom (k : ℕ) (M : FinitePointed.{u}) :
    𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ HomSpace k M M :=
  cgHom (X := 𝟙_ CompactlyGeneratedWeakHausdorff.{u}) (Y := HomSpace k M M)
    (ContinuousMap.const _ (idRect k M))

def compHom (k : ℕ) (L M N : FinitePointed.{u}) :
    HomSpace k L M ⊗ HomSpace k M N ⟶ HomSpace k L N :=
  cgHom (X := HomSpace k L M ⊗ HomSpace k M N) (Y := HomSpace k L N)
    ⟨compRect k, continuous_le_dom (compactGeneration_refines _) (compCont k L M N)⟩

theorem compRect_id_left (k : ℕ) {M N : FinitePointed.{u}} (f : HomType k M N) :
    compRect k (idRect k M, f) = f := by
  refine Sigma.ext (Category.id_comp f.1) (heq_of_eq ?_)
  funext c; apply Subtype.ext; funext a; funext i
  have hmid : (mid (𝟙 M) f.1 a).1 = a := rfl
  apply Prod.ext <;> dsimp [compRect, idRect] <;> rw [hmid] <;> ring

theorem compRect_id_right (k : ℕ) {M N : FinitePointed.{u}} (f : HomType k M N) :
    compRect k (f, idRect k N) = f := by
  refine Sigma.ext (Category.comp_id f.1) (heq_of_eq ?_)
  funext c; apply Subtype.ext; funext a; funext i
  have hmid : mid f.1 (𝟙 N) a = ⟨⟨c, rfl⟩, ⟨a.1, a.2⟩⟩ := by
    dsimp [mid]
    split
    · rename_i h; cases h.symm.trans a.2
    · rename_i b h
      have hb : b = c := Option.some.inj (h.symm.trans a.2)
      subst hb; rfl
  apply Prod.ext <;> dsimp [compRect, idRect] <;> rw [hmid] <;> dsimp only <;>
    (first | rw [one_mul, add_zero] | rw [one_mul]) <;> rfl

theorem mid_eq {A B C : FinitePointed.{u}} (α : A ⟶ B) (β : B ⟶ C)
    {z : ULift.{u} (Fin C.arity)} (x : fiber (α ≫ β) z) (y : ULift.{u} (Fin B.arity))
    (hy : α.toFun (some x.1) = some y) :
    mid α β x = ⟨⟨y, by have hx : β.toFun (α.toFun (some x.1)) = some z := x.2
                        rwa [hy] at hx⟩, ⟨x.1, hy⟩⟩ := by
  dsimp [mid]
  split
  · rename_i hnone; rw [hy] at hnone; cases hnone
  · rename_i y' hy'
    have hyeq : y' = y := Option.some.inj (hy'.symm.trans hy)
    subst hyeq; rfl

theorem compRect_assoc (k : ℕ) {K L M N : FinitePointed.{u}}
    (f : HomType k K L) (g : HomType k L M) (h : HomType k M N) :
    compRect k (compRect k (f, g), h) = compRect k (f, compRect k (g, h)) := by
  refine Sigma.ext (Category.assoc f.1 g.1 h.1) (heq_of_eq ?_)
  funext d; apply Subtype.ext; funext a; funext i
  dsimp [compRect]
  cases hf : f.1.toFun (some a.1) with
  | none =>
    have ha : h.1.toFun (g.1.toFun (f.1.toFun (some a.1))) = some d := a.2
    rw [hf, g.1.map_point, h.1.map_point] at ha; cases ha
  | some b =>
    cases hg : g.1.toFun (some b) with
    | none =>
      have ha : h.1.toFun (g.1.toFun (f.1.toFun (some a.1))) = some d := a.2
      rw [hf, hg, h.1.map_point] at ha; cases ha
    | some c =>
      have hfg : (f.1 ≫ g.1).toFun (some a.1) = some c := by
        change g.1.toFun (f.1.toFun (some a.1)) = some c; rw [hf, hg]
      rw [mid_eq (f.1 ≫ g.1) h.1 a c hfg, mid_eq f.1 g.1 _ b hf,
        mid_eq f.1 (g.1 ≫ h.1) a b hf, mid_eq g.1 h.1 _ c hg]
      apply Prod.ext <;> ring

def tE (k : ℕ) : TopologicalCategory.{u, u} where
  Obj := FinitePointed.{u}
  enrichment :=
    { Hom := HomSpace k
      id := idHom k
      comp := compHom k
      id_comp := fun M N ↦ by
        apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro f
        change compRect k (ConcreteCategory.hom ((λ_ (HomSpace k M N)).inv ≫
          idHom k M ▷ HomSpace k M N).hom f) = f
        have hp : ConcreteCategory.hom ((λ_ (HomSpace k M N)).inv ≫
            idHom k M ▷ HomSpace k M N).hom f = (idRect k M, f) := by
          change (ConcreteCategory.hom (((λ_ _).inv ≫ idHom k M ▷ _) ≫ fst _ _).hom f,
            ConcreteCategory.hom (((λ_ _).inv ≫ idHom k M ▷ _) ≫ snd _ _).hom f) = _
          apply Prod.ext <;> dsimp only
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
              CartesianMonoidalCategory.leftUnitor_inv_fst_assoc]; rfl
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
              CartesianMonoidalCategory.leftUnitor_inv_snd]; rfl
        rw [hp]; exact compRect_id_left k f
      comp_id := fun M N ↦ by
        apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro f
        change compRect k (ConcreteCategory.hom ((ρ_ (HomSpace k M N)).inv ≫
          HomSpace k M N ◁ idHom k N).hom f) = f
        have hp : ConcreteCategory.hom ((ρ_ (HomSpace k M N)).inv ≫
            HomSpace k M N ◁ idHom k N).hom f = (f, idRect k N) := by
          change (ConcreteCategory.hom (((ρ_ _).inv ≫ _ ◁ idHom k N) ≫ fst _ _).hom f,
            ConcreteCategory.hom (((ρ_ _).inv ≫ _ ◁ idHom k N) ≫ snd _ _).hom f) = _
          apply Prod.ext <;> dsimp only
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
              CartesianMonoidalCategory.rightUnitor_inv_fst]; rfl
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
              CartesianMonoidalCategory.rightUnitor_inv_snd_assoc]; rfl
        rw [hp]; exact compRect_id_right k f
      assoc := fun K L M N ↦ by
        apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro x
        let f : HomType k K L := x.1
        let g : HomType k L M := x.2.1
        let h : HomType k M N := x.2.2
        change compRect k (ConcreteCategory.hom ((α_ (HomSpace k K L) (HomSpace k L M)
            (HomSpace k M N)).inv ≫ compHom k K L M ▷ HomSpace k M N).hom x) =
          compRect k (ConcreteCategory.hom (HomSpace k K L ◁ compHom k L M N).hom x)
        have hL : ConcreteCategory.hom ((α_ (HomSpace k K L) (HomSpace k L M)
            (HomSpace k M N)).inv ≫ compHom k K L M ▷ HomSpace k M N).hom x =
            (compRect k (f, g), h) := by
          change (ConcreteCategory.hom (((α_ _ _ _).inv ≫ compHom k K L M ▷ _) ≫ fst _ _).hom x,
            ConcreteCategory.hom (((α_ _ _ _).inv ≫ compHom k K L M ▷ _) ≫ snd _ _).hom x) = _
          apply Prod.ext <;> dsimp only
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
            change compRect k (ConcreteCategory.hom
              (((α_ (HomSpace k K L) (HomSpace k L M) (HomSpace k M N)).inv ≫
                fst _ _) ≫ fst _ _).hom x,
              ConcreteCategory.hom
              (((α_ (HomSpace k K L) (HomSpace k L M) (HomSpace k M N)).inv ≫
                fst _ _) ≫ snd _ _).hom x) = compRect k (f, g)
            congr 1; apply Prod.ext <;> dsimp only
            · rw [Category.assoc, CartesianMonoidalCategory.associator_inv_fst_fst]; rfl
            · rw [Category.assoc, CartesianMonoidalCategory.associator_inv_fst_snd]; rfl
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
              CartesianMonoidalCategory.associator_inv_snd]; rfl
        have hR : ConcreteCategory.hom (HomSpace k K L ◁ compHom k L M N).hom x =
            (f, compRect k (g, h)) := by
          change (ConcreteCategory.hom ((_ ◁ compHom k L M N) ≫ fst _ _).hom x,
            ConcreteCategory.hom ((_ ◁ compHom k L M N) ≫ snd _ _).hom x) = _
          apply Prod.ext
          · rw [CartesianMonoidalCategory.whiskerLeft_fst]; rfl
          · rw [CartesianMonoidalCategory.whiskerLeft_snd]; rfl
        rw [hL, hR]; exact compRect_assoc k f g h }

def tForget (k : ℕ) : tE.{u} k ⟶ discreteTopologicalCategory FinitePointed.{u} :=
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tE k) := (tE k).enrichment
  { obj := fun M : FinitePointed.{u} ↦ M
    map := fun (M N : FinitePointed.{u}) ↦ cgHom (X := HomSpace k M N)
      (Y := TopologicalCategory.discreteSpace (M ⟶ N))
      ⟨Sigma.fst, continuous_sigma fun _ ↦ continuous_const⟩
    map_id := fun _ ↦ by
      apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro _; rfl
    map_comp := fun (L M N : FinitePointed.{u}) ↦ by
      apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro x
      let f : HomType k L M := x.1
      let g : HomType k M N := x.2
      let m₁ := cgHom (X := HomSpace k L M) (Y := TopologicalCategory.discreteSpace (L ⟶ M))
        ⟨Sigma.fst, continuous_sigma fun _ ↦ continuous_const⟩
      let m₂ := cgHom (X := HomSpace k M N) (Y := TopologicalCategory.discreteSpace (M ⟶ N))
        ⟨Sigma.fst, continuous_sigma fun _ ↦ continuous_const⟩
      have hp : ConcreteCategory.hom (m₁ ⊗ₘ m₂).hom x = (f.1, g.1) := by
        change (ConcreteCategory.hom ((m₁ ⊗ₘ m₂) ≫ fst _ _).hom x,
          ConcreteCategory.hom ((m₁ ⊗ₘ m₂) ≫ snd _ _).hom x) = (f.1, g.1)
        apply Prod.ext <;> dsimp only
        · rw [CartesianMonoidalCategory.tensorHom_fst]; rfl
        · rw [CartesianMonoidalCategory.tensorHom_snd]; rfl
      exact (congrArg (ConcreteCategory.hom
        (eComp CompactlyGeneratedWeakHausdorff.{u}
          (C := discreteTopologicalCategory FinitePointed.{u}) L M N).hom) hp).symm }

def E (k : ℕ) : SSet.{u} := topologicalNerve (tE.{u} k)

def proj (k : ℕ) : E.{u} k ⟶ FinitePointed.nerve.{u} :=
  topologicalNerveMap (tForget.{u} k) ≫ (discreteTopologicalNerveIso FinitePointed.{u}).inv

def pair {m n : ℕ} (i : ULift.{u} (Fin m)) (j : ULift.{u} (Fin n)) :
    ULift.{u} (Fin (m * n)) := ⟨finProdFinEquiv (i.down, j.down)⟩

def smashMap {M N M' N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N') :
    FinitePointed.obj.{u} (M.arity * N.arity) ⟶ FinitePointed.obj.{u} (M'.arity * N'.arity) :=
  ⟨fun x ↦ match x with
    | none => none
    | some p =>
      let ij := finProdFinEquiv.symm p.down
      (f.toFun (some ⟨ij.1⟩)).bind fun a ↦ (g.toFun (some ⟨ij.2⟩)).map (pair a), rfl⟩

def smashFin : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u} where
  obj p := FinitePointed.obj (p.1.arity * p.2.arity)
  map fg := smashMap fg.1 fg.2
  map_id p := by
    apply Pointed.Hom.ext; funext x
    cases x with
    | none => rfl
    | some q =>
      change some (pair ⟨(finProdFinEquiv.symm q.down).1⟩ ⟨(finProdFinEquiv.symm q.down).2⟩) = some q
      congr 1; apply ULift.ext; exact finProdFinEquiv.apply_symm_apply q.down
  map_comp {p q r} fg fg' := by
    apply Pointed.Hom.ext; funext x
    cases x with
    | none => rfl
    | some s =>
      change ((fg.1 ≫ fg'.1).toFun (some ⟨(finProdFinEquiv.symm s.down).1⟩)).bind (fun a' ↦
        ((fg.2 ≫ fg'.2).toFun (some ⟨(finProdFinEquiv.symm s.down).2⟩)).map (pair a')) =
        (smashMap fg'.1 fg'.2).toFun ((smashMap fg.1 fg.2).toFun (some s))
      dsimp only [smashMap]
      cases hf : fg.1.toFun (some ⟨(finProdFinEquiv.symm s.down).1⟩) with
      | none =>
        have h1 : (fg.1 ≫ fg'.1).toFun (some ⟨(finProdFinEquiv.symm s.down).1⟩) = none := by
          change fg'.1.toFun (fg.1.toFun _) = none; rw [hf]; exact fg'.1.map_point
        rw [h1]; rfl
      | some a =>
        cases hg : fg.2.toFun (some ⟨(finProdFinEquiv.symm s.down).2⟩) with
        | none =>
          have h2 : (fg.2 ≫ fg'.2).toFun (some ⟨(finProdFinEquiv.symm s.down).2⟩) = none := by
            change fg'.2.toFun (fg.2.toFun _) = none; rw [hg]; exact fg'.2.map_point
          rw [h2]
          cases (fg.1 ≫ fg'.1).toFun (some ⟨(finProdFinEquiv.symm s.down).1⟩) <;> rfl
        | some b =>
          change (fg'.1.toFun (fg.1.toFun (some ⟨(finProdFinEquiv.symm s.down).1⟩))).bind
            (fun a' ↦ (fg'.2.toFun (fg.2.toFun (some ⟨(finProdFinEquiv.symm s.down).2⟩))).map (pair a')) =
            (fg'.1.toFun (some ⟨(finProdFinEquiv.symm (finProdFinEquiv (a.down, b.down))).1⟩)).bind
              fun a' ↦ (fg'.2.toFun (some ⟨(finProdFinEquiv.symm (finProdFinEquiv (a.down, b.down))).2⟩)).map (pair a')
          rw [hf, hg, Equiv.symm_apply_apply]

def prodHomComp (k k' : ℕ) (p q r : FinitePointed.{u} × FinitePointed.{u}) :
    (HomSpace k p.1 q.1 ⊗ HomSpace k' p.2 q.2) ⊗ (HomSpace k q.1 r.1 ⊗ HomSpace k' q.2 r.2) ⟶
      HomSpace k p.1 r.1 ⊗ HomSpace k' p.2 r.2 :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ compHom k p.1 q.1 r.1)
    (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ compHom k' p.2 q.2 r.2)

def tEProd (k k' : ℕ) : TopologicalCategory.{u, u} where
  Obj := FinitePointed.{u} × FinitePointed.{u}
  enrichment :=
    { Hom := fun p q ↦ HomSpace k p.1 q.1 ⊗ HomSpace k' p.2 q.2
      id := fun p ↦ lift (idHom k p.1) (idHom k' p.2)
      comp := prodHomComp k k'
      id_comp := fun p q ↦ by
        apply CartesianMonoidalCategory.hom_ext <;> dsimp only [prodHomComp]
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
          have h1 : (λ_ (HomSpace k p.1 q.1 ⊗ HomSpace k' p.2 q.2)).inv ≫
              lift (idHom k p.1) (idHom k' p.2) ▷ _ ≫
              lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) =
              fst _ _ ≫ (λ_ (HomSpace k p.1 q.1)).inv ≫ idHom k p.1 ▷ HomSpace k p.1 q.1 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [← Category.assoc (lift (idHom k p.1) (idHom k' p.2) ▷ _),
            ← Category.assoc (λ_ _).inv, h1, Category.assoc, Category.assoc]
          exact congrArg (fst _ _ ≫ ·) ((tE k).enrichment.id_comp p.1 q.1)
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
          have h2 : (λ_ (HomSpace k p.1 q.1 ⊗ HomSpace k' p.2 q.2)).inv ≫
              lift (idHom k p.1) (idHom k' p.2) ▷ _ ≫
              lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) =
              snd _ _ ≫ (λ_ (HomSpace k' p.2 q.2)).inv ≫ idHom k' p.2 ▷ HomSpace k' p.2 q.2 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [← Category.assoc (lift (idHom k p.1) (idHom k' p.2) ▷ _),
            ← Category.assoc (λ_ _).inv, h2, Category.assoc, Category.assoc]
          exact congrArg (snd _ _ ≫ ·) ((tE k').enrichment.id_comp p.2 q.2)
      comp_id := fun p q ↦ by
        apply CartesianMonoidalCategory.hom_ext <;> dsimp only [prodHomComp]
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
          have h1 : (ρ_ (HomSpace k p.1 q.1 ⊗ HomSpace k' p.2 q.2)).inv ≫
              _ ◁ lift (idHom k q.1) (idHom k' q.2) ≫
              lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) =
              fst _ _ ≫ (ρ_ (HomSpace k p.1 q.1)).inv ≫ HomSpace k p.1 q.1 ◁ idHom k q.1 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [← Category.assoc (_ ◁ lift (idHom k q.1) (idHom k' q.2)),
            ← Category.assoc (ρ_ _).inv, h1, Category.assoc, Category.assoc]
          exact congrArg (fst _ _ ≫ ·) ((tE k).enrichment.comp_id p.1 q.1)
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
          have h2 : (ρ_ (HomSpace k p.1 q.1 ⊗ HomSpace k' p.2 q.2)).inv ≫
              _ ◁ lift (idHom k q.1) (idHom k' q.2) ≫
              lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) =
              snd _ _ ≫ (ρ_ (HomSpace k' p.2 q.2)).inv ≫ HomSpace k' p.2 q.2 ◁ idHom k' q.2 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [← Category.assoc (_ ◁ lift (idHom k q.1) (idHom k' q.2)),
            ← Category.assoc (ρ_ _).inv, h2, Category.assoc, Category.assoc]
          exact congrArg (snd _ _ ≫ ·) ((tE k').enrichment.comp_id p.2 q.2)
      assoc := fun p q r s ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · have hL : (α_ (HomSpace k p.1 q.1 ⊗ HomSpace k' p.2 q.2)
              (HomSpace k q.1 r.1 ⊗ HomSpace k' q.2 r.2)
              (HomSpace k r.1 s.1 ⊗ HomSpace k' r.2 s.2)).inv ≫
              prodHomComp k k' p q r ▷ (HomSpace k r.1 s.1 ⊗ HomSpace k' r.2 s.2) ≫
              lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) =
              (fst _ _ ⊗ₘ (fst _ _ ⊗ₘ fst _ _)) ≫
                (α_ (HomSpace k p.1 q.1) (HomSpace k q.1 r.1) (HomSpace k r.1 s.1)).inv ≫
                compHom k p.1 q.1 r.1 ▷ HomSpace k r.1 s.1 := by
            apply CartesianMonoidalCategory.hom_ext
            · dsimp only [prodHomComp]
              simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
                CartesianMonoidalCategory.whiskerRight_fst_assoc,
                CartesianMonoidalCategory.whiskerRight_fst]
              simp only [← Category.assoc]
              refine congrArg (· ≫ compHom k p.1 q.1 r.1) ?_
              apply CartesianMonoidalCategory.hom_ext <;> simp
            · simp
          have hR : (HomSpace k p.1 q.1 ⊗ HomSpace k' p.2 q.2) ◁ prodHomComp k k' q r s ≫
              lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) =
              (fst _ _ ⊗ₘ (fst _ _ ⊗ₘ fst _ _)) ≫
                HomSpace k p.1 q.1 ◁ compHom k q.1 r.1 s.1 := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · dsimp only [prodHomComp]
              simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
                CartesianMonoidalCategory.whiskerLeft_snd_assoc,
                CartesianMonoidalCategory.whiskerLeft_snd,
                CartesianMonoidalCategory.lift_fst]
              simp only [← Category.assoc]
              refine congrArg (· ≫ compHom k q.1 r.1 s.1) ?_
              apply CartesianMonoidalCategory.hom_ext <;> simp
          change (α_ _ _ _).inv ≫ prodHomComp k k' p q r ▷ _ ≫ prodHomComp k k' p r s ≫ fst _ _ =
            _ ◁ prodHomComp k k' q r s ≫ prodHomComp k k' p q s ≫ fst _ _
          have hpf : prodHomComp k k' p r s ≫ fst _ _ =
              lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ compHom k p.1 r.1 s.1 :=
            CartesianMonoidalCategory.lift_fst _ _
          have hpf2 : prodHomComp k k' p q s ≫ fst _ _ =
              lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ compHom k p.1 q.1 s.1 :=
            CartesianMonoidalCategory.lift_fst _ _
          rw [hpf, hpf2, ← Category.assoc (prodHomComp k k' p q r ▷ _),
            ← Category.assoc (α_ _ _ _).inv, hL,
            ← Category.assoc (_ ◁ prodHomComp k k' q r s), hR,
            Category.assoc, Category.assoc, Category.assoc]
          exact congrArg ((fst _ _ ⊗ₘ (fst _ _ ⊗ₘ fst _ _)) ≫ ·)
            ((tE k).enrichment.assoc p.1 q.1 r.1 s.1)
        · have hL : (α_ (HomSpace k p.1 q.1 ⊗ HomSpace k' p.2 q.2)
              (HomSpace k q.1 r.1 ⊗ HomSpace k' q.2 r.2)
              (HomSpace k r.1 s.1 ⊗ HomSpace k' r.2 s.2)).inv ≫
              prodHomComp k k' p q r ▷ (HomSpace k r.1 s.1 ⊗ HomSpace k' r.2 s.2) ≫
              lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) =
              (snd _ _ ⊗ₘ (snd _ _ ⊗ₘ snd _ _)) ≫
                (α_ (HomSpace k' p.2 q.2) (HomSpace k' q.2 r.2) (HomSpace k' r.2 s.2)).inv ≫
                compHom k' p.2 q.2 r.2 ▷ HomSpace k' r.2 s.2 := by
            apply CartesianMonoidalCategory.hom_ext
            · dsimp only [prodHomComp]
              simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
                CartesianMonoidalCategory.whiskerRight_fst_assoc,
                CartesianMonoidalCategory.whiskerRight_fst,
                CartesianMonoidalCategory.lift_snd]
              simp only [← Category.assoc]
              refine congrArg (· ≫ compHom k' p.2 q.2 r.2) ?_
              apply CartesianMonoidalCategory.hom_ext <;> simp
            · simp
          have hR : (HomSpace k p.1 q.1 ⊗ HomSpace k' p.2 q.2) ◁ prodHomComp k k' q r s ≫
              lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) =
              (snd _ _ ⊗ₘ (snd _ _ ⊗ₘ snd _ _)) ≫
                HomSpace k' p.2 q.2 ◁ compHom k' q.2 r.2 s.2 := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · dsimp only [prodHomComp]
              simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
                CartesianMonoidalCategory.whiskerLeft_snd_assoc,
                CartesianMonoidalCategory.whiskerLeft_snd]
              simp only [← Category.assoc]
              refine congrArg (· ≫ compHom k' q.2 r.2 s.2) ?_
              apply CartesianMonoidalCategory.hom_ext <;> simp
          change (α_ _ _ _).inv ≫ prodHomComp k k' p q r ▷ _ ≫ prodHomComp k k' p r s ≫ snd _ _ =
            _ ◁ prodHomComp k k' q r s ≫ prodHomComp k k' p q s ≫ snd _ _
          have hpf : prodHomComp k k' p r s ≫ snd _ _ =
              lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ compHom k' p.2 r.2 s.2 :=
            CartesianMonoidalCategory.lift_snd _ _
          have hpf2 : prodHomComp k k' p q s ≫ snd _ _ =
              lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ compHom k' p.2 q.2 s.2 :=
            CartesianMonoidalCategory.lift_snd _ _
          rw [hpf, hpf2, ← Category.assoc (prodHomComp k k' p q r ▷ _),
            ← Category.assoc (α_ _ _ _).inv, hL,
            ← Category.assoc (_ ◁ prodHomComp k k' q r s), hR,
            Category.assoc, Category.assoc, Category.assoc]
          exact congrArg ((snd _ _ ⊗ₘ (snd _ _ ⊗ₘ snd _ _)) ≫ ·)
            ((tE k').enrichment.assoc p.2 q.2 r.2 s.2) }

def tProj₁ (k k' : ℕ) : tEProd.{u} k k' ⟶ tE.{u} k :=
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tEProd k k') := (tEProd k k').enrichment
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tE k) := (tE k).enrichment
  { obj := fun p : FinitePointed.{u} × FinitePointed.{u} ↦ p.1
    map := fun (p q : FinitePointed.{u} × FinitePointed.{u}) ↦
      fst (HomSpace k p.1 q.1) (HomSpace k' p.2 q.2)
    map_id := fun p ↦ by
      change lift (idHom k p.1) (idHom k' p.2) ≫ fst _ _ = idHom k p.1
      exact CartesianMonoidalCategory.lift_fst _ _
    map_comp := fun p q r ↦ by
      change prodHomComp k k' p q r ≫ fst _ _ = (fst _ _ ⊗ₘ fst _ _) ≫ compHom k p.1 q.1 r.1
      dsimp only [prodHomComp]
      rw [CartesianMonoidalCategory.lift_fst]
      rfl }

def tProj₂ (k k' : ℕ) : tEProd.{u} k k' ⟶ tE.{u} k' :=
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tEProd k k') := (tEProd k k').enrichment
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tE k') := (tE k').enrichment
  { obj := fun p : FinitePointed.{u} × FinitePointed.{u} ↦ p.2
    map := fun (p q : FinitePointed.{u} × FinitePointed.{u}) ↦
      snd (HomSpace k p.1 q.1) (HomSpace k' p.2 q.2)
    map_id := fun p ↦ by
      change lift (idHom k p.1) (idHom k' p.2) ≫ snd _ _ = idHom k' p.2
      exact CartesianMonoidalCategory.lift_snd _ _
    map_comp := fun p q r ↦ by
      change prodHomComp k k' p q r ≫ snd _ _ = (snd _ _ ⊗ₘ snd _ _) ≫ compHom k' p.2 q.2 r.2
      dsimp only [prodHomComp]
      rw [CartesianMonoidalCategory.lift_snd]
      rfl }

def splitFiber {M N M' N' : FinitePointed.{u}} (α : M ⟶ M') (β : N ⟶ N')
    (c : ULift.{u} (Fin (M'.arity * N'.arity))) (a : fiber (smashMap α β) c) :
    fiber α ⟨(finProdFinEquiv.symm c.down).1⟩ × fiber β ⟨(finProdFinEquiv.symm c.down).2⟩ :=
  let ij := finProdFinEquiv.symm a.1.down
  have ha : ((α.toFun (some ⟨ij.1⟩)).bind fun x ↦
      (β.toFun (some ⟨ij.2⟩)).map (pair x)) = some c := a.2
  match hα : α.toFun (some ⟨ij.1⟩), hβ : β.toFun (some ⟨ij.2⟩) with
  | none, _ => False.elim (by rw [hα] at ha; cases ha)
  | some _, none => False.elim (by rw [hα, hβ] at ha; cases ha)
  | some x, some y =>
    have hxy : pair x y = c := by rw [hα, hβ] at ha; exact Option.some.inj ha
    have h1 : x = ⟨(finProdFinEquiv.symm c.down).1⟩ := by
      apply ULift.ext
      simpa [pair] using congrArg (fun z : ULift.{u} (Fin (M'.arity * N'.arity)) ↦
        (finProdFinEquiv.symm z.down).1) hxy
    have h2 : y = ⟨(finProdFinEquiv.symm c.down).2⟩ := by
      apply ULift.ext
      simpa [pair] using congrArg (fun z : ULift.{u} (Fin (M'.arity * N'.arity)) ↦
        (finProdFinEquiv.symm z.down).2) hxy
    (⟨⟨ij.1⟩, hα.trans (congrArg some h1)⟩, ⟨⟨ij.2⟩, hβ.trans (congrArg some h2)⟩)

theorem splitFiber_fst_val {M N M' N' : FinitePointed.{u}} (α : M ⟶ M') (β : N ⟶ N')
    (c : ULift.{u} (Fin (M'.arity * N'.arity))) (a : fiber (smashMap α β) c) :
    (splitFiber α β c a).1.1.down = (finProdFinEquiv.symm a.1.down).1 := by
  dsimp only [splitFiber]
  split
  · contradiction
  · contradiction
  · rfl

theorem splitFiber_snd_val {M N M' N' : FinitePointed.{u}} (α : M ⟶ M') (β : N ⟶ N')
    (c : ULift.{u} (Fin (M'.arity * N'.arity))) (a : fiber (smashMap α β) c) :
    (splitFiber α β c a).2.1.down = (finProdFinEquiv.symm a.1.down).2 := by
  dsimp only [splitFiber]
  split
  · contradiction
  · contradiction
  · rfl

def rhoRect (k k' : ℕ) {M N M' N' : FinitePointed.{u}}
    (p : HomType k M M' × HomType k' N N') :
    HomType (k + k') (FinitePointed.obj (M.arity * N.arity))
      (FinitePointed.obj (M'.arity * N'.arity)) :=
  ⟨smashMap p.1.1 p.2.1, fun c ↦
    ⟨fun a d ↦
      let sp := splitFiber p.1.1 p.2.1 c a
      match finSumFinEquiv.symm d with
      | Sum.inl d₁ => (p.1.2 ⟨(finProdFinEquiv.symm c.down).1⟩).1 sp.1 d₁
      | Sum.inr d₂ => (p.2.2 ⟨(finProdFinEquiv.symm c.down).2⟩).1 sp.2 d₂,
    by
      refine ⟨fun a d ↦ ?_, fun q₁ q₂ h ↦ ?_⟩
      · cases hd : finSumFinEquiv.symm d with
        | inl d₁ => simp only [hd]; exact (p.1.2 _).2.1 _ d₁
        | inr d₂ => simp only [hd]; exact (p.2.2 _).2.1 _ d₂
      · let sp₁ := splitFiber p.1.1 p.2.1 c q₁.2
        let sp₂ := splitFiber p.1.1 p.2.1 c q₂.2
        let u₁ : Cube k := fun d₁ ↦ q₁.1 (finSumFinEquiv (Sum.inl d₁))
        let u₂ : Cube k := fun d₁ ↦ q₂.1 (finSumFinEquiv (Sum.inl d₁))
        let v₁ : Cube k' := fun d₂ ↦ q₁.1 (finSumFinEquiv (Sum.inr d₂))
        let v₂ : Cube k' := fun d₂ ↦ q₂.1 (finSumFinEquiv (Sum.inr d₂))
        have h1 : (u₁, sp₁.1) = (u₂, sp₂.1) :=
          (p.1.2 ⟨(finProdFinEquiv.symm c.down).1⟩).2.2 (by
            funext d₁
            have hd := congrFun h (finSumFinEquiv (Sum.inl d₁))
            simpa [u₁, u₂, sp₁, sp₂] using hd)
        have h2 : (v₁, sp₁.2) = (v₂, sp₂.2) :=
          (p.2.2 ⟨(finProdFinEquiv.symm c.down).2⟩).2.2 (by
            funext d₂
            have hd := congrFun h (finSumFinEquiv (Sum.inr d₂))
            simpa [v₁, v₂, sp₁, sp₂] using hd)
        apply Prod.ext
        · funext d
          rw [(finSumFinEquiv.apply_symm_apply d).symm]
          cases finSumFinEquiv.symm d with
          | inl d₁ => exact congrFun (congrArg Prod.fst h1) d₁
          | inr d₂ => exact congrFun (congrArg Prod.fst h2) d₂
        · apply Subtype.ext; apply ULift.ext
          apply finProdFinEquiv.symm.injective
          apply Prod.ext
          · exact (splitFiber_fst_val p.1.1 p.2.1 c q₁.2).symm.trans
              ((congrArg (fun z : fiber p.1.1 _ ↦ z.1.down) (congrArg Prod.snd h1)).trans
                (splitFiber_fst_val p.1.1 p.2.1 c q₂.2))
          · exact (splitFiber_snd_val p.1.1 p.2.1 c q₁.2).symm.trans
              ((congrArg (fun z : fiber p.2.1 _ ↦ z.1.down) (congrArg Prod.snd h2)).trans
                (splitFiber_snd_val p.1.1 p.2.1 c q₂.2))⟩⟩

theorem rhoCont (k k' : ℕ) (M N M' N' : FinitePointed.{u}) :
    Continuous (rhoRect k k' (M := M) (N := N) (M' := M') (N' := N')) := by
  have h1 : Continuous (fun s : Σ α : M ⟶ M',
      (∀ j, Rect k (fiber α j)) × HomType k' N N' ↦
      rhoRect k k' (⟨s.1, s.2.1⟩, s.2.2)) := by
    refine continuous_sigma fun α ↦ ?_
    have h2 : Continuous (fun t : Σ β : N ⟶ N',
        (∀ j', Rect k' (fiber β j')) × (∀ j, Rect k (fiber α j)) ↦
        rhoRect k k' (⟨α, t.2.2⟩, ⟨t.1, t.2.1⟩)) := by
      refine continuous_sigma fun β ↦ ?_
      dsimp only [rhoRect]
      refine continuous_sigmaMk.comp ?_
      refine continuous_pi fun c ↦ Continuous.subtype_mk ?_ _
      refine continuous_pi fun a ↦ continuous_pi fun d ↦ ?_
      cases finSumFinEquiv.symm d with
      | inl d₁ =>
        exact (continuous_apply d₁).comp ((continuous_apply (splitFiber α β c a).1).comp
          (continuous_subtype_val.comp ((continuous_apply _).comp continuous_snd)))
      | inr d₂ =>
        exact (continuous_apply d₂).comp ((continuous_apply (splitFiber α β c a).2).comp
          (continuous_subtype_val.comp ((continuous_apply _).comp continuous_fst)))
    exact h2.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)
  exact h1.comp Homeomorph.sigmaProdDistrib.continuous

theorem splitFiber_eq {A B A' B' : FinitePointed.{u}} (α : A ⟶ A') (β : B ⟶ B')
    (c : ULift.{u} (Fin (A'.arity * B'.arity))) (a : fiber (smashMap α β) c)
    (h1 : α.toFun (some ⟨(finProdFinEquiv.symm a.1.down).1⟩) =
      some ⟨(finProdFinEquiv.symm c.down).1⟩)
    (h2 : β.toFun (some ⟨(finProdFinEquiv.symm a.1.down).2⟩) =
      some ⟨(finProdFinEquiv.symm c.down).2⟩) :
    splitFiber α β c a = (⟨⟨(finProdFinEquiv.symm a.1.down).1⟩, h1⟩,
      ⟨⟨(finProdFinEquiv.symm a.1.down).2⟩, h2⟩) := by
  dsimp only [splitFiber]
  split
  · rename_i hnone; rw [h1] at hnone; cases hnone
  · rename_i _ hnone; rw [h2] at hnone; cases hnone
  · rename_i x y hx hy
    have hx' : x = ⟨(finProdFinEquiv.symm c.down).1⟩ := Option.some.inj (hx.symm.trans h1)
    have hy' : y = ⟨(finProdFinEquiv.symm c.down).2⟩ := Option.some.inj (hy.symm.trans h2)
    subst hx'; subst hy'; rfl

theorem rhoRect_id (k k' : ℕ) (p : FinitePointed.{u} × FinitePointed.{u}) :
    rhoRect k k' (idRect k p.1, idRect k' p.2) = idRect (k + k') (smashFin.obj p) := by
  refine homType_ext (smashFin.map_id p) fun c a d ↦ ?_
  dsimp only [rhoRect, idRect]
  cases finSumFinEquiv.symm d <;> rfl

theorem rhoRect_comp (k k' : ℕ) {p q r : FinitePointed.{u} × FinitePointed.{u}}
    (f₁ : HomType k p.1 q.1) (f₂ : HomType k' p.2 q.2)
    (g₁ : HomType k q.1 r.1) (g₂ : HomType k' q.2 r.2) :
    rhoRect k k' (compRect k (f₁, g₁), compRect k' (f₂, g₂)) =
      compRect (k + k') (rhoRect k k' (f₁, f₂), rhoRect k k' (g₁, g₂)) := by
  have hcomp : smashMap (f₁.1 ≫ g₁.1) (f₂.1 ≫ g₂.1) = smashMap f₁.1 f₂.1 ≫ smashMap g₁.1 g₂.1 :=
    smashFin.map_comp (f₁.1, f₂.1) (g₁.1, g₂.1)
  refine homType_ext hcomp fun c a d ↦ ?_
  dsimp only [rhoRect, compRect]
  let i := (finProdFinEquiv.symm a.1.down).1
  let i' := (finProdFinEquiv.symm a.1.down).2
  let l := (finProdFinEquiv.symm c.down).1
  let l' := (finProdFinEquiv.symm c.down).2
  have ha_orig : (smashMap (f₁.1 ≫ g₁.1) (f₂.1 ≫ g₂.1)).toFun (some a.1) = some c :=
    hcomp.symm ▸ a.2
  have ha1 : (f₁.1 ≫ g₁.1).toFun (some ⟨i⟩) = some ⟨l⟩ ∧
      (f₂.1 ≫ g₂.1).toFun (some ⟨i'⟩) = some ⟨l'⟩ := by
    have ha := ha_orig
    cases h1 : (f₁.1 ≫ g₁.1).toFun (some ⟨i⟩) with
    | none => change ((f₁.1 ≫ g₁.1).toFun (some ⟨i⟩)).bind _ = some c at ha; rw [h1] at ha; cases ha
    | some x =>
      cases h2 : (f₂.1 ≫ g₂.1).toFun (some ⟨i'⟩) with
      | none => change ((f₁.1 ≫ g₁.1).toFun (some ⟨i⟩)).bind _ = some c at ha; rw [h1, h2] at ha; cases ha
      | some y =>
        change ((f₁.1 ≫ g₁.1).toFun (some ⟨i⟩)).bind _ = some c at ha
        rw [h1, h2] at ha
        have hxy : pair x y = c := Option.some.inj ha
        refine ⟨?_, ?_⟩
        · congr 1; apply ULift.ext
          simpa [pair, l] using congrArg (fun z : ULift.{u} (Fin (r.1.arity * r.2.arity)) ↦
            (finProdFinEquiv.symm z.down).1) hxy
        · congr 1; apply ULift.ext
          simpa [pair, l'] using congrArg (fun z : ULift.{u} (Fin (r.1.arity * r.2.arity)) ↦
            (finProdFinEquiv.symm z.down).2) hxy
  cases hf1 : f₁.1.toFun (some ⟨i⟩) with
  | none =>
    have h := ha1.1; change g₁.1.toFun (f₁.1.toFun (some ⟨i⟩)) = some ⟨l⟩ at h
    rw [hf1, g₁.1.map_point] at h; cases h
  | some j =>
    cases hf2 : f₂.1.toFun (some ⟨i'⟩) with
    | none =>
      have h := ha1.2; change g₂.1.toFun (f₂.1.toFun (some ⟨i'⟩)) = some ⟨l'⟩ at h
      rw [hf2, g₂.1.map_point] at h; cases h
    | some j' =>
      have hg1 : g₁.1.toFun (some j) = some ⟨l⟩ := by
        have h := ha1.1; change g₁.1.toFun (f₁.1.toFun (some ⟨i⟩)) = some ⟨l⟩ at h
        rwa [hf1] at h
      have hg2 : g₂.1.toFun (some j') = some ⟨l'⟩ := by
        have h := ha1.2; change g₂.1.toFun (f₂.1.toFun (some ⟨i'⟩)) = some ⟨l'⟩ at h
        rwa [hf2] at h
      have hf12 : (smashMap f₁.1 f₂.1).toFun (some a.1) = some (pair j j') := by
        change ((f₁.1.toFun (some ⟨i⟩)).bind fun x ↦ (f₂.1.toFun (some ⟨i'⟩)).map (pair x)) = _
        rw [hf1, hf2]; rfl
      have hsp12 : splitFiber (f₁.1 ≫ g₁.1) (f₂.1 ≫ g₂.1) c ⟨a.1, ha_orig⟩ =
          (⟨⟨i⟩, ha1.1⟩, ⟨⟨i'⟩, ha1.2⟩) :=
        splitFiber_eq (f₁.1 ≫ g₁.1) (f₂.1 ≫ g₂.1) c ⟨a.1, ha_orig⟩ ha1.1 ha1.2
      have hpf1 : f₁.1.toFun (some ⟨(finProdFinEquiv.symm a.1.down).1⟩) =
          some ⟨(finProdFinEquiv.symm (pair j j').down).1⟩ := by
        rw [pair, Equiv.symm_apply_apply]; exact hf1
      have hpf2 : f₂.1.toFun (some ⟨(finProdFinEquiv.symm a.1.down).2⟩) =
          some ⟨(finProdFinEquiv.symm (pair j j').down).2⟩ := by
        rw [pair, Equiv.symm_apply_apply]; exact hf2
      have hpg1 : g₁.1.toFun (some ⟨(finProdFinEquiv.symm (pair j j').down).1⟩) =
          some ⟨(finProdFinEquiv.symm c.down).1⟩ := by
        rw [pair, Equiv.symm_apply_apply]; exact hg1
      have hpg2 : g₂.1.toFun (some ⟨(finProdFinEquiv.symm (pair j j').down).2⟩) =
          some ⟨(finProdFinEquiv.symm c.down).2⟩ := by
        rw [pair, Equiv.symm_apply_apply]; exact hg2
      have hsp1 : splitFiber f₁.1 f₂.1 (pair j j') ⟨a.1, hf12⟩ =
          (⟨⟨(finProdFinEquiv.symm a.1.down).1⟩, hpf1⟩, ⟨⟨(finProdFinEquiv.symm a.1.down).2⟩, hpf2⟩) :=
        splitFiber_eq f₁.1 f₂.1 (pair j j') ⟨a.1, hf12⟩ hpf1 hpf2
      have hsp2 : splitFiber g₁.1 g₂.1 c ⟨pair j j', by
          have hx : (smashMap g₁.1 g₂.1).toFun ((smashMap f₁.1 f₂.1).toFun (some a.1)) = some c := a.2
          rwa [hf12] at hx⟩ =
          (⟨⟨(finProdFinEquiv.symm (pair j j').down).1⟩, hpg1⟩,
            ⟨⟨(finProdFinEquiv.symm (pair j j').down).2⟩, hpg2⟩) :=
        splitFiber_eq g₁.1 g₂.1 c _ hpg1 hpg2
      rw [hsp12, mid_eq (smashMap f₁.1 f₂.1) (smashMap g₁.1 g₂.1) a (pair j j') hf12,
        mid_eq f₁.1 g₁.1 _ j hf1, mid_eq f₂.1 g₂.1 _ j' hf2, hsp1, hsp2]
      cases finSumFinEquiv.symm d with
      | inl d₁ =>
        dsimp only
        have hrec : ∀ {x y : ULift.{u} (Fin q.1.arity)} (h : x = y)
            (hx : f₁.1.toFun (some ⟨i⟩) = some x) (hy : f₁.1.toFun (some ⟨i⟩) = some y)
            (hx' : g₁.1.toFun (some x) = some ⟨l⟩) (hy' : g₁.1.toFun (some y) = some ⟨l⟩),
            ((g₁.2 ⟨l⟩).1 ⟨x, hx'⟩ d₁).1 * ((f₁.2 x).1 ⟨⟨i⟩, hx⟩ d₁).1 =
              ((g₁.2 ⟨l⟩).1 ⟨y, hy'⟩ d₁).1 * ((f₁.2 y).1 ⟨⟨i⟩, hy⟩ d₁).1 ∧
            ((g₁.2 ⟨l⟩).1 ⟨x, hx'⟩ d₁).1 * ((f₁.2 x).1 ⟨⟨i⟩, hx⟩ d₁).2 + ((g₁.2 ⟨l⟩).1 ⟨x, hx'⟩ d₁).2 =
              ((g₁.2 ⟨l⟩).1 ⟨y, hy'⟩ d₁).1 * ((f₁.2 y).1 ⟨⟨i⟩, hy⟩ d₁).2 + ((g₁.2 ⟨l⟩).1 ⟨y, hy'⟩ d₁).2 := by
          rintro x _ rfl _ _ _ _; exact ⟨rfl, rfl⟩
        have hjeq : j = ⟨(finProdFinEquiv.symm (pair j j').down).1⟩ := by
          apply ULift.ext; simp [pair]
        have hr := hrec hjeq hf1 hpf1 hg1 hpg1
        exact Prod.ext hr.1 hr.2
      | inr d₂ =>
        dsimp only
        have hrec : ∀ {x y : ULift.{u} (Fin q.2.arity)} (h : x = y)
            (hx : f₂.1.toFun (some ⟨i'⟩) = some x) (hy : f₂.1.toFun (some ⟨i'⟩) = some y)
            (hx' : g₂.1.toFun (some x) = some ⟨l'⟩) (hy' : g₂.1.toFun (some y) = some ⟨l'⟩),
            ((g₂.2 ⟨l'⟩).1 ⟨x, hx'⟩ d₂).1 * ((f₂.2 x).1 ⟨⟨i'⟩, hx⟩ d₂).1 =
              ((g₂.2 ⟨l'⟩).1 ⟨y, hy'⟩ d₂).1 * ((f₂.2 y).1 ⟨⟨i'⟩, hy⟩ d₂).1 ∧
            ((g₂.2 ⟨l'⟩).1 ⟨x, hx'⟩ d₂).1 * ((f₂.2 x).1 ⟨⟨i'⟩, hx⟩ d₂).2 + ((g₂.2 ⟨l'⟩).1 ⟨x, hx'⟩ d₂).2 =
              ((g₂.2 ⟨l'⟩).1 ⟨y, hy'⟩ d₂).1 * ((f₂.2 y).1 ⟨⟨i'⟩, hy⟩ d₂).2 + ((g₂.2 ⟨l'⟩).1 ⟨y, hy'⟩ d₂).2 := by
          rintro x _ rfl _ _ _ _; exact ⟨rfl, rfl⟩
        have hjeq : j' = ⟨(finProdFinEquiv.symm (pair j j').down).2⟩ := by
          apply ULift.ext; simp [pair]
        have hr := hrec hjeq hf2 hpf2 hg2 hpg2
        exact Prod.ext hr.1 hr.2

def rhoMap (k k' : ℕ) (p q : FinitePointed.{u} × FinitePointed.{u}) :
    HomSpace k p.1 q.1 ⊗ HomSpace k' p.2 q.2 ⟶
      HomSpace (k + k') (smashFin.obj p) (smashFin.obj q) :=
  cgHom (X := HomSpace k p.1 q.1 ⊗ HomSpace k' p.2 q.2)
    (Y := HomSpace (k + k') (smashFin.obj p) (smashFin.obj q))
    ⟨fun x ↦ rhoRect k k' x,
      continuous_le_dom (compactGeneration_refines _) (rhoCont k k' p.1 p.2 q.1 q.2)⟩

def tRho (k k' : ℕ) : tEProd.{u} k k' ⟶ tE.{u} (k + k') :=
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tEProd k k') := (tEProd k k').enrichment
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tE (k + k')) := (tE (k + k')).enrichment
  { obj := fun p : FinitePointed.{u} × FinitePointed.{u} ↦ smashFin.obj p
    map := fun (p q : FinitePointed.{u} × FinitePointed.{u}) ↦ rhoMap k k' p q
    map_id := fun (p : FinitePointed.{u} × FinitePointed.{u}) ↦ by
      apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro u
      have hp : ConcreteCategory.hom (lift (idHom k p.1) (idHom k' p.2)).hom u =
          (idRect k p.1, idRect k' p.2) := by
        change (ConcreteCategory.hom (lift (idHom k p.1) (idHom k' p.2) ≫ fst _ _).hom u,
          ConcreteCategory.hom (lift (idHom k p.1) (idHom k' p.2) ≫ snd _ _).hom u) = _
        apply Prod.ext <;> dsimp only
        · rw [CartesianMonoidalCategory.lift_fst]; rfl
        · rw [CartesianMonoidalCategory.lift_snd]; rfl
      change rhoRect k k' (ConcreteCategory.hom (lift (idHom k p.1) (idHom k' p.2)).hom u) =
        idRect (k + k') (smashFin.obj p)
      rw [hp]; exact rhoRect_id k k' p
    map_comp := fun (p q r : FinitePointed.{u} × FinitePointed.{u}) ↦ by
      apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro x
      let f₁ : HomType k p.1 q.1 := x.1.1
      let f₂ : HomType k' p.2 q.2 := x.1.2
      let g₁ : HomType k q.1 r.1 := x.2.1
      let g₂ : HomType k' q.2 r.2 := x.2.2
      have hL : ConcreteCategory.hom (prodHomComp k k' p q r).hom x =
          (compRect k (f₁, g₁), compRect k' (f₂, g₂)) := by
        let l₁ : (HomSpace k p.1 q.1 ⊗ HomSpace k' p.2 q.2) ⊗ (HomSpace k q.1 r.1 ⊗ HomSpace k' q.2 r.2) ⟶
            HomSpace k p.1 q.1 ⊗ HomSpace k q.1 r.1 :=
          lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _)
        let l₂ : (HomSpace k p.1 q.1 ⊗ HomSpace k' p.2 q.2) ⊗ (HomSpace k q.1 r.1 ⊗ HomSpace k' q.2 r.2) ⟶
            HomSpace k' p.2 q.2 ⊗ HomSpace k' q.2 r.2 :=
          lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _)
        change (ConcreteCategory.hom (prodHomComp k k' p q r ≫ fst _ _).hom x,
          ConcreteCategory.hom (prodHomComp k k' p q r ≫ snd _ _).hom x) = _
        apply Prod.ext <;> dsimp only [prodHomComp]
        · rw [CartesianMonoidalCategory.lift_fst]
          change compRect k (ConcreteCategory.hom (l₁ ≫ fst _ _).hom x,
            ConcreteCategory.hom (l₁ ≫ snd _ _).hom x) = _
          congr 1; apply Prod.ext <;> dsimp only [l₁]
          · rw [CartesianMonoidalCategory.lift_fst]; rfl
          · rw [CartesianMonoidalCategory.lift_snd]; rfl
        · rw [CartesianMonoidalCategory.lift_snd]
          change compRect k' (ConcreteCategory.hom (l₂ ≫ fst _ _).hom x,
            ConcreteCategory.hom (l₂ ≫ snd _ _).hom x) = _
          congr 1; apply Prod.ext <;> dsimp only [l₂]
          · rw [CartesianMonoidalCategory.lift_fst]; rfl
          · rw [CartesianMonoidalCategory.lift_snd]; rfl
      have hR : ConcreteCategory.hom (rhoMap k k' p q ⊗ₘ rhoMap k k' q r).hom x =
          (rhoRect k k' (f₁, f₂), rhoRect k k' (g₁, g₂)) := by
        change (ConcreteCategory.hom ((rhoMap k k' p q ⊗ₘ rhoMap k k' q r) ≫ fst _ _).hom x,
          ConcreteCategory.hom ((rhoMap k k' p q ⊗ₘ rhoMap k k' q r) ≫ snd _ _).hom x) = _
        apply Prod.ext <;> dsimp only
        · rw [CartesianMonoidalCategory.tensorHom_fst]; rfl
        · rw [CartesianMonoidalCategory.tensorHom_snd]; rfl
      change rhoRect k k' (ConcreteCategory.hom (prodHomComp k k' p q r).hom x) =
        compRect (k + k') (ConcreteCategory.hom (rhoMap k k' p q ⊗ₘ rhoMap k k' q r).hom x)
      rw [hL, hR]; exact rhoRect_comp k k' f₁ f₂ g₁ g₂ }

/-! ### Explicit simplicial fiber products -/

abbrev explicitPullback {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) : SSet.{u} where
  obj d := { p : X.obj d × Y.obj d // f.app d p.1 = g.app d p.2 }
  map α := TypeCat.ofHom fun p ↦ ⟨(X.map α p.1.1, Y.map α p.1.2), by
    have h1 := ConcreteCategory.congr_hom (f.naturality α) p.1.1
    have h2 := ConcreteCategory.congr_hom (g.naturality α) p.1.2
    exact h1.trans ((congrArg (Z.map α) p.2).trans h2.symm)⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext; intro p
    apply Subtype.ext; apply Prod.ext <;> simp
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext; intro p
    apply Subtype.ext; apply Prod.ext <;> simp

def explicitPullbackFst {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    explicitPullback f g ⟶ X where
  app _ := TypeCat.ofHom fun p ↦ p.1.1
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro p; rfl

def explicitPullbackSnd {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    explicitPullback f g ⟶ Y where
  app _ := TypeCat.ofHom fun p ↦ p.1.2
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro p; rfl

def explicitPullbackLift {W X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ f = b ≫ g) : W ⟶ explicitPullback f g where
  app d := TypeCat.ofHom fun w ↦ ⟨(a.app d w, b.app d w), by
    exact ConcreteCategory.congr_hom (congrArg (fun t : W ⟶ Z ↦ t.app d) h) w⟩
  naturality d₁ d₂ α := by
    apply ConcreteCategory.hom_ext; intro w
    apply Subtype.ext
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (a.naturality α) w
    · exact ConcreteCategory.congr_hom (b.naturality α) w

/-! ### The associative ∞-operad `Assoc^⊗` (Definition 4.1.1.3) and `E_1^⊗ ⟶ Assoc^⊗` (Example 5.1.0.7) -/

abbrev LinOrd (S : Type u) : Type u :=
  { r : S → S → Prop //
    (∀ x, ¬ r x x) ∧
    (∀ x y z, r x y → r y z → r x z) ∧
    (∀ x y, r x y ∨ x = y ∨ r y x) }

theorem linOrd_ext {S : Type u} {r₁ r₂ : LinOrd S} (h : ∀ x y, r₁.1 x y ↔ r₂.1 x y) :
    r₁ = r₂ := by
  apply Subtype.ext; funext x; funext y; exact propext (h x y)

abbrev AssocHom (M N : FinitePointed.{u}) : Type u :=
  Σ α : M ⟶ N, ∀ j : ULift.{u} (Fin N.arity), LinOrd (fiber α j)

def assocId (M : FinitePointed.{u}) : AssocHom M M :=
  ⟨𝟙 M, fun _ ↦ ⟨fun _ _ ↦ False,
    ⟨fun _ h ↦ h, fun _ _ _ h _ ↦ h, fun x y ↦ Or.inr (Or.inl (Subtype.ext
      (Option.some.inj (x.2.trans y.2.symm))))⟩⟩⟩

def assocLex {L M N : FinitePointed.{u}} (f : AssocHom L M) (g : AssocHom M N)
    (c : ULift.{u} (Fin N.arity)) : LinOrd (fiber (f.1 ≫ g.1) c) :=
  ⟨fun a b ↦
    let ma := mid f.1 g.1 a
    let mb := mid f.1 g.1 b
    (g.2 c).1 ma.1 mb.1 ∨ ∃ h : ma.1 = mb.1, (f.2 mb.1.1).1 (h ▸ ma.2) mb.2,
  by
    refine ⟨?_, ?_, ?_⟩
    · intro a h
      rcases h with h1 | ⟨h1, h2⟩
      · exact (g.2 c).2.1 _ h1
      · exact (f.2 _).2.1 _ h2
    · intro a b d hab hbd
      rcases hab with hab1 | ⟨hab1, hab2⟩
      · rcases hbd with hbd1 | ⟨hbd1, _⟩
        · exact Or.inl ((g.2 c).2.2.1 _ _ _ hab1 hbd1)
        · exact Or.inl (hbd1 ▸ hab1)
      · rcases hbd with hbd1 | ⟨hbd1, hbd2⟩
        · exact Or.inl (hab1.symm ▸ hbd1)
        · refine Or.inr ⟨hab1.trans hbd1, ?_⟩
          have haux : ∀ {x y z : fiber g.1 c} (hxy : x = y) (hyz : y = z)
              (ax : fiber f.1 x.1) (ay : fiber f.1 y.1) (az : fiber f.1 z.1),
              (f.2 y.1).1 (hxy ▸ ax) ay → (f.2 z.1).1 (hyz ▸ ay) az →
              (f.2 z.1).1 ((hxy.trans hyz) ▸ ax) az := by
            rintro x _ _ rfl rfl ax ay az h1 h2
            exact (f.2 x.1).2.2.1 ax ay az h1 h2
          exact haux hab1 hbd1 _ _ _ hab2 hbd2
    · intro a b
      rcases (g.2 c).2.2.2 (mid f.1 g.1 a).1 (mid f.1 g.1 b).1 with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · rcases (f.2 (mid f.1 g.1 b).1.1).2.2.2 (heq ▸ (mid f.1 g.1 a).2) (mid f.1 g.1 b).2 with
          hlt' | heq' | hgt'
        · exact Or.inl (Or.inr ⟨heq, hlt'⟩)
        · right; left
          have hval : ∀ {x y : fiber g.1 c} (h : x = y) (ax : fiber f.1 x.1) (ay : fiber f.1 y.1),
              (h ▸ ax : fiber f.1 y.1) = ay → ax.1 = ay.1 := by
            rintro x _ rfl ax ay h1; exact congrArg Subtype.val h1
          have hma : (mid f.1 g.1 a).2.1 = a.1 := by
            dsimp only [mid]; split
            · rename_i hn; have ha : g.1.toFun (f.1.toFun (some a.1)) = some c := a.2
              rw [hn, g.1.map_point] at ha; cases ha
            · rfl
          have hmb : (mid f.1 g.1 b).2.1 = b.1 := by
            dsimp only [mid]; split
            · rename_i hn; have ha : g.1.toFun (f.1.toFun (some b.1)) = some c := b.2
              rw [hn, g.1.map_point] at ha; cases ha
            · rfl
          exact Subtype.ext (hma.symm.trans ((hval heq _ _ heq').trans hmb))
        · right; right; right
          refine ⟨heq.symm, ?_⟩
          have hsym : ∀ {x y : fiber g.1 c} (h : x = y) (ax : fiber f.1 x.1) (ay : fiber f.1 y.1),
              (f.2 y.1).1 ay (h ▸ ax) → (f.2 x.1).1 (h.symm ▸ ay) ax := by
            rintro x _ rfl ax ay h1; exact h1
          exact hsym heq _ _ hgt'
      · exact Or.inr (Or.inr (Or.inl hgt))⟩

def assocComp {L M N : FinitePointed.{u}} (f : AssocHom L M) (g : AssocHom M N) :
    AssocHom L N :=
  ⟨f.1 ≫ g.1, assocLex f g⟩

structure AssocCat : Type u where
  obj : FinitePointed.{u}

instance : SmallCategory AssocCat.{u} where
  Hom M N := AssocHom M.obj N.obj
  id M := assocId M.obj
  comp f g := assocComp f g
  id_comp {M N} f := by
    refine Sigma.ext (Category.id_comp f.1) (heq_of_eq ?_)
    funext c; apply linOrd_ext; intro a b
    dsimp only [assocComp, assocLex, assocId]
    have hma : mid (𝟙 M.obj) f.1 a = ⟨a, ⟨a.1, rfl⟩⟩ := rfl
    have hmb : mid (𝟙 M.obj) f.1 b = ⟨b, ⟨b.1, rfl⟩⟩ := rfl
    rw [hma, hmb]
    simp only [exists_false, or_false]
  comp_id {M N} f := by
    refine Sigma.ext (Category.comp_id f.1) (heq_of_eq ?_)
    funext c; apply linOrd_ext; intro a b
    dsimp only [assocComp, assocLex, assocId]
    rw [mid_eq f.1 (𝟙 N.obj) a c a.2, mid_eq f.1 (𝟙 N.obj) b c b.2]
    simp only [false_or, exists_const]
    rfl
  assoc {K L M N} f g h := by
    refine Sigma.ext (Category.assoc f.1 g.1 h.1) (heq_of_eq ?_)
    funext d; apply linOrd_ext; intro a b
    dsimp only [assocComp, assocLex]
    cases hfa : f.1.toFun (some a.1) with
    | none =>
      have ha : h.1.toFun (g.1.toFun (f.1.toFun (some a.1))) = some d := a.2
      rw [hfa, g.1.map_point, h.1.map_point] at ha; cases ha
    | some ja =>
      cases hga : g.1.toFun (some ja) with
      | none =>
        have ha : h.1.toFun (g.1.toFun (f.1.toFun (some a.1))) = some d := a.2
        rw [hfa, hga, h.1.map_point] at ha; cases ha
      | some ma =>
        cases hfb : f.1.toFun (some b.1) with
        | none =>
          have hb : h.1.toFun (g.1.toFun (f.1.toFun (some b.1))) = some d := b.2
          rw [hfb, g.1.map_point, h.1.map_point] at hb; cases hb
        | some jb =>
          cases hgb : g.1.toFun (some jb) with
          | none =>
            have hb : h.1.toFun (g.1.toFun (f.1.toFun (some b.1))) = some d := b.2
            rw [hfb, hgb, h.1.map_point] at hb; cases hb
          | some mb =>
            have hfga : (f.1 ≫ g.1).toFun (some a.1) = some ma := by
              change g.1.toFun (f.1.toFun (some a.1)) = some ma; rw [hfa, hga]
            have hfgb : (f.1 ≫ g.1).toFun (some b.1) = some mb := by
              change g.1.toFun (f.1.toFun (some b.1)) = some mb; rw [hfb, hgb]
            rw [mid_eq (f.1 ≫ g.1) h.1 a ma hfga, mid_eq (f.1 ≫ g.1) h.1 b mb hfgb,
              mid_eq f.1 (g.1 ≫ h.1) a ja hfa, mid_eq f.1 (g.1 ≫ h.1) b jb hfb]
            dsimp only
            rw [mid_eq g.1 h.1 _ ma hga, mid_eq g.1 h.1 _ mb hgb]
            constructor
            · rintro (h1 | ⟨h1, h2⟩)
              · exact Or.inl (Or.inl h1)
              · have hm : ma = mb := congrArg Subtype.val h1
                subst hm
                rw [mid_eq f.1 g.1 _ ja hfa, mid_eq f.1 g.1 _ jb hfb] at h2
                rcases h2 with h2a | ⟨h2a, h2b⟩
                · exact Or.inl (Or.inr ⟨rfl, h2a⟩)
                · have hj : ja = jb := congrArg Subtype.val h2a
                  subst hj
                  exact Or.inr ⟨rfl, h2b⟩
            · rintro ((h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩)
              · exact Or.inl h1
              · have hm : ma = mb := congrArg Subtype.val h1
                subst hm
                refine Or.inr ⟨rfl, ?_⟩
                rw [mid_eq f.1 g.1 _ ja hfa, mid_eq f.1 g.1 _ jb hfb]
                exact Or.inl h2
              · have hj : ja = jb := congrArg Subtype.val h1
                subst hj
                have hm : ma = mb := Option.some.inj (hga.symm.trans hgb)
                subst hm
                refine Or.inr ⟨rfl, ?_⟩
                rw [mid_eq f.1 g.1 _ ja hfa, mid_eq f.1 g.1 _ ja hfb]
                exact Or.inr ⟨rfl, h2⟩

def assocForget : AssocCat.{u} ⥤ FinitePointed.{u} where
  obj M := M.obj
  map f := f.1

def Assoc : SSet.{u} := nerve AssocCat.{u}

def pAssoc : Assoc.{u} ⟶ FinitePointed.nerve.{u} := nerveMap assocForget.{u}

theorem rect1_sep {S : Type u} (r : Rect 1 S) {a b : S} (hab : a ≠ b)
    (h0 : (r.1 a 0).2 < (r.1 b 0).2) {t t' : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (ht' : t' ∈ Set.Ioo (-1 : ℝ) 1) :
    (r.1 a 0).1 * t + (r.1 a 0).2 < (r.1 b 0).1 * t' + (r.1 b 0).2 := by
  by_contra hge
  push Not at hge
  let fa := r.1 a 0
  let fb := r.1 b 0
  let D := fa.1 * t - fb.1 * t'
  have hD : 0 < D := by dsimp only [D, fa, fb]; linarith
  have hD' : fa.1 * t - fb.1 * t' ≠ 0 := hD.ne'
  let s := (fb.2 - fa.2) / D
  have hs0 : 0 < s := div_pos (by linarith) hD
  have hs1 : s ≤ 1 := (div_le_one hD).mpr (by dsimp only [D, fa, fb]; linarith)
  have hst : s * t ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor <;> nlinarith [ht.1, ht.2]
  have hst' : s * t' ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor <;> nlinarith [ht'.1, ht'.2]
  have heq : (fun i : Fin 1 ↦ (r.1 a i).1 * (s * t) + (r.1 a i).2) =
      (fun i : Fin 1 ↦ (r.1 b i).1 * (s * t') + (r.1 b i).2) := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change fa.1 * (s * t) + fa.2 = fb.1 * (s * t') + fb.2
    dsimp only [s, D]
    field_simp [hD']
    ring
  have hinj := r.2.2 (a₁ := (fun _ ↦ ⟨s * t, hst⟩, a)) (a₂ := (fun _ ↦ ⟨s * t', hst'⟩, b)) heq
  exact hab (congrArg Prod.snd hinj)

def e1Ord {M N : FinitePointed.{u}} (f : HomType.{u} 1 M N) : AssocHom M N :=
  ⟨f.1, fun j ↦ ⟨fun a b ↦ ((f.2 j).1 a 0).2 < ((f.2 j).1 b 0).2, by
    refine ⟨fun _ ↦ lt_irrefl _, fun _ _ _ ↦ lt_trans, fun a b ↦ ?_⟩
    rcases lt_trichotomy ((f.2 j).1 a 0).2 ((f.2 j).1 b 0).2 with hlt | heq | hgt
    · exact Or.inl hlt
    · right; left
      have hinj := (f.2 j).2.2
        (a₁ := (fun _ ↦ ⟨0, by norm_num⟩, a))
        (a₂ := (fun _ ↦ ⟨0, by norm_num⟩, b)) (by
          funext i
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi; simpa using heq)
      exact congrArg Prod.snd hinj
    · exact Or.inr (Or.inr hgt)⟩⟩

theorem e1OrdCont (M N : FinitePointed.{u}) :
    letI : TopologicalSpace (AssocHom M N) := ⊥
    Continuous (e1Ord (M := M) (N := N)) := by
  let _ : TopologicalSpace (AssocHom M N) := ⊥
  have : DiscreteTopology (AssocHom M N) := ⟨rfl⟩
  rw [continuous_discrete_rng]
  intro y
  have hopen : IsOpen (e1Ord ⁻¹' {y}) := by
    rw [isOpen_sigma_iff]
    intro α
    by_cases hα : α = y.1
    · subst hα
      have hset : Sigma.mk y.1 ⁻¹' (e1Ord ⁻¹' {y}) =
          ⋂ (j : ULift.{u} (Fin N.arity)) (a : fiber y.1 j) (b : fiber y.1 j)
            (_ : (y.2 j).1 a b),
            Set.ofPred (fun f : (∀ j, Rect 1 (fiber y.1 j)) ↦ ((f j).1 a 0).2 < ((f j).1 b 0).2) := by
        ext f
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        constructor
        · intro hf j a b hab
          have hjeq := congrFun (eq_of_heq (Sigma.ext_iff.mp hf).2) j
          have hrel := congrFun (congrFun (congrArg Subtype.val hjeq) a) b
          exact hrel.mpr hab
        · intro hf
          rcases y with ⟨α', ry⟩
          refine Sigma.ext rfl (heq_of_eq ?_)
          funext j; apply linOrd_ext; intro a b
          dsimp only [e1Ord]
          constructor
          · intro hlt
            rcases (ry j).2.2.2 a b with h1 | h2 | h3
            · exact h1
            · subst h2; exact (lt_irrefl _ hlt).elim
            · exact (lt_asymm hlt (hf j b a h3)).elim
          · exact hf j a b
      rw [hset]
      refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun a ↦
        isOpen_iInter_of_finite fun b ↦ isOpen_iInter_of_finite fun _ ↦ ?_
      have hca : Continuous (fun f : ∀ j, Rect 1 (fiber y.1 j) ↦ ((f j).1 a 0).2) :=
        continuous_snd.comp ((continuous_apply 0).comp ((continuous_apply a).comp
          (continuous_subtype_val.comp (continuous_apply j))))
      have hcb : Continuous (fun f : ∀ j, Rect 1 (fiber y.1 j) ↦ ((f j).1 b 0).2) :=
        continuous_snd.comp ((continuous_apply 0).comp ((continuous_apply b).comp
          (continuous_subtype_val.comp (continuous_apply j))))
      exact isOpen_lt hca hcb
    · have hempty : Sigma.mk α ⁻¹' (e1Ord ⁻¹' {y}) = ∅ := by
        ext f; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hf; exact hα (congrArg Sigma.fst hf)
      rw [hempty]; exact isOpen_empty
  exact hopen

def e1OrdMap (M N : FinitePointed.{u}) :
    HomSpace 1 M N ⟶ TopologicalCategory.discreteSpace (AssocCat.mk M ⟶ AssocCat.mk N) :=
  cgHom (X := HomSpace 1 M N)
    (Y := TopologicalCategory.discreteSpace (AssocCat.mk M ⟶ AssocCat.mk N))
    ⟨e1Ord, e1OrdCont M N⟩

def tE1ToAssoc : tE.{u} 1 ⟶ discreteTopologicalCategory AssocCat.{u} :=
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tE 1) := (tE 1).enrichment
  { obj := fun M : FinitePointed.{u} ↦ AssocCat.mk M
    map := fun (M N : FinitePointed.{u}) ↦ e1OrdMap M N
    map_id := fun (M : FinitePointed.{u}) ↦ by
      apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro _
      change e1Ord (idRect 1 M) = assocId M
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext j; apply linOrd_ext; intro a b
      dsimp only [e1Ord, idRect, assocId]
      simp only [lt_self_iff_false]
    map_comp := fun L M N ↦ by
      apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro x
      let f : HomType 1 L M := x.1
      let g : HomType 1 M N := x.2
      have hR : ConcreteCategory.hom (e1OrdMap L M ⊗ₘ e1OrdMap M N).hom x =
          (e1Ord f, e1Ord g) := by
        change (ConcreteCategory.hom ((e1OrdMap L M ⊗ₘ e1OrdMap M N) ≫ fst _ _).hom x,
          ConcreteCategory.hom ((e1OrdMap L M ⊗ₘ e1OrdMap M N) ≫ snd _ _).hom x) = _
        apply Prod.ext <;> dsimp only
        · rw [CartesianMonoidalCategory.tensorHom_fst]; rfl
        · rw [CartesianMonoidalCategory.tensorHom_snd]; rfl
      change e1Ord (compRect 1 (f, g)) =
        ConcreteCategory.hom (eComp CompactlyGeneratedWeakHausdorff.{u}
          (C := discreteTopologicalCategory AssocCat.{u}) (AssocCat.mk L) (AssocCat.mk M)
          (AssocCat.mk N)).hom
          (ConcreteCategory.hom (e1OrdMap L M ⊗ₘ e1OrdMap M N).hom x)
      rw [hR]
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext c; apply linOrd_ext; intro a b
      change (((compRect 1 (f, g)).2 c).1 a 0).2 < (((compRect 1 (f, g)).2 c).1 b 0).2 ↔
        (assocLex (e1Ord f) (e1Ord g) c).1 a b
      dsimp only [compRect, assocLex, e1Ord]
      let ma := mid f.1 g.1 a
      let mb := mid f.1 g.1 b
      have hfa := (f.2 ma.1.1).2.1 ma.2 0
      have hfb := (f.2 mb.1.1).2.1 mb.2 0
      have hga := (g.2 c).2.1 ma.1 0
      have hgb := (g.2 c).2.1 mb.1 0
      have hta : ((f.2 ma.1.1).1 ma.2 0).2 ∈ Set.Ioo (-1 : ℝ) 1 := by
        constructor <;> linarith [hfa.1, hfa.2.1, hfa.2.2]
      have htb : ((f.2 mb.1.1).1 mb.2 0).2 ∈ Set.Ioo (-1 : ℝ) 1 := by
        constructor <;> linarith [hfb.1, hfb.2.1, hfb.2.2]
      by_cases hm : ma.1 = mb.1
      · constructor
        · intro hlt
          refine Or.inr ⟨hm, ?_⟩
          have haux : ∀ {x y : fiber g.1 c} (h : x = y) (ax : fiber f.1 x.1) (ay : fiber f.1 y.1),
              ((g.2 c).1 x 0).1 * ((f.2 x.1).1 ax 0).2 + ((g.2 c).1 x 0).2 <
              ((g.2 c).1 y 0).1 * ((f.2 y.1).1 ay 0).2 + ((g.2 c).1 y 0).2 →
              ((f.2 y.1).1 (h ▸ ax) 0).2 < ((f.2 y.1).1 ay 0).2 := by
            rintro x _ rfl ax ay h1
            have hgx := ((g.2 c).2.1 x 0).1
            nlinarith
          exact haux hm ma.2 mb.2 hlt
        · rintro (h1 | ⟨h1, h2⟩)
          · rw [hm] at h1; exact (lt_irrefl _ h1).elim
          · have haux : ∀ {x y : fiber g.1 c} (h : x = y) (ax : fiber f.1 x.1) (ay : fiber f.1 y.1),
                ((f.2 y.1).1 (h ▸ ax) 0).2 < ((f.2 y.1).1 ay 0).2 →
                ((g.2 c).1 x 0).1 * ((f.2 x.1).1 ax 0).2 + ((g.2 c).1 x 0).2 <
                ((g.2 c).1 y 0).1 * ((f.2 y.1).1 ay 0).2 + ((g.2 c).1 y 0).2 := by
              rintro x _ rfl ax ay h1
              have hgx := ((g.2 c).2.1 x 0).1
              nlinarith
            exact haux h1 ma.2 mb.2 h2
      · constructor
        · intro hlt
          left
          rcases lt_trichotomy ((g.2 c).1 ma.1 0).2 ((g.2 c).1 mb.1 0).2 with h1 | h2 | h3
          · exact h1
          · exfalso
            have hinj := (g.2 c).2.2
              (a₁ := (fun _ ↦ ⟨0, by norm_num⟩, ma.1))
              (a₂ := (fun _ ↦ ⟨0, by norm_num⟩, mb.1)) (by
                funext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; simpa using h2)
            exact hm (congrArg Prod.snd hinj)
          · exfalso
            exact lt_asymm hlt (rect1_sep (g.2 c) (Ne.symm hm) h3 htb hta)
        · rintro (h1 | ⟨h1, _⟩)
          · exact rect1_sep (g.2 c) hm h1 hta htb
          · exact (hm h1).elim }

def e1ToAssoc : E.{u} 1 ⟶ Assoc.{u} :=
  topologicalNerveMap tE1ToAssoc.{u} ≫ (discreteTopologicalNerveIso AssocCat.{u}).inv

/-! ### The right-module ∞-operad `RM^⊗` (Definition 4.2.1.7, Variant 4.2.1.36) -/

abbrev RMObj : Type u := Σ M : FinitePointed.{u}, ULift.{u} (Fin M.arity) → Bool

def RMHom (X Y : RMObj.{u}) : Type u :=
  { p : AssocHom X.1 Y.1 //
    ∀ j : ULift.{u} (Fin Y.1.arity),
      (Y.2 j = false → ∀ i : fiber p.1 j, X.2 i.1 = false) ∧
      (Y.2 j = true →
        (∃! i₀ : fiber p.1 j, X.2 i₀.1 = true) ∧
        ∀ i₀ : fiber p.1 j, X.2 i₀.1 = true → ∀ i : fiber p.1 j, i ≠ i₀ → (p.2 j).1 i₀ i) }

structure RMCat : Type u where
  val : RMObj.{u}

instance : SmallCategory RMCat.{u} where
  Hom X Y := RMHom X.val Y.val
  id X := ⟨assocId X.val.1, fun j ↦ by
    constructor
    · intro hf i
      have hi : i.1 = j := Option.some.inj i.2
      rwa [hi]
    · intro ht
      refine ⟨⟨⟨j, rfl⟩, ht, fun y _ ↦ Subtype.ext (Option.some.inj y.2)⟩, ?_⟩
      intro i₀ _ i hne
      exact (hne (Subtype.ext (Option.some.inj (i.2.trans i₀.2.symm)))).elim⟩
  comp {X Y Z} f g := ⟨assocComp f.1 g.1, fun c ↦ by
    constructor
    · intro hf a
      let m := mid f.1.1 g.1.1 a
      have hma : m.2.1 = a.1 := by
        dsimp only [m, mid]; split
        · rename_i hn; have ha : g.1.1.toFun (f.1.1.toFun (some a.1)) = some c := a.2
          rw [hn, g.1.1.map_point] at ha; cases ha
        · rfl
      have hxf := (f.2 m.1.1).1 ((g.2 c).1 hf m.1) m.2
      rwa [hma] at hxf
    · intro ht
      obtain ⟨⟨b₀, hb₀t, hb₀u⟩, hb₀min⟩ := (g.2 c).2 ht
      obtain ⟨⟨a₀, ha₀t, ha₀u⟩, ha₀min⟩ := (f.2 b₀.1).2 hb₀t
      have ha₀_comp : (f.1.1 ≫ g.1.1).toFun (some a₀.1) = some c := by
        change g.1.1.toFun (f.1.1.toFun (some a₀.1)) = some c
        rw [a₀.2, b₀.2]
      let a₀' : fiber (f.1.1 ≫ g.1.1) c := ⟨a₀.1, ha₀_comp⟩
      have hmid0 : mid f.1.1 g.1.1 a₀' = ⟨b₀, a₀⟩ := mid_eq f.1.1 g.1.1 a₀' b₀.1 a₀.2
      have huniq : ∀ a : fiber (f.1.1 ≫ g.1.1) c, X.val.2 a.1 = true → a = a₀' := by
        intro a hat
        let m := mid f.1.1 g.1.1 a
        have hm1 : Y.val.2 m.1.1 = true := by
          cases hy : Y.val.2 m.1.1 with
          | true => rfl
          | false =>
            have hxf := (f.2 m.1.1).1 hy m.2
            have hma : m.2.1 = a.1 := by
              dsimp only [m, mid]; split
              · rename_i hn; have ha : g.1.1.toFun (f.1.1.toFun (some a.1)) = some c := a.2
                rw [hn, g.1.1.map_point] at ha; cases ha
              · rfl
            rw [hma, hat] at hxf; cases hxf
        have hmb : m.1 = b₀ := hb₀u m.1 hm1
        have hma : m.2.1 = a.1 := by
          dsimp only [m, mid]; split
          · rename_i hn; have ha : g.1.1.toFun (f.1.1.toFun (some a.1)) = some c := a.2
            rw [hn, g.1.1.map_point] at ha; cases ha
          · rfl
        have hrec : ∀ {x y : fiber g.1.1 c} (h : x = y) (ax : fiber f.1.1 x.1),
            X.val.2 ax.1 = true → y = b₀ → ax.1 = a₀.1 := by
          rintro x _ rfl ax hxt rfl
          exact congrArg Subtype.val (ha₀u ax hxt)
        exact Subtype.ext (hma.symm.trans (hrec hmb m.2 (hma.symm ▸ hat) rfl))
      refine ⟨⟨a₀', ha₀t, huniq⟩, ?_⟩
      intro i₀ hi₀ i hne
      have hi₀eq : i₀ = a₀' := huniq i₀ hi₀
      subst hi₀eq
      dsimp only [assocComp, assocLex]
      rw [hmid0]
      let mi := mid f.1.1 g.1.1 i
      by_cases hmb : mi.1 = b₀
      · refine Or.inr ⟨hmb.symm, ?_⟩
        have hrec : ∀ {x : fiber g.1.1 c} (h : x = b₀) (ax : fiber f.1.1 x.1),
            ax.1 ≠ a₀.1 → (f.1.2 x.1).1 (h.symm ▸ a₀) ax := by
          rintro _ rfl ax hax
          exact ha₀min a₀ ha₀t ax (fun he ↦ hax (congrArg Subtype.val he))
        have hmi : mi.2.1 = i.1 := by
          dsimp only [mi, mid]; split
          · rename_i hn; have ha : g.1.1.toFun (f.1.1.toFun (some i.1)) = some c := i.2
            rw [hn, g.1.1.map_point] at ha; cases ha
          · rfl
        exact hrec hmb mi.2 (fun he ↦ hne (Subtype.ext (hmi.symm.trans he)))
      · exact Or.inl (hb₀min b₀ hb₀t mi.1 hmb)⟩
  id_comp {X Y} f := by
    let f' : AssocCat.mk X.val.1 ⟶ AssocCat.mk Y.val.1 := f.1
    exact Subtype.ext (Category.id_comp f')
  comp_id {X Y} f := by
    let f' : AssocCat.mk X.val.1 ⟶ AssocCat.mk Y.val.1 := f.1
    exact Subtype.ext (Category.comp_id f')
  assoc {W X Y Z} f g h := by
    let f' : AssocCat.mk W.val.1 ⟶ AssocCat.mk X.val.1 := f.1
    let g' : AssocCat.mk X.val.1 ⟶ AssocCat.mk Y.val.1 := g.1
    let h' : AssocCat.mk Y.val.1 ⟶ AssocCat.mk Z.val.1 := h.1
    exact Subtype.ext (Category.assoc f' g' h')

def assocToRM : AssocCat.{u} ⥤ RMCat.{u} where
  obj M := ⟨⟨M.obj, fun _ ↦ false⟩⟩
  map f := ⟨f, fun _ ↦ ⟨fun _ _ ↦ rfl, fun h ↦ by cases h⟩⟩

def rmForget : RMCat.{u} ⥤ FinitePointed.{u} where
  obj X := X.val.1
  map f := f.1.1

def RM : SSet.{u} := nerve RMCat.{u}

def pRM : RM.{u} ⟶ FinitePointed.nerve.{u} := nerveMap rmForget.{u}

def incAssocRM : Assoc.{u} ⟶ RM.{u} := nerveMap assocToRM.{u}

/-! ### Universe lifting isomorphism on `FinitePointed.nerve` -/

abbrev liftFin : FinitePointed.{u} ⥤ FinitePointed.{u + 1} where
  obj M := ⟨M.arity⟩
  map f := ⟨fun x ↦ match x with
    | none => none
    | some i => (f.toFun (some ⟨i.down⟩)).map fun j ↦ ⟨j.down⟩, rfl⟩
  map_id M := by
    apply Pointed.Hom.ext; funext x; cases x <;> rfl
  map_comp {M N P} f g := by
    apply Pointed.Hom.ext; funext x
    cases x with
    | none => rfl
    | some i =>
      change ((g.toFun (f.toFun (some ⟨i.down⟩))).map (fun j : ULift.{u} (Fin P.arity) ↦
        (⟨j.down⟩ : ULift.{u + 1} (Fin P.arity)))) =
        match (f.toFun (some ⟨i.down⟩)).map (fun j : ULift.{u} (Fin N.arity) ↦
          (⟨j.down⟩ : ULift.{u + 1} (Fin N.arity))) with
        | none => none
        | some k => (g.toFun (some ⟨k.down⟩)).map (fun j : ULift.{u} (Fin P.arity) ↦
          (⟨j.down⟩ : ULift.{u + 1} (Fin P.arity)))
      cases h : f.toFun (some ⟨i.down⟩) with
      | none =>
        have hg : g.toFun none = none := g.map_point
        rw [hg]; rfl
      | some j => rfl

abbrev unliftFin : FinitePointed.{u + 1} ⥤ FinitePointed.{u} where
  obj M := ⟨M.arity⟩
  map f := ⟨fun x ↦ match x with
    | none => none
    | some i => (f.toFun (some ⟨i.down⟩)).map fun j ↦ ⟨j.down⟩, rfl⟩
  map_id M := by
    apply Pointed.Hom.ext; funext x; cases x <;> rfl
  map_comp {M N P} f g := by
    apply Pointed.Hom.ext; funext x
    cases x with
    | none => rfl
    | some i =>
      change ((g.toFun (f.toFun (some ⟨i.down⟩))).map (fun j : ULift.{u + 1} (Fin P.arity) ↦
        (⟨j.down⟩ : ULift.{u} (Fin P.arity)))) =
        match (f.toFun (some ⟨i.down⟩)).map (fun j : ULift.{u + 1} (Fin N.arity) ↦
          (⟨j.down⟩ : ULift.{u} (Fin N.arity))) with
        | none => none
        | some k => (g.toFun (some ⟨k.down⟩)).map (fun j : ULift.{u + 1} (Fin P.arity) ↦
          (⟨j.down⟩ : ULift.{u} (Fin P.arity)))
      cases h : f.toFun (some ⟨i.down⟩) with
      | none =>
        have hg : g.toFun none = none := g.map_point
        rw [hg]; rfl
      | some j => rfl

theorem liftFin_unliftFin {n : ℕ} (c : ComposableArrows FinitePointed.{u + 1} n) :
    (c ⋙ unliftFin.{u}) ⋙ liftFin.{u} = c := by
  refine CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) (h_map := fun i j h ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  apply Pointed.Hom.ext; funext x
  cases x with
  | none => exact (c.map h).map_point.symm
  | some a =>
    change ((c.map h).toFun (some a) |>.map (fun j : ULift.{u + 1} (Fin _) ↦
      (⟨j.down⟩ : ULift.{u} (Fin _))) |>.map (fun j : ULift.{u} (Fin _) ↦
      (⟨j.down⟩ : ULift.{u + 1} (Fin _)))) = (c.map h).toFun (some a)
    cases (c.map h).toFun (some a) <;> rfl

theorem unliftFin_liftFin {n : ℕ} (c : ComposableArrows FinitePointed.{u} n) :
    (c ⋙ liftFin.{u}) ⋙ unliftFin.{u} = c := by
  refine CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) (h_map := fun i j h ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  apply Pointed.Hom.ext; funext x
  cases x with
  | none => exact (c.map h).map_point.symm
  | some a =>
    change ((c.map h).toFun (some a) |>.map (fun j : ULift.{u} (Fin _) ↦
      (⟨j.down⟩ : ULift.{u + 1} (Fin _))) |>.map (fun j : ULift.{u + 1} (Fin _) ↦
      (⟨j.down⟩ : ULift.{u} (Fin _)))) = (c.map h).toFun (some a)
    cases (c.map h).toFun (some a) <;> rfl

def uliftFinIso :
    FinitePointed.nerve.{u + 1} ≅
      (SSet.uliftFunctor.{u + 1, u}).obj FinitePointed.nerve.{u} :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun c ↦ ULift.up (c ⋙ unliftFin.{u})
      invFun := fun c ↦ c.down ⋙ liftFin.{u}
      left_inv := fun c ↦ liftFin_unliftFin c
      right_inv := fun c ↦ ULift.ext (unliftFin_liftFin c.down) })
    (fun _ ↦ by apply ConcreteCategory.hom_ext; intro c; rfl)

/-! ### `Cat_∞^×` (Construction 2.4.1.4) and `Cat_∞(𝒦)^⊗` (Notation 4.8.1.2) -/

abbrev GammaObj : Type (u + 1) :=
  Σ X : FinitePointed.{u + 1}, Set (ULift.{u + 1} (Fin X.arity))

structure GammaCat : Type (u + 1) where
  val : GammaObj.{u}

instance : SmallCategory GammaCat.{u} where
  Hom A B := { f : A.val.1 ⟶ B.val.1 // ∀ x y, f.toFun (some x) = some y → y ∈ B.val.2 → x ∈ A.val.2 }
  id A := ⟨𝟙 A.val.1, fun _ _ h hy ↦ (Option.some.inj h).symm ▸ hy⟩
  comp f g := ⟨f.1 ≫ g.1, by
    intro x z h hz
    change g.1.toFun (f.1.toFun (some x)) = some z at h
    cases he : f.1.toFun (some x) with
    | none => rw [he, g.1.map_point] at h; cases h
    | some y => rw [he] at h; exact f.2 x y he (g.2 y z h hz)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

def pGamma : GammaCat.{u} ⥤ FinitePointed.{u + 1} where
  obj A := A.val.1
  map f := f.1

def sGamma : FinitePointed.{u + 1} ⥤ GammaCat.{u} where
  obj X := ⟨⟨X, Set.univ⟩⟩
  map f := ⟨f, fun _ _ _ _ ↦ trivial⟩

abbrev gammaPB {d : SimplexCategory} (σ : SSet.stdSimplex.obj d ⟶ FinitePointed.nerve.{u + 1}) :
    SSet.{u + 1} :=
  explicitPullback σ (nerveMap pGamma.{u})

def gammaPBMap {d₁ d₂ : SimplexCategory} (α : d₂ ⟶ d₁)
    (σ : SSet.stdSimplex.obj d₁ ⟶ FinitePointed.nerve.{u + 1}) :
    gammaPB (SSet.stdSimplex.map α ≫ σ) ⟶ gammaPB σ where
  app m := TypeCat.ofHom fun p ↦ ⟨((SSet.stdSimplex.map α).app m p.1.1, p.1.2), p.2⟩
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro p; rfl

abbrev CatTildeTimes : SSet.{u + 1} where
  obj d := Σ σ : SSet.stdSimplex.obj d.unop ⟶ FinitePointed.nerve.{u + 1},
    gammaPB σ ⟶ catInfinity.{u}
  map α := TypeCat.ofHom fun v ↦ ⟨SSet.stdSimplex.map α.unop ≫ v.1, gammaPBMap α.unop v.1 ≫ v.2⟩
  map_id d := by
    have haux : ∀ {σ₁ σ₂ : SSet.stdSimplex.obj d.unop ⟶ FinitePointed.nerve.{u + 1}}
        (h : σ₁ = σ₂) (F₁ : gammaPB σ₁ ⟶ catInfinity.{u}) (F₂ : gammaPB σ₂ ⟶ catInfinity.{u}),
        (∀ m (p : (gammaPB σ₁).obj m), F₁.app m p = F₂.app m ⟨p.1, h ▸ p.2⟩) →
        (⟨σ₁, F₁⟩ : Σ σ, gammaPB σ ⟶ catInfinity.{u}) = ⟨σ₂, F₂⟩ := by
      rintro σ _ rfl F₁ F₂ hF
      congr 1; apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p
      exact hF m p
    apply ConcreteCategory.hom_ext; intro ⟨σ, F⟩
    refine haux (by rw [unop_id, CategoryTheory.Functor.map_id, Category.id_comp]) _ _ fun m p ↦ ?_
    change F.app m ⟨((SSet.stdSimplex.map (𝟙 d.unop)).app m p.1.1, p.1.2), p.2⟩ = F.app m _
    congr 1; apply Subtype.ext; apply Prod.ext
    · dsimp only; rw [CategoryTheory.Functor.map_id]; rfl
    · rfl
  map_comp {d₁ d₂ d₃} α β := by
    have haux : ∀ {σ₁ σ₂ : SSet.stdSimplex.obj d₃.unop ⟶ FinitePointed.nerve.{u + 1}}
        (h : σ₁ = σ₂) (F₁ : gammaPB σ₁ ⟶ catInfinity.{u}) (F₂ : gammaPB σ₂ ⟶ catInfinity.{u}),
        (∀ m (p : (gammaPB σ₁).obj m), F₁.app m p = F₂.app m ⟨p.1, h ▸ p.2⟩) →
        (⟨σ₁, F₁⟩ : Σ σ, gammaPB σ ⟶ catInfinity.{u}) = ⟨σ₂, F₂⟩ := by
      rintro σ _ rfl F₁ F₂ hF
      congr 1; apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p
      exact hF m p
    apply ConcreteCategory.hom_ext; intro ⟨σ, F⟩
    refine haux (by rw [unop_comp, CategoryTheory.Functor.map_comp, Category.assoc]; rfl) _ _ fun _ _ ↦ rfl

def pCatTildeTimes : CatTildeTimes.{u} ⟶ FinitePointed.nerve.{u + 1} where
  app _ := TypeCat.ofHom fun v ↦ SSet.yonedaEquiv v.1
  naturality _ _ α := by
    apply ConcreteCategory.hom_ext; intro ⟨σ, F⟩
    change SSet.yonedaEquiv (SSet.stdSimplex.map α.unop ≫ σ) =
      FinitePointed.nerve.map α (SSet.yonedaEquiv σ)
    rw [← SSet.yonedaEquiv_naturality]; rfl

def catTildeProj : CatTildeTimes.{u} ⟶ catInfinity.{u} where
  app d := TypeCat.ofHom fun v ↦
    let sec : SSet.stdSimplex.obj d.unop ⟶ gammaPB v.1 :=
      explicitPullbackLift (𝟙 _) (v.1 ≫ nerveMap sGamma.{u}) (by
        ext m c; rfl)
    SSet.yonedaEquiv (sec ≫ v.2)
  naturality _ _ α := by
    apply ConcreteCategory.hom_ext; intro ⟨σ, F⟩
    change SSet.yonedaEquiv _ = catInfinity.map α (SSet.yonedaEquiv _)
    rw [show catInfinity.map α = catInfinity.map α.unop.op from rfl, SSet.yonedaEquiv_naturality]
    congr 1

def productConeFunctor (N : FinitePointed.{u + 1}) (S : Set (ULift.{u + 1} (Fin N.arity))) :
    Join (Discrete PUnit.{u + 2}) (Discrete { i : ULift.{u + 1} (Fin N.arity) // i ∈ S }) ⥤
      GammaCat.{u} :=
  Join.mkFunctor
    { obj := fun _ ↦ ⟨⟨N, S⟩⟩
      map := fun _ ↦ 𝟙 _ }
    { obj := fun i ↦ ⟨⟨N, {i.as.1}⟩⟩
      map := fun {i j} f ↦ eqToHom
        (congrArg (fun x : { i : ULift.{u + 1} (Fin N.arity) // i ∈ S } ↦
          (⟨⟨N, {x.1}⟩⟩ : GammaCat.{u})) (Discrete.eq_of_hom f))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ by simp }
    { app := fun p ↦ ⟨𝟙 N, fun x y h hy ↦ by
        have hxy : x = y := Option.some.inj h
        subst hxy
        exact (Set.mem_singleton_iff.mp hy).symm ▸ p.2.as.2⟩
      naturality := fun p q fg ↦ by
        rcases p with ⟨⟨p₁⟩, ⟨⟨i, hi⟩⟩⟩
        rcases q with ⟨⟨q₁⟩, ⟨⟨j, hj⟩⟩⟩
        rcases fg with ⟨_, f⟩
        have h : (⟨i, hi⟩ : { x // x ∈ S }) = ⟨j, hj⟩ := Discrete.eq_of_hom f
        cases h
        exact Subtype.ext ((Category.id_comp _).trans (Category.comp_id _).symm) }

theorem productConeFunctor_comp_pGamma (N : FinitePointed.{u + 1})
    (S : Set (ULift.{u + 1} (Fin N.arity))) :
    productConeFunctor N S ⋙ pGamma = (CategoryTheory.Functor.const _).obj N := by
  refine CategoryTheory.Functor.ext (h_obj := fun x ↦ by cases x <;> rfl)
    (h_map := fun x y f ↦ ?_)
  cases f with
  | left _ _ _ => rfl
  | right a b f' =>
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    have h : a = b := Discrete.eq_of_hom f'
    subst h
    rfl
  | edge _ _ => rfl

theorem nerveEdge_δ1 {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) :
    SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ nerveEdge f =
      SSet.const (ComposableArrows.mk₀ X) := by
  apply SSet.yonedaEquiv.injective
  rw [← SSet.yonedaEquiv_naturality]
  let lhs : ComposableArrows C 0 :=
    (nerve C).map (SimplexCategory.δ 1).op (SSet.yonedaEquiv (nerveEdge f))
  let rhs : ComposableArrows C 0 :=
    SSet.yonedaEquiv (SSet.const (ComposableArrows.mk₀ X) : (Δ[0] : SSet) ⟶ nerve C)
  change lhs = rhs
  have hobj : ∀ k, lhs.obj k = rhs.obj k := fun k ↦ by fin_cases k; rfl
  refine CategoryTheory.Functor.ext hobj fun k l h ↦ ?_
  fin_cases k; fin_cases l
  have h1 : h = 𝟙 _ := Subsingleton.elim _ _
  subst h1
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem yonedaEquiv_nerveEdge {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) :
    SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f :=
  Equiv.apply_symm_apply _ _

def unitToNervePUnit : (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete PUnit.{u + 2}) :=
  SSet.const (ComposableArrows.mk₀ ⟨PUnit.unit⟩)

def isProductVertex (v : CatTildeTimes.{u} _⦋0⦌) : Prop :=
  let N : FinitePointed.{u + 1} := (SSet.yonedaEquiv v.1).obj 0
  ∀ S : Set (ULift.{u + 1} (Fin N.arity)),
    let K : SSet.{u + 1} := nerve (Discrete { i : ULift.{u + 1} (Fin N.arity) // i ∈ S })
    let toPB : nerve (Join (Discrete PUnit.{u + 2})
        (Discrete { i : ULift.{u + 1} (Fin N.arity) // i ∈ S })) ⟶ gammaPB v.1 :=
      explicitPullbackLift
        (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))))
        (nerveMap (productConeFunctor N S))
        (by
          rw [SSet.const_comp, ← SSet.yonedaEquiv_comp, Category.id_comp]
          have hcomp : nerveMap (productConeFunctor N S) ≫ nerveMap pGamma.{u} =
              nerveMap ((CategoryTheory.Functor.const _).obj N) := by
            rw [← productConeFunctor_comp_pGamma N S]; rfl
          rw [hcomp]
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro c
          refine CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) (h_map := fun i j h ↦ ?_)
          change (SSet.yonedaEquiv v.1).map (𝟙 (0 : Fin 1)) = 𝟙 N
          exact CategoryTheory.Functor.map_id (SSet.yonedaEquiv v.1) 0)
    let cone : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ catInfinity.{u} :=
      simplicialJoinBifunctor.map (unitToNervePUnit, 𝟙 K) ≫
        (nerveJoinIso (Discrete PUnit.{u + 2})
          (Discrete { i : ULift.{u + 1} (Fin N.arity) // i ∈ S })).inv ≫
        toPB ≫ v.2
    IsLimitDiagram cone

def CatTimes : CatTildeTimes.{u}.Subcomplex :=
  fullSubcategory CatTildeTimes.{u} fun v ↦ isProductVertex (HomotopyCategory.objEquiv v)

def catTimesVertexCat (v : CatTildeTimes.{u} _⦋0⦌)
    (i : ULift.{u + 1} (Fin ((SSet.yonedaEquiv v.1).obj 0).arity)) : SmallQuasicategory.{u} :=
  let N := (SSet.yonedaEquiv v.1).obj 0
  let pt : (gammaPB v.1) _⦋0⦌ :=
    ⟨(SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})),
      ComposableArrows.mk₀ (⟨⟨N, {i}⟩⟩ : GammaCat.{u})), by
      change SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}) ≫ v.1) = _
      rw [Category.id_comp]
      let f₁ : ComposableArrows FinitePointed.{u + 1} 0 := SSet.yonedaEquiv v.1
      let f₂ : ComposableArrows FinitePointed.{u + 1} 0 :=
        (nerveMap pGamma.{u}).app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨⟨N, {i}⟩⟩ : GammaCat.{u}))
      change f₁ = f₂
      have hobj : ∀ k, f₁.obj k = f₂.obj k := fun k ↦ by fin_cases k; rfl
      refine CategoryTheory.Functor.ext hobj fun k l h ↦ ?_
      fin_cases k; fin_cases l
      have h1 : h = 𝟙 _ := Subsingleton.elim _ _
      subst h1
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, eqToHom_trans, eqToHom_refl]⟩
  catInfinity.vertexEquiv (v.2.app (op ⦋0⦌) pt)

abbrev catTimesEdgePB (e : CatTildeTimes.{u} _⦋1⦌)
    (j : ULift.{u + 1} (Fin ((SSet.yonedaEquiv e.1).obj 1).arity)) :
    (Δ[1] : SSet.{u + 1}) ⟶ gammaPB e.1 :=
  let α : (SSet.yonedaEquiv e.1).obj 0 ⟶ (SSet.yonedaEquiv e.1).obj 1 :=
    (SSet.yonedaEquiv e.1).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  let S : Set (ULift.{u + 1} (Fin ((SSet.yonedaEquiv e.1).obj 0).arity)) :=
    { i | α.toFun (some i) = some j }
  let gHom : (⟨⟨(SSet.yonedaEquiv e.1).obj 0, S⟩⟩ : GammaCat.{u}) ⟶
      ⟨⟨(SSet.yonedaEquiv e.1).obj 1, {j}⟩⟩ :=
    ⟨α, fun x y h hy ↦ by rw [Set.mem_singleton_iff.mp hy] at h; exact h⟩
  explicitPullbackLift (𝟙 (Δ[1] : SSet.{u + 1})) (nerveEdge gHom) (by
    apply SSet.yonedaEquiv.injective
    rw [Category.id_comp, SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge]
    let f₁ : ComposableArrows FinitePointed.{u + 1} 1 := SSet.yonedaEquiv e.1
    let f₂ : ComposableArrows FinitePointed.{u + 1} 1 :=
      (nerveMap pGamma.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ gHom)
    change f₁ = f₂
    have hobj : ∀ k, f₁.obj k = f₂.obj k := fun k ↦ by fin_cases k <;> rfl
    refine CategoryTheory.Functor.ext hobj fun k l h ↦ ?_
    fin_cases k <;> fin_cases l
    · have h1 : h = 𝟙 _ := Subsingleton.elim _ _
      subst h1
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, eqToHom_trans, eqToHom_refl]
    · have h1 : h = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _
      subst h1; rfl
    · cases Nat.not_le.mpr (by decide : 0 < 1) (leOfHom h)
    · have h1 : h = 𝟙 _ := Subsingleton.elim _ _
      subst h1
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, eqToHom_trans, eqToHom_refl])

def catTimesEdgeFunctor (e : CatTildeTimes.{u} _⦋1⦌)
    (j : ULift.{u + 1} (Fin ((SSet.yonedaEquiv e.1).obj 1).arity)) :
    let edgePB := catTimesEdgePB e j
    let C := catInfinity.vertexEquiv ((edgePB ≫ e.2).app (op ⦋0⦌)
      (SSet.yonedaEquiv (SSet.stdSimplex.δ 1)))
    let D := catInfinity.vertexEquiv ((edgePB ≫ e.2).app (op ⦋0⦌)
      (SSet.yonedaEquiv (SSet.stdSimplex.δ 0)))
    C.1 ⟶ D.1 :=
  let edgePB := catTimesEdgePB e j
  catInfinity.edgeEquiv _ _ ⟨edgePB ≫ e.2, by
    constructor
    · change catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ edgePB ≫ e.2)) = _
      rw [SSet.yonedaEquiv_comp]
    · change catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ edgePB ≫ e.2)) = _
      rw [SSet.yonedaEquiv_comp]⟩

def preservesColimitsSeparately (𝒦 : ObjectProperty SSet.{u}) (e : CatTildeTimes.{u} _⦋1⦌) : Prop :=
  let N₀ := (SSet.yonedaEquiv e.1).obj 0
  let N₁ := (SSet.yonedaEquiv e.1).obj 1
  let α : N₀ ⟶ N₁ := (SSet.yonedaEquiv e.1).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  ∀ j : ULift.{u + 1} (Fin N₁.arity),
    let S : Set (ULift.{u + 1} (Fin N₀.arity)) := { i | α.toFun (some i) = some j }
    let edgePB := catTimesEdgePB e j
    let Xprod := catInfinity.vertexEquiv ((edgePB ≫ e.2).app (op ⦋0⦌)
      (SSet.yonedaEquiv (SSet.stdSimplex.δ 1)))
    let Yj := catInfinity.vertexEquiv ((edgePB ≫ e.2).app (op ⦋0⦌)
      (SSet.yonedaEquiv (SSet.stdSimplex.δ 0)))
    let η : Xprod.1 ⟶ Yj.1 := catTimesEdgeFunctor e j
    let c0 : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 1
    let prPB (i : { x : ULift.{u + 1} (Fin N₀.arity) // x ∈ S }) :
        (Δ[1] : SSet.{u + 1}) ⟶ gammaPB e.1 :=
      let prHom : (⟨⟨N₀, S⟩⟩ : GammaCat.{u}) ⟶ ⟨⟨N₀, {i.1}⟩⟩ :=
        ⟨𝟙 N₀, fun x y h hy ↦ by rw [Option.some.inj h, Set.mem_singleton_iff.mp hy]; exact i.2⟩
      explicitPullbackLift (SSet.stdSimplex.map c0) (nerveEdge prHom) (by
        apply SSet.yonedaEquiv.injective
        rw [← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, yonedaEquiv_nerveEdge]
        let f₁ : ComposableArrows FinitePointed.{u + 1} 1 :=
          FinitePointed.nerve.map c0.op (SSet.yonedaEquiv e.1)
        let f₂ : ComposableArrows FinitePointed.{u + 1} 1 :=
          (nerveMap pGamma.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ prHom)
        change f₁ = f₂
        have hobj : ∀ k, f₁.obj k = f₂.obj k := fun k ↦ by fin_cases k <;> rfl
        refine CategoryTheory.Functor.ext hobj fun k l h ↦ ?_
        fin_cases k <;> fin_cases l
        · have h1 : h = 𝟙 _ := Subsingleton.elim _ _
          subst h1
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, eqToHom_trans, eqToHom_refl]
        · have h1 : h = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _
          subst h1
          have hmap : f₁.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = 𝟙 N₀ :=
            CategoryTheory.Functor.map_id
              (SSet.yonedaEquiv e.1 : ComposableArrows FinitePointed.{u + 1} 1) 0
          exact hmap.trans rfl
        · cases Nat.not_le.mpr (by decide : 0 < 1) (leOfHom h)
        · have h1 : h = 𝟙 _ := Subsingleton.elim _ _
          subst h1
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, eqToHom_trans, eqToHom_refl])
    let XiCat (i : { x : ULift.{u + 1} (Fin N₀.arity) // x ∈ S }) : SmallQuasicategory.{u} :=
      catInfinity.vertexEquiv ((prPB i ≫ e.2).app (op ⦋0⦌)
        (SSet.yonedaEquiv (SSet.stdSimplex.δ 0)))
    let projEdge (i : { x : ULift.{u + 1} (Fin N₀.arity) // x ∈ S }) :
        Xprod.1 ⟶ (XiCat i).1 :=
      catInfinity.edgeEquiv Xprod (XiCat i) ⟨prPB i ≫ e.2, by
        constructor
        · change catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ prPB i ≫ e.2)) =
            catInfinity.vertexEquiv ((edgePB ≫ e.2).app (op ⦋0⦌)
              (SSet.yonedaEquiv (SSet.stdSimplex.δ 1)))
          rw [SSet.yonedaEquiv_comp]
          congr 1
          change e.2.app (op ⦋0⦌) ((prPB i).app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ 1))) =
            e.2.app (op ⦋0⦌) (edgePB.app (op ⦋0⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ 1)))
          congr 1; apply Subtype.ext; apply Prod.ext
          · change (SSet.stdSimplex.map c0).app (op ⦋0⦌)
                (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 1))) = _
            rw [← SSet.yonedaEquiv_comp, ← CategoryTheory.Functor.map_comp]
            have hc0 : SimplexCategory.δ 1 ≫ c0 = SimplexCategory.δ 1 := by
              ext k; fin_cases k; rfl
            rw [hc0]; rfl
          · change (nerveEdge _).app (op ⦋0⦌)
                (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 1))) =
              (nerveEdge _).app (op ⦋0⦌)
                (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 1)))
            rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, nerveEdge_δ1, nerveEdge_δ1]
        · change catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ prPB i ≫ e.2)) = _
          rw [SSet.yonedaEquiv_comp]⟩
    let Xi (i : { x : ULift.{u + 1} (Fin N₀.arity) // x ∈ S }) : SSet.{u} := (XiCat i).1
    ∀ (eqv : (∏ᶜ Xi) ⟶ Xprod.1),
      IsCategoricalEquivalence eqv →
      (∀ i, AreHomotopic (eqv ≫ projEdge i) (Pi.π Xi i)) →
      ∀ (i₀ : { x : ULift.{u + 1} (Fin N₀.arity) // x ∈ S })
        (pts : ∀ i : { x : ULift.{u + 1} (Fin N₀.arity) // x ∈ S }, (Xi i) _⦋0⦌),
        let slice : Xi i₀ ⟶ ∏ᶜ Xi :=
          Pi.lift fun i ↦ if h : i = i₀ then eqToHom (by rw [h]) else
            SSet.const (pts i)
        PreservesColimitsIndexedBy 𝒦 (slice ≫ eqv ≫ η)

def CatK (𝒦 : ObjectProperty SSet.{u}) : (CatTimes.{u} : SSet.{u + 1}).Subcomplex where
  obj d := { σ |
    (∀ v : ⦋0⦌ ⟶ d.unop,
      let v0 := CatTildeTimes.map v.op σ.1
      ∀ i : ULift.{u + 1} (Fin ((SSet.yonedaEquiv v0.1).obj 0).arity),
        AdmitsColimitsIndexedBy 𝒦 (catTimesVertexCat v0 i).1) ∧
    (∀ e : ⦋1⦌ ⟶ d.unop,
      preservesColimitsSeparately 𝒦 (CatTildeTimes.map e.op σ.1)) }
  map α _ hσ := ⟨fun v ↦ hσ.1 (v ≫ α.unop), fun e ↦ hσ.2 (e ≫ α.unop)⟩

def pCatK (𝒦 : ObjectProperty SSet.{u}) :
    (CatK 𝒦 : SSet.{u + 1}) ⟶ FinitePointed.nerve.{u + 1} :=
  (CatK 𝒦).ι ≫ CatTimes.ι ≫ pCatTildeTimes

def catKProj (𝒦 : ObjectProperty SSet.{u}) :
    (CatK 𝒦 : SSet.{u + 1}) ⟶ catInfinity.{u} :=
  (CatK 𝒦).ι ≫ CatTimes.ι ≫ catTildeProj

/-! ### `Mod_R(𝒟)^⊗` (Construction 3.3.3.1, Definition 3.3.3.8, Definition 4.5.1.1) -/

def SemiInertObj : Type (u + 1) :=
  { p : Σ (M N : FinitePointed.{u + 1}), M ⟶ N //
    ∀ j : ULift.{u + 1} (Fin p.2.1.arity), Subsingleton (fiber p.2.2 j) }

structure SemiInertCat : Type (u + 1) where
  val : SemiInertObj.{u}

instance : SmallCategory SemiInertCat.{u} where
  Hom A B := { fg : (A.val.1.1 ⟶ B.val.1.1) × (A.val.1.2.1 ⟶ B.val.1.2.1) //
    A.val.1.2.2 ≫ fg.2 = fg.1 ≫ B.val.1.2.2 }
  id A := ⟨(𝟙 A.val.1.1, 𝟙 A.val.1.2.1), by simp⟩
  comp f g := ⟨(f.1.1 ≫ g.1.1, f.1.2 ≫ g.1.2), by
    rw [← Category.assoc, f.2, Category.assoc, g.2, Category.assoc]⟩
  id_comp f := Subtype.ext (Prod.ext (Category.id_comp _) (Category.id_comp _))
  comp_id f := Subtype.ext (Prod.ext (Category.comp_id _) (Category.comp_id _))
  assoc f g h := Subtype.ext (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _))

def semiInertE0 : SemiInertCat.{u} ⥤ FinitePointed.{u + 1} where
  obj A := A.val.1.1
  map f := f.1.1

def semiInertE1 : SemiInertCat.{u} ⥤ FinitePointed.{u + 1} where
  obj A := A.val.1.2.1
  map f := f.1.2

def nullPointed (M N : FinitePointed.{u + 1}) : M ⟶ N :=
  ⟨fun _ ↦ none, rfl⟩

def semiInertNull : (FinitePointed.{u + 1} × FinitePointed.{u + 1}) ⥤ SemiInertCat.{u} where
  obj p := ⟨⟨⟨p.1, p.2, nullPointed p.1 p.2⟩, fun _ ↦
    ⟨fun a _ ↦ False.elim (by cases a.2)⟩⟩⟩
  map fg := ⟨(fg.1, fg.2), by
    apply Pointed.Hom.ext; funext x
    change fg.2.toFun none = none
    exact fg.2.map_point⟩

def inertFin {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i

def inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inertFin f) ∧
    IsCocartesianEdge p e

abbrev semiInertPB {d : SimplexCategory} (σ : SSet.stdSimplex.obj d ⟶ FinitePointed.nerve.{u + 1}) :
    SSet.{u + 1} :=
  explicitPullback σ (nerveMap semiInertE0.{u})

def semiInertPBMap {d₁ d₂ : SimplexCategory} (α : d₂ ⟶ d₁)
    (σ : SSet.stdSimplex.obj d₁ ⟶ FinitePointed.nerve.{u + 1}) :
    semiInertPB (SSet.stdSimplex.map α ≫ σ) ⟶ semiInertPB σ where
  app m := TypeCat.ofHom fun p ↦ ⟨((SSet.stdSimplex.map α).app m p.1.1, p.1.2), p.2⟩
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro p; rfl

def nullIntoPB {d : SimplexCategory} (σ : SSet.stdSimplex.obj d ⟶ FinitePointed.nerve.{u + 1}) :
    SSet.stdSimplex.obj d ⊗ FinitePointed.nerve.{u + 1} ⟶ semiInertPB σ :=
  explicitPullbackLift (fst _ _)
    ((σ ⊗ₘ 𝟙 FinitePointed.nerve.{u + 1}) ≫ nerveProdComparison _ _ ≫ nerveMap semiInertNull.{u})
    (by
      apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p
      have hcomp :
          (((σ ⊗ₘ 𝟙 FinitePointed.nerve.{u + 1}) ≫
            nerveProdComparison FinitePointed.{u + 1} FinitePointed.{u + 1} ≫
            nerveMap semiInertNull.{u}) ≫ nerveMap semiInertE0.{u}).app m p =
          ((σ.app m p.1).prod' p.2 ⋙ semiInertNull.{u}) ⋙ semiInertE0.{u} := by
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply,
          HigherToposTheory.nerveProdComparison_app]
        rfl
      rw [hcomp]
      change σ.app m p.1 = _
      refine CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) (h_map := fun i j h ↦ ?_)
      rfl)

def ModOp {D : SSet.{u + 1}} (pD : D ⟶ FinitePointed.nerve.{u + 1})
    (R : FinitePointed.nerve.{u + 1} ⟶ D) : SSet.{u + 1} where
  obj d :=
    { v : Σ σ : SSet.stdSimplex.obj d.unop ⟶ FinitePointed.nerve.{u + 1}, semiInertPB σ ⟶ D //
      v.2 ≫ pD = explicitPullbackSnd _ _ ≫ nerveMap semiInertE1.{u} ∧
      nullIntoPB v.1 ≫ v.2 = snd _ _ ≫ R ∧
      ∀ (i : ⦋0⦌ ⟶ d.unop) (e : (Δ[1] : SSet.{u + 1}) ⟶ semiInertPB (SSet.stdSimplex.map i ≫ v.1)),
        (∃ (M N : FinitePointed.{u + 1}) (f : M ⟶ N),
          e ≫ explicitPullbackSnd _ _ ≫ nerveMap semiInertE0.{u} = nerveEdge f ∧ inertFin f) →
        (∃ (M N : FinitePointed.{u + 1}) (f : M ⟶ N),
          e ≫ explicitPullbackSnd _ _ ≫ nerveMap semiInertE1.{u} = nerveEdge f ∧ inertFin f) →
        inertEdge pD (e ≫ semiInertPBMap i v.1 ≫ v.2) }
  map α := TypeCat.ofHom fun v ↦
    ⟨⟨SSet.stdSimplex.map α.unop ≫ v.1.1, semiInertPBMap α.unop v.1.1 ≫ v.1.2⟩,
      ⟨by
        rw [Category.assoc, v.2.1, ← Category.assoc]
        rfl,
       by
        rw [← Category.assoc]
        have hnull : nullIntoPB (SSet.stdSimplex.map α.unop ≫ v.1.1) ≫
            semiInertPBMap α.unop v.1.1 =
            (SSet.stdSimplex.map α.unop ▷ FinitePointed.nerve.{u + 1}) ≫ nullIntoPB v.1.1 := by
          apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p
          apply Subtype.ext; apply Prod.ext
          · rfl
          · refine CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) (h_map := fun i j h ↦ ?_)
            apply Subtype.ext; apply Prod.ext <;> rfl
        rw [hnull, Category.assoc, v.2.2.1, ← Category.assoc,
          CartesianMonoidalCategory.whiskerRight_snd],
       fun i e h0 h1 ↦ v.2.2.2 (i ≫ α.unop) e h0 h1⟩⟩
  map_id d := by
    have haux : ∀ {σ₁ σ₂ : SSet.stdSimplex.obj d.unop ⟶ FinitePointed.nerve.{u + 1}}
        (h : σ₁ = σ₂) (F₁ : semiInertPB σ₁ ⟶ D) (F₂ : semiInertPB σ₂ ⟶ D),
        (∀ m (p : (semiInertPB σ₁).obj m), F₁.app m p = F₂.app m ⟨p.1, h ▸ p.2⟩) →
        (⟨σ₁, F₁⟩ : Σ σ, semiInertPB σ ⟶ D) = ⟨σ₂, F₂⟩ := by
      rintro σ _ rfl F₁ F₂ hF
      congr 1; apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p
      exact hF m p
    apply ConcreteCategory.hom_ext; intro ⟨⟨σ, F⟩, h⟩
    apply Subtype.ext
    refine haux (by rw [unop_id, CategoryTheory.Functor.map_id, Category.id_comp]) _ _ fun m p ↦ ?_
    change F.app m ⟨((SSet.stdSimplex.map (𝟙 d.unop)).app m p.1.1, p.1.2), p.2⟩ = F.app m _
    congr 1; apply Subtype.ext; apply Prod.ext
    · dsimp only; rw [CategoryTheory.Functor.map_id]; rfl
    · rfl
  map_comp {d₁ d₂ d₃} α β := by
    have haux : ∀ {σ₁ σ₂ : SSet.stdSimplex.obj d₃.unop ⟶ FinitePointed.nerve.{u + 1}}
        (h : σ₁ = σ₂) (F₁ : semiInertPB σ₁ ⟶ D) (F₂ : semiInertPB σ₂ ⟶ D),
        (∀ m (p : (semiInertPB σ₁).obj m), F₁.app m p = F₂.app m ⟨p.1, h ▸ p.2⟩) →
        (⟨σ₁, F₁⟩ : Σ σ, semiInertPB σ ⟶ D) = ⟨σ₂, F₂⟩ := by
      rintro σ _ rfl F₁ F₂ hF
      congr 1; apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p
      exact hF m p
    apply ConcreteCategory.hom_ext; intro ⟨⟨σ, F⟩, h⟩
    apply Subtype.ext
    refine haux (by rw [unop_comp, CategoryTheory.Functor.map_comp, Category.assoc]; rfl) _ _ fun _ _ ↦ rfl

def pModOp {D : SSet.{u + 1}} (pD : D ⟶ FinitePointed.nerve.{u + 1})
    (R : FinitePointed.nerve.{u + 1} ⟶ D) : ModOp pD R ⟶ FinitePointed.nerve.{u + 1} where
  app _ := TypeCat.ofHom fun v ↦ SSet.yonedaEquiv v.1.1
  naturality _ _ α := by
    apply ConcreteCategory.hom_ext; intro ⟨⟨σ, F⟩, _⟩
    change SSet.yonedaEquiv (SSet.stdSimplex.map α.unop ≫ σ) =
      FinitePointed.nerve.map α (SSet.yonedaEquiv σ)
    rw [← SSet.yonedaEquiv_naturality]; rfl

def semiInertId : FinitePointed.{u + 1} ⥤ SemiInertCat.{u} where
  obj M := ⟨⟨⟨M, M, 𝟙 M⟩, fun _ ↦ ⟨fun a b ↦ Subtype.ext (Option.some.inj (a.2.trans b.2.symm))⟩⟩⟩
  map f := ⟨(f, f), by simp⟩

def modForgetToBase {D : SSet.{u + 1}} (pD : D ⟶ FinitePointed.nerve.{u + 1})
    (R : FinitePointed.nerve.{u + 1} ⟶ D) : ModOp pD R ⟶ D where
  app d := TypeCat.ofHom fun v ↦
    let idSec : SSet.stdSimplex.obj d.unop ⟶ semiInertPB v.1.1 :=
      explicitPullbackLift (𝟙 _) (v.1.1 ≫ nerveMap semiInertId.{u}) (by
        ext m c; rfl)
    SSet.yonedaEquiv (idSec ≫ v.1.2)
  naturality _ _ α := by
    apply ConcreteCategory.hom_ext; intro ⟨⟨σ, F⟩, _⟩
    change SSet.yonedaEquiv _ = D.map α (SSet.yonedaEquiv _)
    rw [show D.map α = D.map α.unop.op from rfl, SSet.yonedaEquiv_naturality]
    congr 1

/-! ### `Alg_{O'}(C)^⊗` (Construction 3.2.4.1 & Example 3.2.4.4) -/

def smashNerve : FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveProdComparison _ _ ≫ nerveMap smashFin.{u}

def AlgOp {O C : SSet.{u}} (pO : O ⟶ FinitePointed.nerve.{u})
    (pC : C ⟶ FinitePointed.nerve.{u}) : SSet.{u} where
  obj d :=
    { v : Σ σ : SSet.stdSimplex.obj d.unop ⟶ FinitePointed.nerve.{u},
        SSet.stdSimplex.obj d.unop ⊗ O ⟶ C //
      v.2 ≫ pC = (v.1 ⊗ₘ pO) ≫ smashNerve.{u} ∧
      ∀ (i : ⦋0⦌ ⟶ d.unop) (e : (Δ[1] : SSet.{u}) ⟶ O),
        inertEdge pO e →
        inertEdge pC (lift (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.map i))) e ≫ v.2) }
  map α := TypeCat.ofHom fun v ↦
    ⟨⟨SSet.stdSimplex.map α.unop ≫ v.1.1,
      (SSet.stdSimplex.map α.unop ▷ O) ≫ v.1.2⟩,
      ⟨by
        rw [Category.assoc, v.2.1, ← Category.assoc]
        refine congrArg (· ≫ smashNerve.{u}) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp,
       fun i e he ↦ by
        rw [← Category.assoc]
        have hcomp : lift (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.map i))) e ≫
            SSet.stdSimplex.map α.unop ▷ O =
            lift (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.map (i ≫ α.unop)))) e := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
              CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
              SSet.const_comp]
            rfl
          · simp
        rw [hcomp]
        exact v.2.2 (i ≫ α.unop) e he⟩⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext; intro ⟨⟨σ, F⟩, _⟩
    apply Subtype.ext
    refine Sigma.ext (by simp) (heq_of_eq (by simp [MonoidalCategory.id_whiskerRight]))
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext; intro ⟨⟨σ, F⟩, _⟩
    apply Subtype.ext
    refine Sigma.ext (by simp) (heq_of_eq (by
      change (SSet.stdSimplex.map _ ▷ O) ≫ F = _
      simp [MonoidalCategory.comp_whiskerRight]))

def pAlgOp {O C : SSet.{u}} (pO : O ⟶ FinitePointed.nerve.{u})
    (pC : C ⟶ FinitePointed.nerve.{u}) : AlgOp pO pC ⟶ FinitePointed.nerve.{u} where
  app _ := TypeCat.ofHom fun v ↦ SSet.yonedaEquiv v.1.1
  naturality _ _ α := by
    apply ConcreteCategory.hom_ext; intro ⟨⟨σ, F⟩, _⟩
    change SSet.yonedaEquiv (SSet.stdSimplex.map α.unop ≫ σ) =
      FinitePointed.nerve.map α (SSet.yonedaEquiv σ)
    rw [← SSet.yonedaEquiv_naturality]; rfl

def ρMap (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
  ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩

def isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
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
    ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρMap N i) : SSet.{u}),
      (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρMap N i)).ι =
        (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
      HasSimplicialHomotopyInverse φ
  let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inertFin f →
    ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
  let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
    over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
      (∀ i, edgeOver (e i) (ρMap N i) ∧ cocartesian (e i)) → comparison f x y z e
  let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
    (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
      over y N ∧ ∀ i, edgeOver (e i) (ρMap N i) ∧ cocartesian (e i)
  one ∧ two ∧ three

def isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
  F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)

def isMonoidalFunctor {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
  F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)

abbrev overFun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
  overMappingSpace (Over.mk a) (Over.mk p)

abbrev overFunMap {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (overFun a p) _⦋0⦌) : P ⟶ X :=
  lift (𝟙 P) (SSet.stdSimplex.isTerminalObj₀.from P) ≫
    (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p a Δ[0]
      (SSet.yonedaEquiv.symm F)).val

abbrev Alg {P X : SSet.{u}} (s : P ⟶ FinitePointed.nerve.{u})
    (q : X ⟶ FinitePointed.nerve.{u}) : (overFun s q).Subcomplex :=
  fullSubcategory (overFun s q) fun F ↦ isOperadMap s q (overFunMap (HomotopyCategory.objEquiv F))

def m₂ : FinitePointed.obj.{u} 2 ⟶ FinitePointed.obj.{u} 1 :=
  ⟨fun x ↦ x.map (fun _ ↦ ⟨0⟩), rfl⟩

abbrev fiberAt {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (n : ℕ) : SSet.{u} :=
  explicitPullback p (SSet.const (X := (Δ[0] : SSet.{u}))
    (ComposableArrows.mk₀ (FinitePointed.obj.{u} n)))

def tensorPreservesColimits (𝒦 : ObjectProperty SSet.{u}) {C_op : SSet.{u}}
    (pC : C_op ⟶ FinitePointed.nerve.{u}) : Prop :=
  let C := fiberAt pC 1
  let C₂ := fiberAt pC 2
  ∀ (e : C ⊗ C ⟶ C₂) (μ : C ⊗ C ⟶ C)
    (H₀ : (C ⊗ C) ⊗ Δ[1] ⟶ C_op) (H₁ : (C ⊗ C) ⊗ Δ[1] ⟶ C_op) (Hm : (C ⊗ C) ⊗ Δ[1] ⟶ C_op),
    IsCategoricalEquivalence e →
    H₀ ≫ pC = snd _ _ ≫ nerveEdge (ρMap (FinitePointed.obj 2) ⟨0⟩) →
    H₁ ≫ pC = snd _ _ ≫ nerveEdge (ρMap (FinitePointed.obj 2) ⟨1⟩) →
    Hm ≫ pC = snd _ _ ≫ nerveEdge m₂ →
    lift (𝟙 (C ⊗ C)) (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.δ 1))) ≫ H₀ = e ≫ explicitPullbackFst _ _ →
    lift (𝟙 (C ⊗ C)) (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.δ 0))) ≫ H₀ = fst C C ≫ explicitPullbackFst _ _ →
    lift (𝟙 (C ⊗ C)) (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.δ 1))) ≫ H₁ = e ≫ explicitPullbackFst _ _ →
    lift (𝟙 (C ⊗ C)) (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.δ 0))) ≫ H₁ = snd C C ≫ explicitPullbackFst _ _ →
    lift (𝟙 (C ⊗ C)) (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.δ 1))) ≫ Hm = e ≫ explicitPullbackFst _ _ →
    lift (𝟙 (C ⊗ C)) (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.δ 0))) ≫ Hm = μ ≫ explicitPullbackFst _ _ →
    (∀ z : (C ⊗ C) _⦋0⦌,
      IsCocartesianEdge pC (lift (SSet.const z) (𝟙 Δ[1]) ≫ H₀) ∧
      IsCocartesianEdge pC (lift (SSet.const z) (𝟙 Δ[1]) ≫ H₁) ∧
      IsCocartesianEdge pC (lift (SSet.const z) (𝟙 Δ[1]) ≫ Hm)) →
    (∀ x : C _⦋0⦌, PreservesColimitsIndexedBy 𝒦 (lift (SSet.const x) (𝟙 C) ≫ μ)) ∧
    (∀ y : C _⦋0⦌, PreservesColimitsIndexedBy 𝒦 (lift (𝟙 C) (SSet.const y) ≫ μ))

theorem eqToHom_finitePointed_toFun {a b : ℕ} (h : a = b) (x : Option (ULift.{u} (Fin a))) :
    (eqToHom (congrArg FinitePointed.obj.{u} h)).toFun x =
      x.map (fun q ↦ ⟨Fin.cast h q.down⟩) := by
  subst h; cases x <;> rfl

theorem smashMap_id_one {N N' : FinitePointed.{u}} (g : N ⟶ N') :
    smashMap (𝟙 (FinitePointed.obj.{u} 1)) g =
      eqToHom (congrArg FinitePointed.obj.{u} (Nat.one_mul N.arity)) ≫ g ≫
        eqToHom (congrArg FinitePointed.obj.{u} (Nat.one_mul N'.arity).symm) := by
  let eN : FinitePointed.obj.{u} (1 * N.arity) ⟶ N :=
    eqToHom (congrArg FinitePointed.obj.{u} (Nat.one_mul N.arity))
  let eN' : N' ⟶ FinitePointed.obj.{u} (1 * N'.arity) :=
    eqToHom (congrArg FinitePointed.obj.{u} (Nat.one_mul N'.arity).symm)
  apply Pointed.Hom.ext; funext x
  cases x with
  | none =>
    change none = eN'.toFun (g.toFun (eN.toFun none))
    dsimp only [eN, eN']
    rw [eqToHom_finitePointed_toFun (Nat.one_mul N.arity),
      eqToHom_finitePointed_toFun (Nat.one_mul N'.arity).symm,
      Option.map_none, g.map_point]
    rfl
  | some p =>
    change (g.toFun (some ⟨(finProdFinEquiv.symm p.down).2⟩)).map
        (pair ⟨(finProdFinEquiv.symm p.down).1⟩) =
      eN'.toFun (g.toFun (eN.toFun (some p)))
    dsimp only [eN, eN']
    rw [eqToHom_finitePointed_toFun (Nat.one_mul N.arity),
      eqToHom_finitePointed_toFun (Nat.one_mul N'.arity).symm]
    have h1 : (finProdFinEquiv.symm p.down).1 = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero _
    have h2 : (finProdFinEquiv.symm p.down).2 = Fin.cast (Nat.one_mul N.arity) p.down := by
      have hp := congrArg Fin.val (finProdFinEquiv.apply_symm_apply p.down)
      apply Fin.ext
      simp [finProdFinEquiv] at hp
      exact hp
    rw [h1, h2]
    dsimp only [Option.map_some]
    cases g.toFun (some ⟨Fin.cast (Nat.one_mul N.arity) p.down⟩) with
    | none => rfl
    | some q =>
      dsimp only [Option.map_some, pair]
      exact congrArg (fun z : Fin (1 * N'.arity) ↦ some (ULift.up z))
        (Fin.ext (by simp [finProdFinEquiv]))

theorem smashNerve_one_left {d : SimplexCategory} {O : SSet.{u}}
    (pO : O ⟶ FinitePointed.nerve.{u}) :
    (SSet.const (X := SSet.stdSimplex.obj d)
      (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) ⊗ₘ pO) ≫ smashNerve.{u} =
    snd (SSet.stdSimplex.obj d) O ≫ pO := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro ⟨s, x⟩
  let p₁ : FinitePointed.nerve.{u}.obj m :=
    (SSet.const (X := SSet.stdSimplex.obj d)
      (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1))).app m s
  let p₂ : FinitePointed.nerve.{u}.obj m := pO.app m x
  let p12 : (FinitePointed.nerve.{u} ⊗ FinitePointed.nerve.{u}).obj m := (p₁, p₂)
  change (nerveMap smashFin.{u}).app m
      ((nerveProdComparison FinitePointed.{u} FinitePointed.{u}).app m p12) = p₂
  rw [HigherToposTheory.nerveProdComparison_app]
  let lhs : ComposableArrows FinitePointed.{u} m.unop.len :=
    (nerveMap smashFin.{u}).app m (CategoryTheory.Functor.prod' p12.1 p12.2)
  let rhs : ComposableArrows FinitePointed.{u} m.unop.len := p₂
  change lhs = rhs
  have hobj : ∀ k, lhs.obj k = rhs.obj k := fun k ↦
    congrArg FinitePointed.obj.{u} (Nat.one_mul (rhs.obj k).arity)
  refine CategoryTheory.Functor.ext hobj fun k l h ↦ ?_
  change smashMap (𝟙 (FinitePointed.obj.{u} 1)) (rhs.map h) =
    eqToHom (hobj k) ≫ rhs.map h ≫ eqToHom (hobj l).symm
  exact smashMap_id_one (rhs.map h)

/-- Canonical isomorphism `Alg(𝒞) ≅ (Alg(𝒞)^⊗)_{⟨1⟩}` identifying an `Assoc`-algebra in `𝒞^⊗`
with an object in the fiber of `AlgOp pAssoc pC` over `⟨1⟩`. -/
def algToFib {C_op : SSet.{u}} (pC : C_op ⟶ FinitePointed.nerve.{u}) :
    (Alg pAssoc.{u} pC : SSet.{u}) ⟶ fiberAt (pAlgOp pAssoc.{u} pC) 1 where
  app d := TypeCat.ofHom fun x ↦
    let σ₁ : SSet.stdSimplex.obj d.unop ⟶ FinitePointed.nerve.{u} :=
      SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1))
    let f := LeanFormalizations.Quasicategories.sectionSpaceHomEquiv pC pAssoc.{u}
      (SSet.stdSimplex.obj d.unop) (SSet.yonedaEquiv.symm x.1)
    let F : SSet.stdSimplex.obj d.unop ⊗ Assoc.{u} ⟶ C_op :=
      lift (snd (SSet.stdSimplex.obj d.unop) Assoc.{u})
        (fst (SSet.stdSimplex.obj d.unop) Assoc.{u}) ≫ f.val
    let v : (AlgOp pAssoc.{u} pC).obj d :=
      ⟨⟨σ₁, F⟩,
        ⟨by
          rw [Category.assoc, f.property, ← Category.assoc,
            CartesianMonoidalCategory.lift_fst]
          exact (smashNerve_one_left pAssoc.{u}).symm,
         fun i e he ↦ by
          have hi := (x.2 i).2 e he
          have h1 : SSet.yonedaEquiv.symm ((overFun pAssoc.{u} pC).map i.op x.1) =
              SSet.stdSimplex.map i ≫ SSet.yonedaEquiv.symm x.1 := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
          have hconst : SSet.const (X := (Δ[1] : SSet.{u}))
              (SSet.yonedaEquiv (SSet.stdSimplex.map i)) =
              SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.stdSimplex.map i := by
            rw [SSet.stdSimplex.isTerminalObj₀.hom_ext
                (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
                (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))),
              SSet.const_comp, ← SSet.yonedaEquiv_comp, Category.id_comp]
          have hterm : e ≫ SSet.stdSimplex.isTerminalObj₀.from Assoc.{u} =
              SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) :=
            SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
          have heq : lift (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.map i))) e ≫ F =
              e ≫ overFunMap (HomotopyCategory.objEquiv
                (SSet.HomotopyCategory.mk ((overFun pAssoc.{u} pC).map i.op x.1))) := by
            change lift (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.map i))) e ≫ F =
              e ≫ lift (𝟙 Assoc.{u}) (SSet.stdSimplex.isTerminalObj₀.from Assoc.{u}) ≫
                (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv pC pAssoc.{u} Δ[0]
                  (SSet.yonedaEquiv.symm ((overFun pAssoc.{u} pC).map i.op x.1))).val
            rw [h1, HigherToposTheory.sectionSpaceHomEquiv_precomp]
            dsimp only [F]
            rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
            refine congrArg (· ≫ f.val) ?_
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
                CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
                CartesianMonoidalCategory.lift_fst, hconst]
              rw [← Category.assoc, hterm]
          rw [heq]
          exact hi⟩⟩
    ⟨(v, SSet.yonedaEquiv (SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj d.unop))), rfl⟩
  naturality d₁ d₂ α := by
    apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext
      have hσ : (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :
            SSet.stdSimplex.obj d₂.unop ⟶ FinitePointed.nerve.{u}) =
          SSet.stdSimplex.map α.unop ≫
            (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{u} 1)) :
              SSet.stdSimplex.obj d₁.unop ⟶ FinitePointed.nerve.{u}) := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro _; rfl
      have h1 : SSet.yonedaEquiv.symm ((overFun pAssoc.{u} pC).map α x.1) =
          SSet.stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm x.1 := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
        rfl
      refine Sigma.ext hσ (heq_of_eq ?_)
      change lift (snd (SSet.stdSimplex.obj d₂.unop) Assoc.{u})
            (fst (SSet.stdSimplex.obj d₂.unop) Assoc.{u}) ≫
          (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv pC pAssoc.{u}
            (SSet.stdSimplex.obj d₂.unop)
            (SSet.yonedaEquiv.symm ((overFun pAssoc.{u} pC).map α x.1))).val =
        (SSet.stdSimplex.map α.unop ▷ Assoc.{u}) ≫
          lift (snd (SSet.stdSimplex.obj d₁.unop) Assoc.{u})
            (fst (SSet.stdSimplex.obj d₁.unop) Assoc.{u}) ≫
          (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv pC pAssoc.{u}
            (SSet.stdSimplex.obj d₁.unop) (SSet.yonedaEquiv.symm x.1)).val
      rw [h1, HigherToposTheory.sectionSpaceHomEquiv_precomp, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ _) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp
    · exact SSet.yonedaEquiv.symm.injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Canonical simplicial currying map `(Alg(𝒞)^⊗)^{E_k^⊗} ⟶ (𝒞^⊗)^{E_k^⊗ × E_1^⊗}` induced on
all `n`-simplices by evaluating `AlgOp pAssoc pC` along `e1ToAssoc : E_1^⊗ ⟶ Assoc^⊗`. -/
def curryAssocIhom (k : ℕ) {C_op : SSet.{u}} (pC : C_op ⟶ FinitePointed.nerve.{u}) :
    (ihom (E.{u} k)).obj (AlgOp pAssoc.{u} pC) ⟶ (ihom (E.{u} k ⊗ E.{u} 1)).obj C_op :=
  let evalK : E.{u} k ⊗ (ihom (E.{u} k)).obj (AlgOp pAssoc.{u} pC) ⟶ AlgOp pAssoc.{u} pC :=
    MonoidalClosed.uncurry (𝟙 ((ihom (E.{u} k)).obj (AlgOp pAssoc.{u} pC)))
  MonoidalClosed.curry
    { app := fun m ↦ TypeCat.ofHom fun p ↦
        let v := evalK.app m (p.1.1, p.2)
        v.1.2.app m (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m.unop)), e1ToAssoc.app m p.1.2)
      naturality := fun m₁ m₂ α ↦ by
        apply ConcreteCategory.hom_ext; intro ⟨⟨a, b⟩, h⟩
        let ah : (E.{u} k ⊗ (ihom (E.{u} k)).obj (AlgOp pAssoc.{u} pC)).obj m₁ := (a, h)
        have hev : evalK.app m₂ ((E.{u} k).map α a,
            ((ihom (E.{u} k)).obj (AlgOp pAssoc.{u} pC)).map α h) =
            (AlgOp pAssoc.{u} pC).map α (evalK.app m₁ ah) :=
          ConcreteCategory.congr_hom (evalK.naturality α) ah
        have he1 : e1ToAssoc.app m₂ ((E.{u} 1).map α b) = Assoc.map α (e1ToAssoc.app m₁ b) :=
          ConcreteCategory.congr_hom (e1ToAssoc.naturality α) b
        change (evalK.app m₂ ((E.{u} k).map α a,
            ((ihom (E.{u} k)).obj (AlgOp pAssoc.{u} pC)).map α h)).1.2.app m₂
            (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m₂.unop)),
              e1ToAssoc.app m₂ ((E.{u} 1).map α b)) =
          C_op.map α ((evalK.app m₁ ah).1.2.app m₁
            (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m₁.unop)), e1ToAssoc.app m₁ b))
        rw [hev, he1]
        let pb : (SSet.stdSimplex.obj m₁.unop ⊗ Assoc.{u}).obj m₁ :=
          (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m₁.unop)), e1ToAssoc.app m₁ b)
        exact ConcreteCategory.congr_hom ((evalK.app m₁ ah).1.2.naturality α) pb }

/-- Canonical universe-lifting map `L(X^P) ⟶ (L X)^(L P)` on internal homs in `SSet`. -/
def uliftIhom (P X : SSet.{u}) :
    SSet.uliftFunctor.{u + 1, u}.obj ((ihom P).obj X) ⟶
      (ihom (SSet.uliftFunctor.{u + 1, u}.obj P)).obj (SSet.uliftFunctor.{u + 1, u}.obj X) :=
  let evalP : P ⊗ (ihom P).obj X ⟶ X := MonoidalClosed.uncurry (𝟙 ((ihom P).obj X))
  MonoidalClosed.curry
    { app := fun m ↦ TypeCat.ofHom fun p ↦ ULift.up (evalP.app m (p.1.down, p.2.down))
      naturality := fun m₁ m₂ α ↦ by
        apply ConcreteCategory.hom_ext; intro ⟨p, h⟩
        let ph : (P ⊗ (ihom P).obj X).obj m₁ := (p.down, h.down)
        exact congrArg ULift.up (ConcreteCategory.congr_hom (evalP.naturality α) ph) }

/-! ### Canonical left `𝒞`-action on `RMod_A(𝒞)` (Construction 4.3.2.1 & 4.8.3.21) -/

/-- The fiber of `SemiInertCat` over `⟨1⟩` (equivalently `(Fin_*)_{⟨1⟩/}`), in universe `u`. -/
structure SemiInert1Cat : Type u where
  target : FinitePointed.{u}
  hom : FinitePointed.obj.{u} 1 ⟶ target

instance : SmallCategory SemiInert1Cat.{u} where
  Hom X Y := { g : X.target ⟶ Y.target // X.hom ≫ g = Y.hom }
  id X := ⟨𝟙 X.target, Category.comp_id _⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [← Category.assoc, f.2, g.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

def semiInert1ToSemiInert : SemiInert1Cat.{u} ⥤ SemiInertCat.{u} where
  obj X := ⟨⟨⟨FinitePointed.obj.{u + 1} 1, liftFin.obj X.target, liftFin.map X.hom⟩,
    fun _ ↦ ⟨fun a b ↦ Subtype.ext (ULift.ext ((Fin.eq_zero a.1.down).trans
      (Fin.eq_zero b.1.down).symm))⟩⟩⟩
  map f := ⟨(𝟙 (FinitePointed.obj.{u + 1} 1), liftFin.map f.1), by
    rw [Category.id_comp, ← liftFin.map_comp, f.2]⟩
  map_id X := Subtype.ext (Prod.ext rfl (liftFin.map_id X.target))
  map_comp f g := Subtype.ext (Prod.ext (Category.id_comp _).symm (liftFin.map_comp f.1 g.1))

def nullToSemiInert1 : FinitePointed.{u} ⥤ SemiInert1Cat.{u} where
  obj M := ⟨M, ⟨fun _ ↦ none, rfl⟩⟩
  map g := ⟨g, by
    apply Pointed.Hom.ext; funext x
    change g.toFun none = none
    exact g.map_point⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

def semiInert1NerveLift :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve SemiInert1Cat.{u}) ⟶ nerve SemiInertCat.{u} where
  app _ := TypeCat.ofHom fun c ↦ c.down ⋙ semiInert1ToSemiInert.{u}
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro _; rfl

theorem const_one_eq_e0 (m : SimplexCategoryᵒᵖ) (q : (Δ[0] : SSet.{u + 1}).obj m)
    (c : (nerve SemiInert1Cat.{u}).obj m) :
    (SSet.const (X := (Δ[0] : SSet.{u + 1})) (Y := FinitePointed.nerve.{u + 1})
      (show FinitePointed.nerve.{u + 1} _⦋0⦌ from
        ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 1))).app m q =
      (nerveMap semiInertE0.{u}).app m (c ⋙ semiInert1ToSemiInert.{u}) := by
  let f₁ : ComposableArrows FinitePointed.{u + 1} m.unop.len :=
    (SSet.const (X := (Δ[0] : SSet.{u + 1})) (Y := FinitePointed.nerve.{u + 1})
      (show FinitePointed.nerve.{u + 1} _⦋0⦌ from
        ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 1))).app m q
  let f₂ : ComposableArrows FinitePointed.{u + 1} m.unop.len :=
    (nerveMap semiInertE0.{u}).app m (c ⋙ semiInert1ToSemiInert.{u})
  change f₁ = f₂
  have hobj : ∀ k, f₁.obj k = f₂.obj k := fun _ ↦ rfl
  refine CategoryTheory.Functor.ext hobj fun i j h ↦ ?_
  change f₁.map h = eqToHom rfl ≫ f₂.map h ≫ eqToHom rfl
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact (ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 1)).map_id 0

/-- Evaluation of a module family `Mod_R(𝒟)_{⟨1⟩}` on `(Fin_*)_{⟨1⟩/}` into `𝒟`. -/
def modActionEval {D : SSet.{u + 1}} (pD : D ⟶ FinitePointed.nerve.{u + 1})
    (R : FinitePointed.nerve.{u + 1} ⟶ D) :
    fiberAt (pModOp pD R) 1 ⊗ SSet.uliftFunctor.{u + 1, u}.obj (nerve SemiInert1Cat.{u}) ⟶ D where
  app m := TypeCat.ofHom fun pc ↦
    let v : (ModOp pD R).obj m := pc.1.1.1
    let c : (nerve SemiInertCat.{u}).obj m := semiInert1NerveLift.{u}.app m pc.2
    let pb : (semiInertPB v.1.1).obj m :=
      ⟨(SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m.unop)), c),
        pc.1.2.trans (const_one_eq_e0 m pc.1.1.2 pc.2.down)⟩
    v.1.2.app m pb
  naturality m₁ m₂ α := by
    apply ConcreteCategory.hom_ext; intro ⟨p, c⟩
    let v : (ModOp pD R).obj m₁ := p.1.1
    let c₁ : (nerve SemiInertCat.{u}).obj m₁ := semiInert1NerveLift.{u}.app m₁ c
    let c₂ : (nerve SemiInertCat.{u}).obj m₂ :=
      semiInert1NerveLift.{u}.app m₂ ((SSet.uliftFunctor.{u + 1, u}.obj (nerve SemiInert1Cat.{u})).map α c)
    have hc : c₂ = (nerve SemiInertCat.{u}).map α c₁ :=
      ConcreteCategory.congr_hom (semiInert1NerveLift.{u}.naturality α) c
    let pb₁ : (semiInertPB v.1.1).obj m₁ :=
      ⟨(SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m₁.unop)), c₁),
        p.2.trans (const_one_eq_e0 m₁ p.1.2 c.down)⟩
    let pb₂ : (semiInertPB (SSet.stdSimplex.map α.unop ≫ v.1.1)).obj m₂ :=
      ⟨(SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m₂.unop)), c₂),
        (((fiberAt (pModOp pD R) 1).map α p).2).trans
          (const_one_eq_e0 m₂ ((Δ[0] : SSet.{u + 1}).map α p.1.2)
            ((nerve SemiInert1Cat.{u}).map α c.down))⟩
    have hpb : (semiInertPBMap α.unop v.1.1).app m₂ pb₂ = (semiInertPB v.1.1).map α pb₁ := by
      apply Subtype.ext; apply Prod.ext
      · change (SSet.stdSimplex.map α.unop).app m₂
            (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m₂.unop))) =
          (SSet.stdSimplex.obj m₁.unop).map α
            (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m₁.unop)))
        rw [← SSet.yonedaEquiv_comp, Category.id_comp,
          ← Category.comp_id (SSet.stdSimplex.map α.unop), ← SSet.yonedaEquiv_naturality]
        rfl
      · exact hc
    change v.1.2.app m₂ ((semiInertPBMap α.unop v.1.1).app m₂ pb₂) = D.map α (v.1.2.app m₁ pb₁)
    rw [hpb]
    exact ConcreteCategory.congr_hom (v.1.2.naturality α) pb₁

theorem modActionEval_null {D : SSet.{u + 1}} (pD : D ⟶ FinitePointed.nerve.{u + 1})
    (R : FinitePointed.nerve.{u + 1} ⟶ D) :
    (𝟙 (fiberAt (pModOp pD R) 1) ⊗ₘ
        SSet.uliftFunctor.{u + 1, u}.map (nerveMap nullToSemiInert1.{u})) ≫
      modActionEval pD R =
    snd _ _ ≫ uliftFinIso.{u}.inv ≫ R := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro ⟨p, c⟩
  let v : (ModOp pD R).obj m := p.1.1
  let cNull : (nerve SemiInertCat.{u}).obj m :=
    semiInert1NerveLift.{u}.app m
      ((SSet.uliftFunctor.{u + 1, u}.map (nerveMap nullToSemiInert1.{u})).app m c)
  let pairNull : (SSet.stdSimplex.obj m.unop ⊗ FinitePointed.nerve.{u + 1}).obj m :=
    (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m.unop)), uliftFinIso.{u}.inv.app m c)
  let pbNull : (semiInertPB v.1.1).obj m := (nullIntoPB v.1.1).app m pairNull
  let pbLhs : (semiInertPB v.1.1).obj m :=
    ⟨(SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m.unop)), cNull),
      p.2.trans (const_one_eq_e0 m p.1.2 ((nerveMap nullToSemiInert1.{u}).app m c.down))⟩
  have hpb : pbLhs = pbNull := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · let q1 : ComposableArrows FinitePointed.{u + 1} m.unop.len :=
        v.1.1.app m (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj m.unop)))
      let q2 : ComposableArrows FinitePointed.{u + 1} m.unop.len := uliftFinIso.{u}.inv.app m c
      let qPair : (FinitePointed.nerve.{u + 1} ⊗ FinitePointed.nerve.{u + 1}).obj m := (q1, q2)
      change cNull = (nerveMap semiInertNull.{u}).app m
        ((nerveProdComparison FinitePointed.{u + 1} FinitePointed.{u + 1}).app m qPair)
      rw [HigherToposTheory.nerveProdComparison_app]
      have hq1 : q1 =
          (SSet.const (X := (Δ[0] : SSet.{u + 1})) (Y := FinitePointed.nerve.{u + 1})
            (show FinitePointed.nerve.{u + 1} _⦋0⦌ from
              ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 1))).app m p.1.2 := p.2
      have haux : ∀ (a : ComposableArrows FinitePointed.{u + 1} m.unop.len),
          a = (SSet.const (X := (Δ[0] : SSet.{u + 1})) (Y := FinitePointed.nerve.{u + 1})
            (show FinitePointed.nerve.{u + 1} _⦋0⦌ from
              ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 1))).app m p.1.2 →
          cNull = CategoryTheory.Functor.prod' a q2 ⋙ semiInertNull.{u} := by
        rintro _ rfl
        have hnull_hom : ∀ M : FinitePointed.{u},
            liftFin.map (nullToSemiInert1.obj M).hom =
              nullPointed (FinitePointed.obj.{u + 1} 1) (liftFin.obj M) := by
          intro M; apply Pointed.Hom.ext; funext x; cases x <;> rfl
        have hobj : ∀ k, cNull.obj k =
            (CategoryTheory.Functor.prod'
              ((SSet.const (X := (Δ[0] : SSet.{u + 1})) (Y := FinitePointed.nerve.{u + 1})
                (show FinitePointed.nerve.{u + 1} _⦋0⦌ from
                  ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 1))).app m p.1.2)
              q2 ⋙ semiInertNull.{u}).obj k := by
          intro k
          apply congrArg SemiInertCat.mk
          apply Subtype.ext
          change (⟨FinitePointed.obj.{u + 1} 1, liftFin.obj (c.down.obj k),
              liftFin.map (nullToSemiInert1.obj (c.down.obj k)).hom⟩ :
              Σ (M N : FinitePointed.{u + 1}), M ⟶ N) =
            ⟨FinitePointed.obj.{u + 1} 1, liftFin.obj (c.down.obj k),
              nullPointed (FinitePointed.obj.{u + 1} 1) (liftFin.obj (c.down.obj k))⟩
          refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (hnull_hom _))))
        refine CategoryTheory.Functor.ext hobj fun i j h ↦ ?_
        have h1 : ∀ {A B : SemiInertCat.{u}} (e : A = B),
            (eqToHom e).1 = (eqToHom (congrArg (fun X : SemiInertCat.{u} ↦ X.val.1.1) e),
              eqToHom (congrArg (fun X : SemiInertCat.{u} ↦ X.val.1.2.1) e)) := by
          rintro A _ rfl; rfl
        apply Subtype.ext; apply Prod.ext
        · let m1 : FinitePointed.obj.{u + 1} 1 ⟶ FinitePointed.obj.{u + 1} 1 :=
            (ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 1)).map (𝟙 0)
          have hm1 : m1 = 𝟙 (FinitePointed.obj.{u + 1} 1) :=
            (ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 1)).map_id 0
          change (𝟙 (FinitePointed.obj.{u + 1} 1)) =
            (eqToHom (hobj i)).1.1 ≫ m1 ≫ (eqToHom (hobj j).symm).1.1
          rw [h1 (hobj i), h1 (hobj j).symm]
          change _ = eqToHom rfl ≫ m1 ≫ eqToHom rfl
          rw [eqToHom_refl, hm1, Category.comp_id, Category.id_comp]
        · change liftFin.map (c.down.map h) =
            (eqToHom (hobj i)).1.2 ≫ liftFin.map (c.down.map h) ≫ (eqToHom (hobj j).symm).1.2
          rw [h1 (hobj i), h1 (hobj j).symm]
          change _ = eqToHom rfl ≫ _ ≫ eqToHom rfl
          rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
      exact haux q1 hq1
  change v.1.2.app m pbLhs = R.app m (uliftFinIso.{u}.inv.app m c)
  rw [hpb]
  exact ConcreteCategory.congr_hom
    (congrArg (fun t : SSet.stdSimplex.obj m.unop ⊗ FinitePointed.nerve.{u + 1} ⟶ D ↦ t.app m)
      v.2.2.1) pairNull

theorem strictMono_fin_eq {α : Type*} [LinearOrder α] {n : ℕ} (f g : Fin n ≃o α) : f = g := by
  ext i
  have hfg : ∀ k : ℕ, (hk : k < n) → f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let j := g.symm (f ⟨k, hk⟩)
        have hjlt : j < ⟨k, hk⟩ := by
          rw [← g.lt_iff_lt, g.apply_symm_apply]; exact hlt
        have hj := ih j.1 hjlt j.2
        have hfeq : f j = f ⟨k, hk⟩ := hj.trans (g.apply_symm_apply _)
        exact (ne_of_lt hjlt) (f.injective hfeq)
      · let j := f.symm (g ⟨k, hk⟩)
        have hjlt : j < ⟨k, hk⟩ := by
          rw [← f.lt_iff_lt, f.apply_symm_apply]; exact hgt
        have hj := ih j.1 hjlt j.2
        have hgeq : g j = g ⟨k, hk⟩ := hj.symm.trans (f.apply_symm_apply _)
        exact (ne_of_lt hjlt) (g.injective hgeq)
  exact hfg i.1 i.2

def prCommPred (X : SemiInert1Cat.{u}) (Y : RMCat.{u})
    (p : Fin (X.target.arity * Y.val.1.arity)) : Bool :=
  let ij := finProdFinEquiv.symm p
  (match X.hom.toFun (some ⟨0⟩) with
    | some i₀ => decide (i₀.down = ij.1)
    | none => false) || Y.val.2 ⟨ij.2⟩

theorem prCommPred_eq_true (X : SemiInert1Cat.{u}) (Y : RMCat.{u})
    (p : Fin (X.target.arity * Y.val.1.arity)) :
    prCommPred X Y p = true ↔
      X.hom.toFun (some ⟨0⟩) = some ⟨(finProdFinEquiv.symm p).1⟩ ∨
      Y.val.2 ⟨(finProdFinEquiv.symm p).2⟩ = true := by
  dsimp only [prCommPred]
  rw [Bool.or_eq_true]
  cases hX : X.hom.toFun (some ⟨0⟩) with
  | none =>
    simp
  | some i₀ =>
    simp only [decide_eq_true_eq, Option.some.injEq]
    constructor
    · rintro (h | h)
      · left; exact ULift.ext h
      · right; exact h
    · rintro (h | h)
      · left; exact congrArg ULift.down h
      · right; exact h

def prCommSet (X : SemiInert1Cat.{u}) (Y : RMCat.{u}) :
    Finset (Fin (X.target.arity * Y.val.1.arity)) :=
  Finset.univ.filter fun p ↦ prCommPred X Y p = true

theorem mem_prCommSet_iff (X : SemiInert1Cat.{u}) (Y : RMCat.{u})
    (p : Fin (X.target.arity * Y.val.1.arity)) :
    p ∈ prCommSet X Y ↔
      X.hom.toFun (some ⟨0⟩) = some ⟨(finProdFinEquiv.symm p).1⟩ ∨
      Y.val.2 ⟨(finProdFinEquiv.symm p).2⟩ = true := by
  rw [prCommSet, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, prCommPred_eq_true]

def prCommEquiv (X : SemiInert1Cat.{u}) (Y : RMCat.{u}) :
    Fin (prCommSet X Y).card ≃o (prCommSet X Y) :=
  (prCommSet X Y).orderIsoOfFin rfl

theorem prComm_mem_step {P Q : SemiInert1Cat.{u} × RMCat.{u}} (f : P ⟶ Q)
    (k : ULift.{u} (Fin (prCommSet P.1 P.2).card))
    {i' : ULift.{u} (Fin Q.1.target.arity)} {j' : ULift.{u} (Fin Q.2.val.1.arity)}
    (h1 : f.1.1.toFun (some ⟨(finProdFinEquiv.symm (prCommEquiv P.1 P.2 k.down).1).1⟩) = some i')
    (h2 : f.2.1.1.toFun (some ⟨(finProdFinEquiv.symm (prCommEquiv P.1 P.2 k.down).1).2⟩) = some j') :
    finProdFinEquiv (i'.down, j'.down) ∈ prCommSet Q.1 Q.2 := by
  rw [mem_prCommSet_iff, Equiv.symm_apply_apply]
  have hp := (mem_prCommSet_iff P.1 P.2 (prCommEquiv P.1 P.2 k.down).1).mp
    (prCommEquiv P.1 P.2 k.down).2
  rcases hp with hX | hY
  · left
    have hhom := congrArg
      (fun φ : FinitePointed.obj 1 ⟶ Q.1.target ↦ φ.toFun (some ⟨0⟩)) f.1.2
    change f.1.1.toFun (P.1.hom.toFun (some ⟨0⟩)) = Q.1.hom.toFun (some ⟨0⟩) at hhom
    rw [← hhom, hX, h1]
  · right
    cases hQ : Q.2.val.2 j' with
    | true => rfl
    | false =>
      have hf := (f.2.2 j').1 hQ ⟨⟨(finProdFinEquiv.symm (prCommEquiv P.1 P.2 k.down).1).2⟩, h2⟩
      exact False.elim (by rw [hY] at hf; cases hf)

def prCommMap {P Q : SemiInert1Cat.{u} × RMCat.{u}} (f : P ⟶ Q) :
    FinitePointed.obj.{u} (prCommSet P.1 P.2).card ⟶
      FinitePointed.obj.{u} (prCommSet Q.1 Q.2).card :=
  ⟨fun x ↦ match x with
    | none => none
    | some k =>
      let p := (prCommEquiv P.1 P.2 k.down).1
      let ij := finProdFinEquiv.symm p
      match h1 : f.1.1.toFun (some ⟨ij.1⟩), h2 : f.2.1.1.toFun (some ⟨ij.2⟩) with
      | some i', some j' =>
        some ⟨(prCommEquiv Q.1 Q.2).symm
          ⟨finProdFinEquiv (i'.down, j'.down), prComm_mem_step f k h1 h2⟩⟩
      | _, _ => none,
    rfl⟩

theorem prCommMap_some_none_left {P Q : SemiInert1Cat.{u} × RMCat.{u}} (f : P ⟶ Q)
    (k : ULift.{u} (Fin (prCommSet P.1 P.2).card))
    (h1 : f.1.1.toFun (some ⟨(finProdFinEquiv.symm (prCommEquiv P.1 P.2 k.down).1).1⟩) = none) :
    (prCommMap f).toFun (some k) = none := by
  dsimp only [prCommMap]
  split
  · rename_i i' j' hi' _
    rw [h1] at hi'; cases hi'
  · rfl

theorem prCommMap_some_none_right {P Q : SemiInert1Cat.{u} × RMCat.{u}} (f : P ⟶ Q)
    (k : ULift.{u} (Fin (prCommSet P.1 P.2).card))
    (h2 : f.2.1.1.toFun (some ⟨(finProdFinEquiv.symm (prCommEquiv P.1 P.2 k.down).1).2⟩) = none) :
    (prCommMap f).toFun (some k) = none := by
  dsimp only [prCommMap]
  split
  · rename_i i' j' _ hj'
    rw [h2] at hj'; cases hj'
  · rfl

theorem prCommMap_some_some {P Q : SemiInert1Cat.{u} × RMCat.{u}} (f : P ⟶ Q)
    (k : ULift.{u} (Fin (prCommSet P.1 P.2).card))
    {i' : ULift.{u} (Fin Q.1.target.arity)} {j' : ULift.{u} (Fin Q.2.val.1.arity)}
    (h1 : f.1.1.toFun (some ⟨(finProdFinEquiv.symm (prCommEquiv P.1 P.2 k.down).1).1⟩) = some i')
    (h2 : f.2.1.1.toFun (some ⟨(finProdFinEquiv.symm (prCommEquiv P.1 P.2 k.down).1).2⟩) = some j') :
    (prCommMap f).toFun (some k) =
      some ⟨(prCommEquiv Q.1 Q.2).symm
        ⟨finProdFinEquiv (i'.down, j'.down), prComm_mem_step f k h1 h2⟩⟩ := by
  dsimp only [prCommMap]
  split
  · rename_i i'' j'' hi'' hj''
    have hi : i'' = i' := Option.some.inj (hi''.symm.trans h1)
    have hj : j'' = j' := Option.some.inj (hj''.symm.trans h2)
    subst hi; subst hj; rfl
  · rename_i hnone
    exact False.elim (hnone i' j' h1 h2)

/-- Commutative analogue `(Fin_*)_{⟨1⟩/} × RM^⊗ ⟶ Fin_*` of Construction 4.3.2.1's product
functor `Pr' : LM^⊗ × RM^⊗ ⟶ Assoc^⊗ ⟶ Fin_*`. -/
def prComm : (SemiInert1Cat.{u} × RMCat.{u}) ⥤ FinitePointed.{u} where
  obj P := FinitePointed.obj.{u} (prCommSet P.1 P.2).card
  map f := prCommMap f
  map_id P := by
    apply Pointed.Hom.ext; funext x
    cases x with
    | none => rfl
    | some k =>
      let f : P ⟶ P := 𝟙 P
      have h1 : f.1.1.toFun
          (some ⟨(finProdFinEquiv.symm (prCommEquiv P.1 P.2 k.down).1).1⟩) =
          some ⟨(finProdFinEquiv.symm (prCommEquiv P.1 P.2 k.down).1).1⟩ := rfl
      have h2 : f.2.1.1.toFun
          (some ⟨(finProdFinEquiv.symm (prCommEquiv P.1 P.2 k.down).1).2⟩) =
          some ⟨(finProdFinEquiv.symm (prCommEquiv P.1 P.2 k.down).1).2⟩ := rfl
      change (prCommMap f).toFun (some k) = some k
      rw [prCommMap_some_some f k h1 h2]
      congr 1; apply ULift.ext
      have hp : finProdFinEquiv
          ((finProdFinEquiv.symm (prCommEquiv P.1 P.2 k.down).1).1,
            (finProdFinEquiv.symm (prCommEquiv P.1 P.2 k.down).1).2) =
          (prCommEquiv P.1 P.2 k.down).1 := by
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
      have hsub : (⟨_, prComm_mem_step f k h1 h2⟩ : prCommSet P.1 P.2) =
          prCommEquiv P.1 P.2 k.down := Subtype.ext hp
      rw [hsub, OrderIso.symm_apply_apply]
  map_comp {P Q R} f g := by
    apply Pointed.Hom.ext; funext x
    cases x with
    | none => rfl
    | some k =>
      let ij := finProdFinEquiv.symm (prCommEquiv P.1 P.2 k.down).1
      change (prCommMap (f ≫ g)).toFun (some k) =
        (prCommMap g).toFun ((prCommMap f).toFun (some k))
      cases hf1 : f.1.1.toFun (some ⟨ij.1⟩) with
      | none =>
        have hfg1 : (f ≫ g).1.1.toFun (some ⟨ij.1⟩) = none := by
          change g.1.1.toFun (f.1.1.toFun (some ⟨ij.1⟩)) = none
          rw [hf1]; exact g.1.1.map_point
        rw [prCommMap_some_none_left (f ≫ g) k hfg1, prCommMap_some_none_left f k hf1]; rfl
      | some i₁ =>
        cases hf2 : f.2.1.1.toFun (some ⟨ij.2⟩) with
        | none =>
          have hfg2 : (f ≫ g).2.1.1.toFun (some ⟨ij.2⟩) = none := by
            change g.2.1.1.toFun (f.2.1.1.toFun (some ⟨ij.2⟩)) = none
            rw [hf2]; exact g.2.1.1.map_point
          rw [prCommMap_some_none_right (f ≫ g) k hfg2, prCommMap_some_none_right f k hf2]; rfl
        | some j₁ =>
          let k₁ : ULift.{u} (Fin (prCommSet Q.1 Q.2).card) :=
            ⟨(prCommEquiv Q.1 Q.2).symm
              ⟨finProdFinEquiv (i₁.down, j₁.down), prComm_mem_step f k hf1 hf2⟩⟩
          have hk1_1 : (finProdFinEquiv.symm (prCommEquiv Q.1 Q.2 k₁.down).1).1 = i₁.down := by
            dsimp only [k₁]; rw [OrderIso.apply_symm_apply, Equiv.symm_apply_apply]
          have hk1_2 : (finProdFinEquiv.symm (prCommEquiv Q.1 Q.2 k₁.down).1).2 = j₁.down := by
            dsimp only [k₁]; rw [OrderIso.apply_symm_apply, Equiv.symm_apply_apply]
          rw [prCommMap_some_some f k hf1 hf2]
          cases hg1 : g.1.1.toFun (some i₁) with
          | none =>
            have hfg1 : (f ≫ g).1.1.toFun (some ⟨ij.1⟩) = none := by
              change g.1.1.toFun (f.1.1.toFun (some ⟨ij.1⟩)) = none; rw [hf1, hg1]
            have hg1' : g.1.1.toFun
                (some ⟨(finProdFinEquiv.symm (prCommEquiv Q.1 Q.2 k₁.down).1).1⟩) = none := by
              rw [hk1_1]; exact hg1
            rw [prCommMap_some_none_left (f ≫ g) k hfg1, prCommMap_some_none_left g k₁ hg1']
          | some i₂ =>
            cases hg2 : g.2.1.1.toFun (some j₁) with
            | none =>
              have hfg2 : (f ≫ g).2.1.1.toFun (some ⟨ij.2⟩) = none := by
                change g.2.1.1.toFun (f.2.1.1.toFun (some ⟨ij.2⟩)) = none; rw [hf2, hg2]
              have hg2' : g.2.1.1.toFun
                  (some ⟨(finProdFinEquiv.symm (prCommEquiv Q.1 Q.2 k₁.down).1).2⟩) = none := by
                rw [hk1_2]; exact hg2
              rw [prCommMap_some_none_right (f ≫ g) k hfg2, prCommMap_some_none_right g k₁ hg2']
            | some j₂ =>
              have hfg1 : (f ≫ g).1.1.toFun (some ⟨ij.1⟩) = some i₂ := by
                change g.1.1.toFun (f.1.1.toFun (some ⟨ij.1⟩)) = some i₂; rw [hf1, hg1]
              have hfg2 : (f ≫ g).2.1.1.toFun (some ⟨ij.2⟩) = some j₂ := by
                change g.2.1.1.toFun (f.2.1.1.toFun (some ⟨ij.2⟩)) = some j₂; rw [hf2, hg2]
              have hg1' : g.1.1.toFun
                  (some ⟨(finProdFinEquiv.symm (prCommEquiv Q.1 Q.2 k₁.down).1).1⟩) = some i₂ := by
                rw [hk1_1]; exact hg1
              have hg2' : g.2.1.1.toFun
                  (some ⟨(finProdFinEquiv.symm (prCommEquiv Q.1 Q.2 k₁.down).1).2⟩) = some j₂ := by
                rw [hk1_2]; exact hg2
              rw [prCommMap_some_some (f ≫ g) k hfg1 hfg2, prCommMap_some_some g k₁ hg1' hg2']

theorem eqToHom_finitePointed_toFun' {M N : FinitePointed.{u}} (h : M = N)
    (x : Option (ULift.{u} (Fin M.arity))) :
    (eqToHom h).toFun x = x.map (fun q ↦ ⟨Fin.cast (congrArg FinitePointed.arity h) q.down⟩) := by
  subst h; cases x <;> rfl

abbrev rAssocObjOpt {n : ℕ} (M : AssocCat.{u}) (o : Option (ULift.{u} (Fin n))) : AssocCat.{u} :=
  Option.casesOn o (AssocCat.mk (FinitePointed.obj.{u} 0)) (fun _ ↦ M)

def rAssocObj (X : SemiInert1Cat.{u}) (M : AssocCat.{u}) : AssocCat.{u} :=
  rAssocObjOpt M (X.hom.toFun (some ⟨0⟩))

def rAssocMapAux {P Q : SemiInert1Cat.{u} × AssocCat.{u}} (f : P ⟶ Q)
    (oP : Option (ULift.{u} (Fin P.1.target.arity)))
    (oQ : Option (ULift.{u} (Fin Q.1.target.arity)))
    (hP : P.1.hom.toFun (some ⟨0⟩) = oP) (hQ : Q.1.hom.toFun (some ⟨0⟩) = oQ) :
    rAssocObjOpt P.2 oP ⟶ rAssocObjOpt Q.2 oQ :=
  match oP, oQ, hP, hQ with
  | none, none, _, _ => assocId (FinitePointed.obj.{u} 0)
  | none, some _, hP, hQ => False.elim (by
      have hhom := congrArg
        (fun φ : FinitePointed.obj 1 ⟶ Q.1.target ↦ φ.toFun (some ⟨0⟩)) f.1.2
      change f.1.1.toFun (P.1.hom.toFun (some ⟨0⟩)) = Q.1.hom.toFun (some ⟨0⟩) at hhom
      rw [hP, f.1.1.map_point, hQ] at hhom; cases hhom)
  | some _, none, _, _ => ⟨⟨fun _ ↦ none, rfl⟩, fun j ↦ Fin.elim0 j.down⟩
  | some _, some _, _, _ => f.2

def rAssocMap {P Q : SemiInert1Cat.{u} × AssocCat.{u}} (f : P ⟶ Q) :
    rAssocObj P.1 P.2 ⟶ rAssocObj Q.1 Q.2 :=
  rAssocMapAux f (P.1.hom.toFun (some ⟨0⟩)) (Q.1.hom.toFun (some ⟨0⟩)) rfl rfl

theorem assocZeroHomUnique {M : AssocCat.{u}} (f g : M ⟶ AssocCat.mk (FinitePointed.obj.{u} 0)) :
    f = g := by
  have haux : ∀ (f' g' : AssocHom M.obj (FinitePointed.obj.{u} 0)), f' = g' := by
    rintro ⟨f1, f2⟩ ⟨g1, g2⟩
    have h1 : f1 = g1 := by
      apply Pointed.Hom.ext; funext x
      cases hf : f1.toFun x with
      | none =>
        cases hg : g1.toFun x with
        | none => rfl
        | some j => exact Fin.elim0 j.down
      | some j => exact Fin.elim0 j.down
    subst h1
    congr 1; funext j; exact Fin.elim0 j.down
  exact haux f g

theorem rAssocMapAux_id (P : SemiInert1Cat.{u} × AssocCat.{u})
    (oP : Option (ULift.{u} (Fin P.1.target.arity)))
    (hP : P.1.hom.toFun (some ⟨0⟩) = oP) :
    rAssocMapAux (𝟙 P) oP oP hP hP = 𝟙 (rAssocObjOpt P.2 oP) := by
  cases oP <;> rfl

theorem rAssocMapAux_comp {P Q R : SemiInert1Cat.{u} × AssocCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R)
    (oP : Option (ULift.{u} (Fin P.1.target.arity)))
    (oQ : Option (ULift.{u} (Fin Q.1.target.arity)))
    (oR : Option (ULift.{u} (Fin R.1.target.arity)))
    (hP : P.1.hom.toFun (some ⟨0⟩) = oP) (hQ : Q.1.hom.toFun (some ⟨0⟩) = oQ)
    (hR : R.1.hom.toFun (some ⟨0⟩) = oR) :
    rAssocMapAux (f ≫ g) oP oR hP hR =
      rAssocMapAux f oP oQ hP hQ ≫ rAssocMapAux g oQ oR hQ hR := by
  cases oP with
  | none =>
    cases oQ with
    | none =>
      cases oR with
      | none => exact assocZeroHomUnique _ _
      | some _ =>
        have hhom := congrArg
          (fun φ : FinitePointed.obj 1 ⟶ R.1.target ↦ φ.toFun (some ⟨0⟩)) g.1.2
        change g.1.1.toFun (Q.1.hom.toFun (some ⟨0⟩)) = R.1.hom.toFun (some ⟨0⟩) at hhom
        rw [hQ, g.1.1.map_point, hR] at hhom; cases hhom
    | some _ =>
      have hhom := congrArg
        (fun φ : FinitePointed.obj 1 ⟶ Q.1.target ↦ φ.toFun (some ⟨0⟩)) f.1.2
      change f.1.1.toFun (P.1.hom.toFun (some ⟨0⟩)) = Q.1.hom.toFun (some ⟨0⟩) at hhom
      rw [hP, f.1.1.map_point, hQ] at hhom; cases hhom
  | some _ =>
    cases oQ with
    | none =>
      cases oR with
      | none => exact assocZeroHomUnique _ _
      | some _ =>
        have hhom := congrArg
          (fun φ : FinitePointed.obj 1 ⟶ R.1.target ↦ φ.toFun (some ⟨0⟩)) g.1.2
        change g.1.1.toFun (Q.1.hom.toFun (some ⟨0⟩)) = R.1.hom.toFun (some ⟨0⟩) at hhom
        rw [hQ, g.1.1.map_point, hR] at hhom; cases hhom
    | some _ =>
      cases oR with
      | none => exact assocZeroHomUnique _ _
      | some _ => rfl

def rAssoc : (SemiInert1Cat.{u} × AssocCat.{u}) ⥤ AssocCat.{u} where
  obj P := rAssocObj P.1 P.2
  map f := rAssocMap f
  map_id P := rAssocMapAux_id P (P.1.hom.toFun (some ⟨0⟩)) rfl
  map_comp f g := rAssocMapAux_comp f g _ _ _ rfl rfl rfl

theorem prCommSet_assoc_none {X : SemiInert1Cat.{u}} (M : AssocCat.{u})
    (hX : X.hom.toFun (some ⟨0⟩) = none) :
    prCommSet X (assocToRM.obj M) = ∅ := by
  ext p
  rw [mem_prCommSet_iff]
  simp only [Finset.notMem_empty, iff_false, not_or, hX]
  exact ⟨by simp, by simp [assocToRM]⟩

theorem prCommSet_assoc_some {X : SemiInert1Cat.{u}} (M : AssocCat.{u})
    {i₀ : ULift.{u} (Fin X.target.arity)} (hX : X.hom.toFun (some ⟨0⟩) = some i₀) :
    prCommSet X (assocToRM.obj M) =
      Finset.univ.image (fun j : Fin (assocToRM.obj M).val.1.arity ↦ finProdFinEquiv (i₀.down, j)) := by
  ext p
  rw [mem_prCommSet_iff, Finset.mem_image]
  simp only [hX, assocToRM, Bool.false_eq_true, or_false, Option.some.injEq]
  constructor
  · intro h
    refine ⟨(finProdFinEquiv.symm p).2, Finset.mem_univ _, ?_⟩
    have hi : i₀.down = (finProdFinEquiv.symm p).1 := congrArg ULift.down h
    rw [hi]
    exact finProdFinEquiv.apply_symm_apply p
  · rintro ⟨j, _, rfl⟩
    have hsymm : (finProdFinEquiv.symm (finProdFinEquiv (i₀.down, j))).1 = i₀.down :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i₀.down, j))
    exact congrArg ULift.up hsymm.symm

theorem prComm_assoc_card (X : SemiInert1Cat.{u}) (M : AssocCat.{u}) :
    (prCommSet X (assocToRM.obj M)).card = (rAssocObj X M).obj.arity := by
  dsimp only [rAssocObj, rAssocObjOpt]
  cases hX : X.hom.toFun (some ⟨0⟩) with
  | none =>
    rw [prCommSet_assoc_none M hX]; rfl
  | some i₀ =>
    rw [prCommSet_assoc_some M hX]
    have hcard : (Finset.univ.image (fun j : Fin (assocToRM.obj M).val.1.arity ↦
        finProdFinEquiv (i₀.down, j))).card = M.obj.arity := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_fin _
      · intro j₁ j₂ h
        exact congrArg Prod.snd (finProdFinEquiv.injective h)
    exact hcard

theorem prCommEquiv_assoc_some {X : SemiInert1Cat.{u}} (M : AssocCat.{u})
    {i₀ : ULift.{u} (Fin X.target.arity)} (hX : X.hom.toFun (some ⟨0⟩) = some i₀)
    (j : Fin M.obj.arity)
    (hc : M.obj.arity = (prCommSet X (assocToRM.obj M)).card) :
    (prCommEquiv X (assocToRM.obj M) (Fin.cast hc j)).1 = finProdFinEquiv (i₀.down, j) := by
  have hmem : ∀ j : Fin (assocToRM.obj M).val.1.arity,
      finProdFinEquiv (i₀.down, j) ∈ prCommSet X (assocToRM.obj M) := by
    intro j
    rw [prCommSet_assoc_some M hX]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  let eG : Fin M.obj.arity ≃ prCommSet X (assocToRM.obj M) :=
    Equiv.ofBijective (fun j ↦ ⟨finProdFinEquiv (i₀.down, j), hmem j⟩)
      ⟨fun a b h ↦ congrArg Prod.snd (finProdFinEquiv.injective (congrArg Subtype.val h)),
       fun ⟨p, hp⟩ ↦ by
         rw [prCommSet_assoc_some M hX, Finset.mem_image] at hp
         rcases hp with ⟨j, _, rfl⟩
         exact ⟨j, rfl⟩⟩
  let g : Fin M.obj.arity ≃o prCommSet X (assocToRM.obj M) :=
    { toEquiv := eG
      map_rel_iff' := fun {a b} ↦ by
        change (finProdFinEquiv (i₀.down, a)).1 ≤ (finProdFinEquiv (i₀.down, b)).1 ↔ a.1 ≤ b.1
        simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
        exact Nat.add_le_add_iff_right }
  let f : Fin M.obj.arity ≃o prCommSet X (assocToRM.obj M) :=
    (Fin.castOrderIso hc).trans (prCommEquiv X (assocToRM.obj M))
  exact congrArg Subtype.val (congrFun (congrArg DFunLike.coe (strictMono_fin_eq f g)) j)

theorem prComm_comp_assocToRM :
    CategoryTheory.Functor.prod (CategoryTheory.Functor.id SemiInert1Cat.{u}) assocToRM.{u} ⋙
      prComm.{u} = rAssoc.{u} ⋙ assocForget.{u} := by
  have hobj : ∀ P : SemiInert1Cat.{u} × AssocCat.{u},
      (CategoryTheory.Functor.prod (CategoryTheory.Functor.id SemiInert1Cat.{u}) assocToRM.{u} ⋙
        prComm.{u}).obj P = (rAssoc.{u} ⋙ assocForget.{u}).obj P := fun P ↦
    congrArg FinitePointed.obj.{u} (prComm_assoc_card P.1 P.2)
  refine CategoryTheory.Functor.ext hobj fun P Q f ↦ ?_
  apply Pointed.Hom.ext; funext x
  cases x with
  | none =>
    change none = (eqToHom (hobj Q).symm).toFun
      (((rAssoc.{u} ⋙ assocForget.{u}).map f).toFun ((eqToHom (hobj P)).toFun none))
    rw [eqToHom_finitePointed_toFun' (hobj P), eqToHom_finitePointed_toFun' (hobj Q).symm,
      Option.map_none, ((rAssoc.{u} ⋙ assocForget.{u}).map f).map_point]; rfl
  | some k =>
    let f' : (P.1, assocToRM.obj P.2) ⟶ (Q.1, assocToRM.obj Q.2) := (f.1, assocToRM.map f.2)
    let k' : ULift.{u} (Fin (prCommSet P.1 (assocToRM.obj P.2)).card) := k
    change (prCommMap f').toFun (some k') =
      (eqToHom (hobj Q).symm).toFun
        (((rAssoc.{u} ⋙ assocForget.{u}).map f).toFun ((eqToHom (hobj P)).toFun (some k)))
    rw [eqToHom_finitePointed_toFun' (hobj P), eqToHom_finitePointed_toFun' (hobj Q).symm]
    dsimp only [Option.map_some]
    cases hP : P.1.hom.toFun (some ⟨0⟩) with
    | none =>
      have hk0 : (prCommSet P.1 (assocToRM.obj P.2)).card = 0 := by
        rw [prCommSet_assoc_none P.2 hP]; rfl
      exact Fin.elim0 (Fin.cast hk0 k'.down)
    | some i₀ =>
      have hcardP : P.2.obj.arity = (prCommSet P.1 (assocToRM.obj P.2)).card := by
        have h := prComm_assoc_card P.1 P.2
        dsimp only [rAssocObj, rAssocObjOpt] at h; rw [hP] at h; exact h.symm
      let j₀ : Fin P.2.obj.arity := Fin.cast hcardP.symm k'.down
      have heqP : (prCommEquiv P.1 (assocToRM.obj P.2) k'.down).1 =
          finProdFinEquiv (i₀.down, j₀) := by
        have h := prCommEquiv_assoc_some P.2 hP j₀ hcardP
        simpa [j₀] using h
      have hsymmP1 : (finProdFinEquiv.symm
          (prCommEquiv P.1 (assocToRM.obj P.2) k'.down).1).1 = i₀.down := by
        rw [heqP]
        exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i₀.down, j₀))
      have hsymmP2 : (finProdFinEquiv.symm
          (prCommEquiv P.1 (assocToRM.obj P.2) k'.down).1).2 = j₀ := by
        rw [heqP]
        exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i₀.down, j₀))
      cases hQ : Q.1.hom.toFun (some ⟨0⟩) with
      | none =>
        have hfi₀ : f'.1.1.toFun (some ⟨(finProdFinEquiv.symm
            (prCommEquiv P.1 (assocToRM.obj P.2) k'.down).1).1⟩) = none := by
          rw [hsymmP1]
          have hhom := congrArg
            (fun φ : FinitePointed.obj 1 ⟶ Q.1.target ↦ φ.toFun (some ⟨0⟩)) f.1.2
          change f.1.1.toFun (P.1.hom.toFun (some ⟨0⟩)) = Q.1.hom.toFun (some ⟨0⟩) at hhom
          rw [hP, hQ] at hhom; exact hhom
        have hlhs : (prCommMap f').toFun (some k') = none :=
          prCommMap_some_none_left f' k' hfi₀
        have hrhs : ((rAssoc.{u} ⋙ assocForget.{u}).map f).toFun
            (some ⟨Fin.cast (congrArg FinitePointed.arity (hobj P)) k.down⟩) = none := by
          have haux : ∀ (oP oQ) (hp : P.1.hom.toFun (some ⟨0⟩) = oP)
              (hq : Q.1.hom.toFun (some ⟨0⟩) = oQ),
              oP = some i₀ → oQ = none →
              ∀ y, (rAssocMapAux f oP oQ hp hq).1.toFun y = none := by
            rintro _ _ _ _ rfl rfl _; rfl
          exact haux _ _ rfl rfl hP hQ _
        rw [hlhs, hrhs]; rfl
      | some i₁ =>
        have hfi₀ : f'.1.1.toFun (some ⟨(finProdFinEquiv.symm
            (prCommEquiv P.1 (assocToRM.obj P.2) k'.down).1).1⟩) = some i₁ := by
          rw [hsymmP1]
          have hhom := congrArg
            (fun φ : FinitePointed.obj 1 ⟶ Q.1.target ↦ φ.toFun (some ⟨0⟩)) f.1.2
          change f.1.1.toFun (P.1.hom.toFun (some ⟨0⟩)) = Q.1.hom.toFun (some ⟨0⟩) at hhom
          rw [hP, hQ] at hhom; exact hhom
        have hcardQ : Q.2.obj.arity = (prCommSet Q.1 (assocToRM.obj Q.2)).card := by
          have h := prComm_assoc_card Q.1 Q.2
          dsimp only [rAssocObj, rAssocObjOpt] at h; rw [hQ] at h; exact h.symm
        have hrhs_cast : ((rAssoc.{u} ⋙ assocForget.{u}).map f).toFun
            (some ⟨Fin.cast (congrArg FinitePointed.arity (hobj P)) k.down⟩) =
            (f.2.1.toFun (some ⟨j₀⟩)).map (fun q ↦ ⟨Fin.cast (by
              change Q.2.obj.arity = (rAssocObj Q.1 Q.2).obj.arity
              dsimp only [rAssocObj, rAssocObjOpt]; rw [hQ]) q.down⟩) := by
          have haux : ∀ (oP oQ) (hp : P.1.hom.toFun (some ⟨0⟩) = oP)
              (hq : Q.1.hom.toFun (some ⟨0⟩) = oQ)
              (hP' : oP = some i₀) (hQ' : oQ = some i₁)
              (hcP : (prCommSet P.1 (assocToRM.obj P.2)).card = (rAssocObjOpt P.2 oP).obj.arity),
              (rAssocMapAux f oP oQ hp hq).1.toFun (some ⟨Fin.cast hcP k'.down⟩) =
              (f.2.1.toFun (some ⟨j₀⟩)).map (fun q ↦ ⟨Fin.cast (by subst hQ'; rfl) q.down⟩) := by
            rintro _ _ _ _ rfl rfl hcP
            change f.2.1.toFun (some ⟨Fin.cast hcP k'.down⟩) =
              (f.2.1.toFun (some ⟨j₀⟩)).map _root_.id
            rw [Option.map_id]
            congr 1
          exact haux _ _ rfl rfl hP hQ (congrArg FinitePointed.arity (hobj P))
        cases hfj : f.2.1.toFun (some ⟨j₀⟩) with
        | none =>
          have hfj' : f'.2.1.1.toFun (some ⟨(finProdFinEquiv.symm
              (prCommEquiv P.1 (assocToRM.obj P.2) k'.down).1).2⟩) = none := by
            change f.2.1.toFun (some ⟨(finProdFinEquiv.symm
              (prCommEquiv P.1 (assocToRM.obj P.2) k'.down).1).2⟩) = none
            rw [hsymmP2]; exact hfj
          rw [prCommMap_some_none_right f' k' hfj', hrhs_cast, hfj]; rfl
        | some j₁ =>
          have hfj' : f'.2.1.1.toFun (some ⟨(finProdFinEquiv.symm
              (prCommEquiv P.1 (assocToRM.obj P.2) k'.down).1).2⟩) = some j₁ := by
            change f.2.1.toFun (some ⟨(finProdFinEquiv.symm
              (prCommEquiv P.1 (assocToRM.obj P.2) k'.down).1).2⟩) = some j₁
            rw [hsymmP2]; exact hfj
          rw [prCommMap_some_some f' k' hfi₀ hfj', hrhs_cast, hfj]
          dsimp only [Option.map_some]
          congr 1; apply ULift.ext
          apply (prCommEquiv Q.1 (assocToRM.obj Q.2)).injective
          rw [OrderIso.apply_symm_apply]
          apply Subtype.ext
          have hQeq := prCommEquiv_assoc_some Q.2 hQ j₁.down hcardQ
          exact ((congrArg (fun z ↦ (prCommEquiv Q.1 (assocToRM.obj Q.2) z).1)
            (Fin.ext rfl)).trans hQeq).symm

def prCommNerve : nerve SemiInert1Cat.{u} ⊗ RM.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveProdComparison _ _ ≫ nerveMap prComm.{u}

def rAssocNerve : nerve SemiInert1Cat.{u} ⊗ Assoc.{u} ⟶ Assoc.{u} :=
  nerveProdComparison _ _ ≫ nerveMap rAssoc.{u}

theorem prCommNerve_incAssocRM :
    (𝟙 (nerve SemiInert1Cat.{u}) ⊗ₘ incAssocRM.{u}) ≫ prCommNerve.{u} =
      rAssocNerve.{u} ≫ pAssoc.{u} := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p
  let c₁ : (nerve SemiInert1Cat.{u}).obj m := p.1
  let c₂ : (nerve AssocCat.{u}).obj m := p.2
  let p1 : (nerve SemiInert1Cat.{u} ⊗ nerve RMCat.{u}).obj m :=
    (c₁, (nerveMap assocToRM.{u}).app m c₂)
  let p2 : (nerve SemiInert1Cat.{u} ⊗ nerve AssocCat.{u}).obj m := (c₁, c₂)
  change (nerveMap prComm.{u}).app m
      ((nerveProdComparison SemiInert1Cat.{u} RMCat.{u}).app m p1) =
    (nerveMap assocForget.{u}).app m ((nerveMap rAssoc.{u}).app m
      ((nerveProdComparison SemiInert1Cat.{u} AssocCat.{u}).app m p2))
  rw [HigherToposTheory.nerveProdComparison_app, HigherToposTheory.nerveProdComparison_app]
  let c2' : (nerve RMCat.{u}).obj m := (nerveMap assocToRM.{u}).app m c₂
  have hprod : CategoryTheory.Functor.prod' c₁ c2' =
      CategoryTheory.Functor.prod' c₁ c₂ ⋙
        CategoryTheory.Functor.prod (CategoryTheory.Functor.id SemiInert1Cat.{u}) assocToRM.{u} := by
    refine CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) (h_map := fun a b h ↦ ?_)
    let f : (CategoryTheory.Functor.prod' c₁ c2').obj a ⟶
        (CategoryTheory.Functor.prod' c₁ c2').obj b :=
      (CategoryTheory.Functor.prod' c₁ c2').map h
    change f = eqToHom rfl ≫ f ≫ eqToHom rfl
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  change CategoryTheory.Functor.prod' c₁ c2' ⋙ prComm.{u} =
    (CategoryTheory.Functor.prod' c₁ c₂ ⋙ rAssoc.{u}) ⋙ assocForget.{u}
  rw [hprod, CategoryTheory.Functor.assoc, CategoryTheory.Functor.assoc, prComm_comp_assocToRM]

/-- The distinguished module-color object `(⟨1⟩, m)` of `RM^⊗`. -/
abbrev mObj : RMCat.{u} := ⟨⟨FinitePointed.obj.{u} 1, fun _ ↦ true⟩⟩

theorem prComm_mObj_card (X : SemiInert1Cat.{u}) :
    (prCommSet X mObj.{u}).card = X.target.arity := by
  have huniv : prCommSet X mObj.{u} = Finset.univ := by
    ext p
    rw [mem_prCommSet_iff]
    simp only [Finset.mem_univ, iff_true]
    right; exact trivial
  rw [huniv, Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_one X.target.arity

theorem prCommEquiv_mObj (X : SemiInert1Cat.{u}) (i : Fin X.target.arity)
    (hc : X.target.arity = (prCommSet X mObj.{u}).card) :
    (prCommEquiv X mObj.{u} (Fin.cast hc i)).1 = finProdFinEquiv (i, (0 : Fin 1)) := by
  have hmem : ∀ i : Fin X.target.arity, finProdFinEquiv (i, (0 : Fin 1)) ∈ prCommSet X mObj.{u} := by
    intro i
    rw [mem_prCommSet_iff]
    right; rfl
  let eG : Fin X.target.arity ≃ prCommSet X mObj.{u} :=
    Equiv.ofBijective (fun i ↦ ⟨finProdFinEquiv (i, (0 : Fin 1)), hmem i⟩)
      ⟨fun a b h ↦ congrArg Prod.fst (finProdFinEquiv.injective (congrArg Subtype.val h)),
       fun ⟨p, _⟩ ↦ ⟨(finProdFinEquiv.symm p).1, by
         apply Subtype.ext
         change finProdFinEquiv ((finProdFinEquiv.symm p).1, (0 : Fin 1)) = p
         have h0 : (0 : Fin 1) = (finProdFinEquiv.symm p).2 := (Fin.eq_zero _).symm
         rw [h0, Prod.mk.eta, Equiv.apply_symm_apply]⟩⟩
  let g : Fin X.target.arity ≃o prCommSet X mObj.{u} :=
    { toEquiv := eG
      map_rel_iff' := fun {a b} ↦ by
        change (finProdFinEquiv (a, (0 : Fin 1))).1 ≤ (finProdFinEquiv (b, (0 : Fin 1))).1 ↔ a.1 ≤ b.1
        simp [finProdFinEquiv] }
  let f : Fin X.target.arity ≃o prCommSet X mObj.{u} :=
    (Fin.castOrderIso hc).trans (prCommEquiv X mObj.{u})
  exact congrArg Subtype.val (congrFun (congrArg DFunLike.coe (strictMono_fin_eq f g)) i)

/-- The canonical coCartesian fibration `RModAction(𝒞) ⟶ Alg(𝒞) × N((Fin_*)_{⟨1⟩/})`
encoding the family `A ↦ RMod_A(𝒞)` together with the canonical left `𝒞`-module action
(Construction 4.8.3.21). -/
def RModAction {C_op : SSet.{u}} (pC : C_op ⟶ FinitePointed.nerve.{u}) : SSet.{u} where
  obj d :=
    { v : Σ (p : (Alg pAssoc.{u} pC : SSet.{u}).obj d × (nerve SemiInert1Cat.{u}).obj d),
        SSet.stdSimplex.obj d.unop ⊗ RM.{u} ⟶ C_op //
      let σMap : SSet.stdSimplex.obj d.unop ⟶ nerve SemiInert1Cat.{u} :=
        SSet.yonedaEquiv.symm v.1.2
      let τEv : Assoc.{u} ⊗ SSet.stdSimplex.obj d.unop ⟶ C_op :=
        (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv pC pAssoc.{u}
          (SSet.stdSimplex.obj d.unop) (SSet.yonedaEquiv.symm v.1.1.1)).val
      v.2 ≫ pC = (σMap ⊗ₘ 𝟙 RM.{u}) ≫ prCommNerve.{u} ∧
      (𝟙 (SSet.stdSimplex.obj d.unop) ⊗ₘ incAssocRM.{u}) ≫ v.2 =
        lift ((σMap ⊗ₘ 𝟙 Assoc.{u}) ≫ rAssocNerve.{u})
          (fst (SSet.stdSimplex.obj d.unop) Assoc.{u}) ≫ τEv ∧
      ∀ (i : ⦋0⦌ ⟶ d.unop) (e : (Δ[1] : SSet.{u}) ⟶ RM.{u}),
        inertEdge pRM.{u} e →
        inertEdge pC (lift (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.map i))) e ≫ v.2) }
  map {d₁ d₂} α := TypeCat.ofHom fun v ↦
    ⟨⟨((Alg pAssoc.{u} pC : SSet.{u}).map α v.1.1.1, (nerve SemiInert1Cat.{u}).map α v.1.1.2),
      (SSet.stdSimplex.map α.unop ▷ RM.{u}) ≫ v.1.2⟩,
      ⟨by
        have hσ : SSet.yonedaEquiv.symm ((nerve SemiInert1Cat.{u}).map α v.1.1.2) =
            SSet.stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm v.1.1.2 := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
          rfl
        rw [Category.assoc, v.2.1, ← Category.assoc, hσ]
        refine congrArg (· ≫ prCommNerve.{u}) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp,
       by
        have hσ : SSet.yonedaEquiv.symm ((nerve SemiInert1Cat.{u}).map α v.1.1.2) =
            SSet.stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm v.1.1.2 := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
          rfl
        have hτ : SSet.yonedaEquiv.symm ((overFun pAssoc.{u} pC).map α v.1.1.1.1) =
            SSet.stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm v.1.1.1.1 := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
          rfl
        have hwh : (𝟙 (SSet.stdSimplex.obj d₂.unop) ⊗ₘ incAssocRM.{u}) ≫
            (SSet.stdSimplex.map α.unop ▷ RM.{u}) =
            (SSet.stdSimplex.map α.unop ▷ Assoc.{u}) ≫
              (𝟙 (SSet.stdSimplex.obj d₁.unop) ⊗ₘ incAssocRM.{u}) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc, hwh, Category.assoc, v.2.2.1, ← Category.assoc]
        change _ = lift ((SSet.yonedaEquiv.symm ((nerve SemiInert1Cat.{u}).map α v.1.1.2) ⊗ₘ
            𝟙 Assoc.{u}) ≫ rAssocNerve.{u}) (fst _ _) ≫
            (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv pC pAssoc.{u}
              (SSet.stdSimplex.obj d₂.unop)
              (SSet.yonedaEquiv.symm ((overFun pAssoc.{u} pC).map α v.1.1.1.1))).val
        rw [hσ, hτ, HigherToposTheory.sectionSpaceHomEquiv_precomp, ← Category.assoc]
        refine congrArg (· ≫ _) ?_
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
            CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst,
            ← Category.assoc]
          refine congrArg (· ≫ rAssocNerve.{u}) ?_
          apply CartesianMonoidalCategory.hom_ext <;> simp
        · simp,
       fun i e he ↦ by
        rw [← Category.assoc]
        have hcomp : lift (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.map i))) e ≫
            SSet.stdSimplex.map α.unop ▷ RM.{u} =
            lift (SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.map (i ≫ α.unop)))) e := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
              CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
              SSet.const_comp]
            rfl
          · simp
        rw [hcomp]
        exact v.2.2.2 (i ≫ α.unop) e he⟩⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext; intro ⟨⟨p, F⟩, _⟩
    apply Subtype.ext
    refine Sigma.ext (by simp) (heq_of_eq (by simp [MonoidalCategory.id_whiskerRight]))
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext; intro ⟨⟨p, F⟩, _⟩
    apply Subtype.ext
    refine Sigma.ext (by simp) (heq_of_eq (by
      change (SSet.stdSimplex.map _ ▷ RM.{u}) ≫ F = _
      simp [MonoidalCategory.comp_whiskerRight]))

def pRModAction {C_op : SSet.{u}} (pC : C_op ⟶ FinitePointed.nerve.{u}) :
    RModAction pC ⟶ (Alg pAssoc.{u} pC : SSet.{u}) ⊗ nerve SemiInert1Cat.{u} where
  app _ := TypeCat.ofHom fun v ↦ v.1.1
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro _; rfl

abbrev nullBaseIncl {C_op : SSet.{u}} (pC : C_op ⟶ FinitePointed.nerve.{u}) :
    (Alg pAssoc.{u} pC : SSet.{u}) ⊗ FinitePointed.nerve.{u} ⟶
      (Alg pAssoc.{u} pC : SSet.{u}) ⊗ nerve SemiInert1Cat.{u} :=
  𝟙 (Alg pAssoc.{u} pC : SSet.{u}) ⊗ₘ nerveMap nullToSemiInert1.{u}

abbrev RModActionNull {C_op : SSet.{u}} (pC : C_op ⟶ FinitePointed.nerve.{u}) : SSet.{u} :=
  explicitPullback (pRModAction pC) (nullBaseIncl pC)

/-- Canonical evaluation of the null restriction of `RModAction(𝒞)` at `m ∈ RM^⊗` into `𝒞^⊗`. -/
def evalM {C_op : SSet.{u}} (pC : C_op ⟶ FinitePointed.nerve.{u}) :
    RModActionNull pC ⟶ C_op where
  app d := TypeCat.ofHom fun x ↦
    SSet.yonedaEquiv (lift (𝟙 (SSet.stdSimplex.obj d.unop))
      (SSet.const (Y := RM.{u}) (ComposableArrows.mk₀ mObj.{u})) ≫ x.1.1.1.2)
  naturality d₁ d₂ α := by
    apply ConcreteCategory.hom_ext; intro x
    change SSet.yonedaEquiv _ = C_op.map α (SSet.yonedaEquiv _)
    rw [show C_op.map α = C_op.map α.unop.op from rfl, SSet.yonedaEquiv_naturality]
    congr 1

theorem evalM_comp_pC {C_op : SSet.{u}} (pC : C_op ⟶ FinitePointed.nerve.{u}) :
    evalM pC ≫ pC = explicitPullbackSnd (pRModAction pC) (nullBaseIncl pC) ≫ snd _ _ := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
  change pC.app d (SSet.yonedaEquiv (lift (𝟙 (SSet.stdSimplex.obj d.unop))
      (SSet.const (Y := RM.{u}) (ComposableArrows.mk₀ mObj.{u})) ≫ x.1.1.1.2)) = x.1.2.2
  rw [← SSet.yonedaEquiv_comp, Category.assoc, x.1.1.2.1]
  have hσ : x.1.1.1.1.2 = (nerveMap nullToSemiInert1.{u}).app d x.1.2.2 := congrArg Prod.snd x.2
  have hσMap : SSet.yonedaEquiv.symm x.1.1.1.1.2 =
      SSet.yonedaEquiv.symm x.1.2.2 ≫ nerveMap nullToSemiInert1.{u} := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hσ]
  rw [hσMap]
  let rhs : ComposableArrows FinitePointed.{u} d.unop.len := x.1.2.2
  let cL : (nerve SemiInert1Cat.{u}).obj d := (nerveMap nullToSemiInert1.{u}).app d rhs
  let cM : (nerve RMCat.{u}).obj d :=
    (SSet.const (X := SSet.stdSimplex.obj d.unop) (Y := RM.{u})
      (ComposableArrows.mk₀ mObj.{u})).app d (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj d.unop)))
  let p1 : (nerve SemiInert1Cat.{u} ⊗ nerve RMCat.{u}).obj d := (cL, cM)
  have hlhs_eq : SSet.yonedaEquiv (lift (𝟙 (SSet.stdSimplex.obj d.unop))
      (SSet.const (Y := RM.{u}) (ComposableArrows.mk₀ mObj.{u})) ≫
      ((SSet.yonedaEquiv.symm x.1.2.2 ≫ nerveMap nullToSemiInert1.{u}) ⊗ₘ 𝟙 RM.{u}) ≫
      prCommNerve.{u}) =
      CategoryTheory.Functor.prod' cL cM ⋙ prComm.{u} := by
    change (nerveMap prComm.{u}).app d
      ((nerveProdComparison SemiInert1Cat.{u} RMCat.{u}).app d p1) = _
    rw [HigherToposTheory.nerveProdComparison_app]; rfl
  rw [hlhs_eq]
  have hobj : ∀ k, (CategoryTheory.Functor.prod' cL cM ⋙ prComm.{u}).obj k = rhs.obj k := by
    intro k
    exact congrArg FinitePointed.obj.{u} (prComm_mObj_card (nullToSemiInert1.obj (rhs.obj k)))
  refine CategoryTheory.Functor.ext hobj fun k l h ↦ ?_
  apply Pointed.Hom.ext; funext q
  cases q with
  | none =>
    change none = (eqToHom (hobj l).symm).toFun ((rhs.map h).toFun ((eqToHom (hobj k)).toFun none))
    rw [eqToHom_finitePointed_toFun' (hobj k), eqToHom_finitePointed_toFun' (hobj l).symm,
      Option.map_none, (rhs.map h).map_point]; rfl
  | some a =>
    let f' : (nullToSemiInert1.obj (rhs.obj k), mObj.{u}) ⟶
        (nullToSemiInert1.obj (rhs.obj l), mObj.{u}) :=
      (nullToSemiInert1.map (rhs.map h), 𝟙 mObj.{u})
    let a' : ULift.{u} (Fin (prCommSet (nullToSemiInert1.obj (rhs.obj k)) mObj.{u}).card) := a
    have hmap : (CategoryTheory.Functor.prod' cL cM ⋙ prComm.{u}).map h = prCommMap f' := by
      have hm : cM.map h = 𝟙 mObj.{u} := (ComposableArrows.mk₀ mObj.{u}).map_id 0
      change prCommMap (nullToSemiInert1.map (rhs.map h), cM.map h) = prCommMap f'
      rw [hm]
    change ((CategoryTheory.Functor.prod' cL cM ⋙ prComm.{u}).map h).toFun (some a) =
      (eqToHom (hobj l).symm).toFun ((rhs.map h).toFun ((eqToHom (hobj k)).toFun (some a)))
    rw [hmap, eqToHom_finitePointed_toFun' (hobj k), eqToHom_finitePointed_toFun' (hobj l).symm]
    dsimp only [Option.map_some]
    let i₀ : Fin (rhs.obj k).arity := Fin.cast (prComm_mObj_card (nullToSemiInert1.obj (rhs.obj k))) a'.down
    have heqK : (prCommEquiv (nullToSemiInert1.obj (rhs.obj k)) mObj.{u} a'.down).1 =
        finProdFinEquiv (i₀, (0 : Fin 1)) := by
      have h' := prCommEquiv_mObj (nullToSemiInert1.obj (rhs.obj k)) i₀ (prComm_mObj_card _).symm
      have hcast : Fin.cast (prComm_mObj_card (nullToSemiInert1.obj (rhs.obj k))).symm i₀ = a'.down := by
        apply Fin.ext; rfl
      rwa [hcast] at h'
    have hsymmK1 : (finProdFinEquiv.symm
        (prCommEquiv (nullToSemiInert1.obj (rhs.obj k)) mObj.{u} a'.down).1).1 = i₀ := by
      rw [heqK]
      exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i₀, (0 : Fin 1)))
    have hsymmK2 : (finProdFinEquiv.symm
        (prCommEquiv (nullToSemiInert1.obj (rhs.obj k)) mObj.{u} a'.down).1).2 = (0 : Fin 1) := by
      rw [heqK]
      exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i₀, (0 : Fin 1)))
    have hcast_eq : Fin.cast (congrArg FinitePointed.arity (hobj k)) a.down = i₀ := Fin.ext rfl
    rw [hcast_eq]
    cases hr : (rhs.map h).toFun (some ⟨i₀⟩) with
    | none =>
      have hr' : f'.1.1.toFun (some ⟨(finProdFinEquiv.symm
          (prCommEquiv (nullToSemiInert1.obj (rhs.obj k)) mObj.{u} a'.down).1).1⟩) = none := by
        change (rhs.map h).toFun (some ⟨(finProdFinEquiv.symm
          (prCommEquiv (nullToSemiInert1.obj (rhs.obj k)) mObj.{u} a'.down).1).1⟩) = none
        rw [hsymmK1]; exact hr
      change (prCommMap f').toFun (some a') = _
      rw [prCommMap_some_none_left f' a' hr']; rfl
    | some i₁ =>
      have hr' : f'.1.1.toFun (some ⟨(finProdFinEquiv.symm
          (prCommEquiv (nullToSemiInert1.obj (rhs.obj k)) mObj.{u} a'.down).1).1⟩) = some i₁ := by
        change (rhs.map h).toFun (some ⟨(finProdFinEquiv.symm
          (prCommEquiv (nullToSemiInert1.obj (rhs.obj k)) mObj.{u} a'.down).1).1⟩) = some i₁
        rw [hsymmK1]; exact hr
      have hm' : f'.2.1.1.toFun (some ⟨(finProdFinEquiv.symm
          (prCommEquiv (nullToSemiInert1.obj (rhs.obj k)) mObj.{u} a'.down).1).2⟩) =
          some ⟨(0 : Fin 1)⟩ := by
        let id1 : FinitePointed.obj.{u} 1 ⟶ FinitePointed.obj.{u} 1 := 𝟙 _
        change id1.toFun (some ⟨(finProdFinEquiv.symm
          (prCommEquiv (nullToSemiInert1.obj (rhs.obj k)) mObj.{u} a'.down).1).2⟩) =
          some ⟨(0 : Fin 1)⟩
        rw [hsymmK2]; rfl
      change (prCommMap f').toFun (some a') = _
      rw [prCommMap_some_some f' a' hr' hm']
      dsimp only [Option.map_some]
      congr 1; apply ULift.ext
      apply (prCommEquiv (nullToSemiInert1.obj (rhs.obj l)) mObj.{u}).injective
      rw [OrderIso.apply_symm_apply]
      apply Subtype.ext
      have hL := prCommEquiv_mObj (nullToSemiInert1.obj (rhs.obj l)) i₁.down (prComm_mObj_card _).symm
      exact ((congrArg (fun z ↦ (prCommEquiv (nullToSemiInert1.obj (rhs.obj l)) mObj.{u} z).1)
        (Fin.ext rfl)).trans hL).symm

end

end LittleCubesRightModulesSpec

open LittleCubesRightModulesSpec in
/-- Higher Algebra, Corollary 5.1.2.6 (p. 770), combining Corollary 4.8.5.20 (p. 754) and
Theorem 5.1.2.2 (Dunn Additivity, p. 768), with `Cat_∞(𝒦)^⊗` (Notation 4.8.1.2 / Construction
2.4.1.4), `Mod_𝒞(Cat_∞(𝒦))^⊗` (Construction 3.3.3.1 / Definition 3.3.3.8 / Theorem 4.5.2.1),
`Alg(𝒞)^⊗` (Construction 3.2.4.1), `Assoc^⊗` (Definition 4.1.1.3), `RM^⊗` (Variant 4.2.1.36),
`RMod_A(𝒞)` with its canonical left `𝒞`-action (Construction 4.3.2.1 / Construction 4.8.3.21),
and `E_1^⊗ ⟶ Assoc^⊗` (Example 5.1.0.7).

Let `𝒦` be a collection of small simplicial sets containing `N(Δ)ᵒᵖ`, and let `𝒞^⊗ ⟶ N(Fin_*)`
be a symmetric monoidal ∞-category whose underlying ∞-category `𝒞` admits `𝒦`-indexed colimits
and whose tensor product `⊗ : 𝒞 × 𝒞 → 𝒞` preserves `𝒦`-indexed colimits separately in each
variable. Let `CAlg : N(Fin_*) ⟶ Cat_∞(𝒦)^⊗` be a commutative algebra classifying `𝒞^⊗` via a
chosen classification equivalence `fC`.

Then there is a symmetric monoidal functor `Θ : Alg(𝒞)^⊗ ⟶ Mod_{CAlg}(Cat_∞(𝒦))^⊗` whose
induced action functor `Alg(𝒞) × N((Fin_*)_{⟨1⟩/}) ⟶ Cat_∞` classifies the canonical coCartesian
fibration `RModAction(𝒞) ⟶ Alg(𝒞) × N((Fin_*)_{⟨1⟩/})` (`A ↦ RMod_A(𝒞)` with its canonical left
`𝒞`-module action) via a classification equivalence `fMod` whose restriction to the null
subcategory agrees with `evalM ≫ fC`, such that for every `k ≥ 0` (i.e. `k + 1 ≥ 1`), combining
Dunn additivity `Alg_{E_{k+1}}(𝒞) ≃ Alg_{E_k}(Alg(𝒞))` with postcomposition by `Θ` determines a
fully faithful functor `Φ : Alg_{E_{k+1}}(𝒞) ⟶ Alg_{E_k}(Mod_{CAlg}(Cat_∞(𝒦)))`. -/
def littleCubesRightModulesFullyFaithful : Prop :=
  let L := SSet.uliftFunctor.{u + 1, u}
  ∀ (𝒦 : ObjectProperty SSet.{u}),
    𝒦 (SSet.uliftFunctor.{u, 0}.obj (nerve (SimplexCategoryᵒᵖ))) →
    ∀ (C_op : SSet.{u}) [C_op.Quasicategory] (pC : C_op ⟶ FinitePointed.nerve.{u}),
      IsCocartesianFibration pC →
      isInfinityOperad C_op pC →
      AdmitsColimitsIndexedBy 𝒦 (fiberAt pC 1) →
      tensorPreservesColimits 𝒦 pC →
      ∀ (CAlg : FinitePointed.nerve.{u + 1} ⟶ (CatK 𝒦 : SSet.{u + 1})),
        isOperadMap (𝟙 FinitePointed.nerve.{u + 1}) (pCatK 𝒦) CAlg →
        let χC : L.obj FinitePointed.nerve.{u} ⟶ catInfinity.{u} :=
          uliftFinIso.inv ≫ CAlg ≫ catKProj 𝒦
        ∀ (fC : L.obj C_op.op ⟶
            pullback ambientUniversalProjection.{u}.hom (oppositeClassifier χC)),
          fC ≫ pullback.snd _ _ = L.map (SSet.opFunctor.map pC) →
          (∀ e : (Δ[1] : SSet.{u + 1}) ⟶ L.obj C_op.op,
            IsCartesianEdge (L.map (SSet.opFunctor.map pC)) e →
            IsCartesianEdge (pullback.snd ambientUniversalProjection.{u}.hom
              (oppositeClassifier χC)) (e ≫ fC)) →
          IsCategoricalEquivalence fC →
          let pAlgL : L.obj (AlgOp pAssoc.{u} pC) ⟶ FinitePointed.nerve.{u + 1} :=
            L.map (pAlgOp pAssoc.{u} pC) ≫ uliftFinIso.inv
          let ModC : SSet.{u + 1} := ModOp (pCatK 𝒦) CAlg
          let pModC : ModC ⟶ FinitePointed.nerve.{u + 1} := pModOp (pCatK 𝒦) CAlg
          ∃ (Θ : L.obj (AlgOp pAssoc.{u} pC) ⟶ ModC),
            isMonoidalFunctor pAlgL pModC Θ ∧
            (∃ (Θ₁ : L.obj (Alg pAssoc.{u} pC : SSet.{u}) ⟶ fiberAt pModC 1),
              Θ₁ ≫ explicitPullbackFst _ _ =
                L.map (algToFib pC ≫ explicitPullbackFst _ _) ≫ Θ ∧
              let Φ_Θ : L.obj ((Alg pAssoc.{u} pC : SSet.{u}) ⊗ nerve SemiInert1Cat.{u}) ⟶
                  catInfinity.{u} :=
                lift (L.map (fst _ _) ≫ Θ₁) (L.map (snd _ _)) ≫
                  modActionEval (pCatK 𝒦) CAlg ≫ catKProj 𝒦
              IsCocartesianFibration (pRModAction pC) ∧
              ∃ (fMod : L.obj (RModAction pC).op ⟶
                  pullback ambientUniversalProjection.{u}.hom (oppositeClassifier Φ_Θ)),
                fMod ≫ pullback.snd _ _ = L.map (SSet.opFunctor.map (pRModAction pC)) ∧
                (∀ e : (Δ[1] : SSet.{u + 1}) ⟶ L.obj (RModAction pC).op,
                  IsCartesianEdge (L.map (SSet.opFunctor.map (pRModAction pC))) e →
                  IsCartesianEdge (pullback.snd ambientUniversalProjection.{u}.hom
                    (oppositeClassifier Φ_Θ)) (e ≫ fMod)) ∧
                IsCategoricalEquivalence fMod ∧
                ∃ (g₁ : L.obj (RModActionNull pC).op ⟶
                    pullback ambientUniversalProjection.{u}.hom (oppositeClassifier χC)),
                  g₁ ≫ pullback.fst _ _ =
                    L.map (SSet.opFunctor.map (explicitPullbackFst (pRModAction pC)
                      (nullBaseIncl pC))) ≫ fMod ≫ pullback.fst _ _ ∧
                  g₁ ≫ pullback.snd _ _ =
                    L.map (SSet.opFunctor.map (explicitPullbackSnd (pRModAction pC)
                      (nullBaseIncl pC) ≫ snd _ _)) ∧
                  AreHomotopic g₁ (L.map (SSet.opFunctor.map (evalM pC)) ≫ fC)) ∧
            ∀ k : ℕ,
            let pEkL : L.obj (E.{u} k) ⟶ FinitePointed.nerve.{u + 1} :=
              L.map (proj.{u} k) ≫ uliftFinIso.inv
            let prodComp : topologicalNerve (tEProd.{u} k 1) ⟶ E.{u} k ⊗ E.{u} 1 :=
              lift (topologicalNerveMap (tProj₁.{u} k 1)) (topologicalNerveMap (tProj₂.{u} k 1))
            let base : E.{u} k ⊗ E.{u} 1 ⟶ FinitePointed.nerve.{u} :=
              (proj.{u} k ⊗ₘ proj.{u} 1) ≫ smashNerve.{u}
            let bifunctor (g : E.{u} k ⊗ E.{u} 1 ⟶ C_op) : Prop :=
              g ≫ pC = base ∧
              ∀ (α : (Δ[1] : SSet.{u}) ⟶ E.{u} k) (β : (Δ[1] : SSet.{u}) ⟶ E.{u} 1),
                inertEdge (proj.{u} k) α → inertEdge (proj.{u} 1) β →
                inertEdge pC (lift α β ≫ g)
            let BiFunc : (overFun base pC).Subcomplex :=
              fullSubcategory (overFun base pC) fun g ↦
                bifunctor (overFunMap (HomotopyCategory.objEquiv g))
            ∀ (ρ : E.{u} k ⊗ E.{u} 1 ⟶ E.{u} (k + 1)),
              prodComp ≫ ρ = topologicalNerveMap (tRho.{u} k 1) →
              ∀ (preRho : (Alg (proj.{u} (k + 1)) pC : SSet.{u}) ⟶ (BiFunc : SSet.{u}))
                (curryAssoc : (Alg (proj.{u} k) (pAlgOp pAssoc.{u} pC) : SSet.{u}) ⟶
                  (BiFunc : SSet.{u})),
                preRho ≫ BiFunc.ι ≫ pullback.fst _ _ =
                  (Alg (proj.{u} (k + 1)) pC).ι ≫ pullback.fst _ _ ≫ (pre ρ).app C_op →
                curryAssoc ≫ BiFunc.ι ≫ pullback.fst _ _ =
                  (Alg (proj.{u} k) (pAlgOp pAssoc.{u} pC)).ι ≫ pullback.fst _ _ ≫
                    curryAssocIhom k pC →
                ∃ (ψ : L.obj (Alg (proj.{u} (k + 1)) pC : SSet.{u}) ⟶
                    (Alg pEkL pAlgL : SSet.{u + 1}))
                  (postΘ : (Alg pEkL pAlgL : SSet.{u + 1}) ⟶
                    (Alg pEkL pModC : SSet.{u + 1})),
                  IsCategoricalEquivalence ψ ∧
                  (∃ (liftAlg : L.obj (Alg (proj.{u} k) (pAlgOp pAssoc.{u} pC) : SSet.{u}) ⟶
                      (Alg pEkL pAlgL : SSet.{u + 1})),
                    IsCategoricalEquivalence liftAlg ∧
                    liftAlg ≫ (Alg pEkL pAlgL).ι ≫ pullback.fst _ _ =
                      L.map ((Alg (proj.{u} k) (pAlgOp pAssoc.{u} pC)).ι ≫ pullback.fst _ _) ≫
                        uliftIhom (E.{u} k) (AlgOp pAssoc.{u} pC) ∧
                    ∀ (ψ₀ : (Alg (proj.{u} (k + 1)) pC : SSet.{u}) ⟶
                        (Alg (proj.{u} k) (pAlgOp pAssoc.{u} pC) : SSet.{u})),
                      AreHomotopic (ψ₀ ≫ curryAssoc) preRho →
                      AreHomotopic (L.map ψ₀ ≫ liftAlg) ψ) ∧
                  postΘ ≫ (Alg pEkL pModC).ι ≫ pullback.fst _ _ =
                    (Alg pEkL pAlgL).ι ≫ pullback.fst _ _ ≫
                      ((ihom (L.obj (E.{u} k))).map Θ) ∧
                  IsFullyFaithful (ψ ≫ postΘ)

end HASpec
