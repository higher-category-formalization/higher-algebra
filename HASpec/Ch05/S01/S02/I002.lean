module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.CompactlyGeneratedProducts
public import HigherToposTheory.Chapter1.DiscreteNerves
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (CompactlyGeneratedWeakHausdorff IsCocartesianEdge TopologicalCategory
  cgHom compactGeneration_refines discreteTopologicalNerveIso fullSubcategory
  isWeakHausdorff_of_t2 nerveEdge nerveProdComparison overMappingSpace
  overMappingSpaceVertexEquiv topologicalNerve topologicalNerveMap)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open HigherToposTheory.TopologicalCategory (discreteTopologicalCategory)
open scoped Simplicial

universe u

namespace HASpec

namespace DunnAdditivitySpec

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

end

end DunnAdditivitySpec

open DunnAdditivitySpec in
/-- Higher Algebra, Theorem 5.1.2.2 (Dunn Additivity Theorem, p. 768). For every pair of
nonnegative integers `k, k'`, the bifunctor `ρ : E_k^⊗ × E_{k'}^⊗ ⟶ E_{k+k'}^⊗` of
Construction 5.1.2.1 exhibits the little `(k + k')`-cubes ∞-operad `E_{k+k'}^⊗` as a tensor
product of the ∞-operads `E_k^⊗` and `E_{k'}^⊗` in the sense of Definition 2.2.5.3:
for every ∞-operad `X ⟶ N(Fin_*)`, precomposition along `ρ` determines a categorical
equivalence `Alg_{E_{k+k'}}(X) ⟶ BiFunc(E_k, E_{k'}; X)`. -/
def dunnAdditivity : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρMap (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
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
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρMap N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρMap N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρMap N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρMap N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let Alg {P X : SSet.{u}} (s : P ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u}) :
      (Fun s q).Subcomplex :=
    fullSubcategory (Fun s q) fun F ↦ isOperadMap s q (map (HomotopyCategory.objEquiv F))
  let smash := nerveProdComparison _ _ ≫ nerveMap smashFin.{u}
  ∀ k k' : ℕ,
    let prodComp : topologicalNerve (tEProd.{u} k k') ⟶ E.{u} k ⊗ E.{u} k' :=
      lift (topologicalNerveMap (tProj₁.{u} k k')) (topologicalNerveMap (tProj₂.{u} k k'))
    let base : E.{u} k ⊗ E.{u} k' ⟶ FinitePointed.nerve.{u} := (proj.{u} k ⊗ₘ proj.{u} k') ≫ smash
    let bifunctor {X : SSet.{u}} (s : X ⟶ FinitePointed.nerve.{u}) (g : E.{u} k ⊗ E.{u} k' ⟶ X) : Prop :=
      g ≫ s = base ∧
      ∀ (α : (Δ[1] : SSet.{u}) ⟶ E.{u} k) (β : (Δ[1] : SSet.{u}) ⟶ E.{u} k'),
        inertEdge (proj.{u} k) α → inertEdge (proj.{u} k') β →
        inertEdge s (lift α β ≫ g)
    let BiFunc {X : SSet.{u}} (s : X ⟶ FinitePointed.nerve.{u}) : (Fun base s).Subcomplex :=
      fullSubcategory (Fun base s) fun g ↦ bifunctor s (map (HomotopyCategory.objEquiv g))
    let precomp {X : SSet.{u}} (f : E.{u} k ⊗ E.{u} k' ⟶ E.{u} (k + k'))
        (s : X ⟶ FinitePointed.nerve.{u})
        (θ : (Alg (proj.{u} (k + k')) s : SSet.{u}) ⟶ (BiFunc s : SSet.{u})) : Prop :=
      θ ≫ (BiFunc s).ι ≫ pullback.fst _ _ =
        (Alg (proj.{u} (k + k')) s).ι ≫ pullback.fst _ _ ≫ (pre f).app X
    let exhibitsTensorProduct (f : E.{u} k ⊗ E.{u} k' ⟶ E.{u} (k + k')) : Prop :=
      ∀ (X : SSet.{u}) [X.Quasicategory] (s : X ⟶ FinitePointed.nerve.{u}),
        isInfinityOperad X s → ∃ θ, precomp f s θ ∧ categoricalEquivalences θ
    IsIso prodComp ∧
      ∃ ρ : E.{u} k ⊗ E.{u} k' ⟶ E.{u} (k + k'),
        prodComp ≫ ρ = topologicalNerveMap (tRho.{u} k k') ∧
        bifunctor (proj.{u} (k + k')) ρ ∧
        exhibitsTensorProduct ρ

end HASpec
