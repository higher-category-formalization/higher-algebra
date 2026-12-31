module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.CompactlyGeneratedProducts
public import HigherToposTheory.Chapter1.DiscreteNerves
public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory (CompactlyGeneratedWeakHausdorff SmallSimplicialCategory
  TopologicalCategory cgHom coherentNerveVertexEquiv compactGeneration_refines
  discreteTopologicalNerveIso isWeakHausdorff_of_t2 nerveEdge
  simplicialGeometricWeakEquivalences simplicialOvercategory
  simplicialOvercategoryProjection simplicialOvercategoryStdHomEquiv singularEnrichment
  topologicalNerve topologicalNerveMap)
open HigherToposTheory.TopologicalCategory (discreteTopologicalCategory)
open LeanFormalizations.Quasicategories (simplicialJoinStdIso)
open scoped Simplicial

universe u

namespace HASpec

namespace WreathOvercategoryEquivSpec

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

abbrev idx (M : FinitePointed.{u}) : Type u := ULift.{u} (Fin M.arity)

abbrev WObj : Type u := Σ B : FinitePointed.{u}, idx B → FinitePointed.{u}

abbrev WMap (A B : WObj.{u}) : Type u :=
  Σ β : A.1 ⟶ B.1, ∀ (j : idx B.1) (i : fiber β j), A.2 i.1 ⟶ B.2 j

abbrev WHomType (k : ℕ) (A B : WObj.{u}) : Type u :=
  Σ m : WMap A B,
    (∀ j : idx B.1, Rect 1 (fiber m.1 j)) ×
    (∀ (j : idx B.1) (i : fiber m.1 j) (b : idx (B.2 j)), Rect k (fiber (m.2 j i) b))

def WHomSpace (k : ℕ) (A B : WObj.{u}) : CompactlyGeneratedWeakHausdorff.{u} :=
  ⟨CompactlyGenerated.of (WHomType k A B), isWeakHausdorff_of_t2 (WHomType k A B)⟩

theorem mid_alpha {L M N : FinitePointed.{u}} (α : L ⟶ M) (β : M ⟶ N)
    {c : idx N} (a : fiber (α ≫ β) c) :
    α.toFun (some a.1) = some (mid α β a).1.1 := by
  dsimp only [mid]
  split
  · rename_i hnone
    have ha : β.toFun (α.toFun (some a.1)) = some c := a.2
    rw [hnone, β.map_point] at ha; cases ha
  · rename_i b hb; exact hb

def wComponent {k : ℕ} {A B : WObj.{u}} (p : WHomType k A B)
    (j : idx B.1) (i : fiber p.1.1 j) : HomType k (A.2 i.1) (B.2 j) :=
  ⟨p.1.2 j i, p.2.2 j i⟩

def wId (k : ℕ) (A : WObj.{u}) : WHomType k A A :=
  ⟨⟨𝟙 A.1,
    fun _ i ↦ Eq.rec (motive := fun x _ ↦ A.2 i.1 ⟶ A.2 x) (𝟙 (A.2 i.1)) (Option.some.inj i.2)⟩,
    (idRect 1 A.1).2,
    fun _ i ↦ Eq.rec (motive := fun x (h : i.1 = x) ↦
        ∀ b : idx (A.2 x),
          Rect k (fiber (Eq.rec (motive := fun y _ ↦ A.2 i.1 ⟶ A.2 y) (𝟙 (A.2 i.1)) h) b))
      (idRect k (A.2 i.1)).2 (Option.some.inj i.2)⟩

def wComp (k : ℕ) {A B C : WObj.{u}} (p : WHomType k A B × WHomType k B C) : WHomType k A C :=
  ⟨⟨p.1.1.1 ≫ p.2.1.1,
    fun l i ↦
      let m := mid p.1.1.1 p.2.1.1 i
      p.1.1.2 m.1.1 ⟨i.1, mid_alpha p.1.1.1 p.2.1.1 i⟩ ≫ p.2.1.2 l m.1⟩,
    (compRect 1 (⟨p.1.1.1, p.1.2.1⟩, ⟨p.2.1.1, p.2.2.1⟩)).2,
    fun l i ↦
      let m := mid p.1.1.1 p.2.1.1 i
      (compRect k (wComponent p.1 m.1.1 ⟨i.1, mid_alpha p.1.1.1 p.2.1.1 i⟩,
        wComponent p.2 l m.1)).2⟩

theorem wCompCont (k : ℕ) (A B C : WObj.{u}) :
    Continuous (wComp k (A := A) (B := B) (C := C)) := by
  have h1 : Continuous (fun s : Σ m₁ : WMap A B,
      ((∀ j : idx B.1, Rect 1 (fiber m₁.1 j)) ×
        (∀ (j : idx B.1) (i : fiber m₁.1 j) (b : idx (B.2 j)), Rect k (fiber (m₁.2 j i) b))) ×
      WHomType k B C ↦ wComp k (⟨s.1, s.2.1⟩, s.2.2)) := by
    refine continuous_sigma fun m₁ ↦ ?_
    have h2 : Continuous (fun t : Σ m₂ : WMap B C,
        ((∀ l : idx C.1, Rect 1 (fiber m₂.1 l)) ×
          (∀ (l : idx C.1) (j : fiber m₂.1 l) (c : idx (C.2 l)), Rect k (fiber (m₂.2 l j) c))) ×
        ((∀ j : idx B.1, Rect 1 (fiber m₁.1 j)) ×
          (∀ (j : idx B.1) (i : fiber m₁.1 j) (b : idx (B.2 j)), Rect k (fiber (m₁.2 j i) b))) ↦
        wComp k (⟨m₁, t.2.2⟩, ⟨t.1, t.2.1⟩)) := by
      refine continuous_sigma fun m₂ ↦ ?_
      dsimp only [wComp, wComponent]
      let m12 : WMap A C := ⟨m₁.1 ≫ m₂.1, fun l i ↦
        let m := mid m₁.1 m₂.1 i
        m₁.2 m.1.1 ⟨i.1, mid_alpha m₁.1 m₂.1 i⟩ ≫ m₂.2 l m.1⟩
      let Q :=
        (((∀ l : idx C.1, Rect 1 (fiber m₂.1 l)) ×
          (∀ (l : idx C.1) (j : fiber m₂.1 l) (c : idx (C.2 l)), Rect k (fiber (m₂.2 l j) c))) ×
        ((∀ j : idx B.1, Rect 1 (fiber m₁.1 j)) ×
          (∀ (j : idx B.1) (i : fiber m₁.1 j) (b : idx (B.2 j)), Rect k (fiber (m₁.2 j i) b))))
      have hF : Continuous (show Q → (∀ l : idx C.1, Rect 1 (fiber m12.1 l)) from
          fun q ↦ (compRect 1 (⟨m₁.1, q.2.1⟩, ⟨m₂.1, q.1.1⟩)).2) := by
        dsimp only [compRect]
        refine continuous_pi fun c ↦ Continuous.subtype_mk ?_ _
        refine continuous_pi fun a ↦ continuous_pi fun i ↦ ?_
        let m := mid m₁.1 m₂.1 a
        have hf₁ : Continuous (fun q : Q ↦ ((q.2.1 m.1.1).1 m.2 i).1) :=
          continuous_fst.comp (((continuous_apply i).comp ((continuous_apply m.2).comp
            (continuous_subtype_val.comp ((continuous_apply m.1.1).comp
              (continuous_fst.comp continuous_snd))))))
        have hf₂ : Continuous (fun q : Q ↦ ((q.2.1 m.1.1).1 m.2 i).2) :=
          continuous_snd.comp (((continuous_apply i).comp ((continuous_apply m.2).comp
            (continuous_subtype_val.comp ((continuous_apply m.1.1).comp
              (continuous_fst.comp continuous_snd))))))
        have hg₁ : Continuous (fun q : Q ↦ ((q.1.1 c).1 m.1 i).1) :=
          continuous_fst.comp (((continuous_apply i).comp ((continuous_apply m.1).comp
            (continuous_subtype_val.comp ((continuous_apply c).comp
              (continuous_fst.comp continuous_fst))))))
        have hg₂ : Continuous (fun q : Q ↦ ((q.1.1 c).1 m.1 i).2) :=
          continuous_snd.comp (((continuous_apply i).comp ((continuous_apply m.1).comp
            (continuous_subtype_val.comp ((continuous_apply c).comp
              (continuous_fst.comp continuous_fst))))))
        exact (hg₁.mul hf₁).prodMk ((hg₁.mul hf₂).add hg₂)
      have hG : Continuous (show Q → (∀ (l : idx C.1) (i : fiber m12.1 l) (c : idx (C.2 l)),
            Rect k (fiber (m12.2 l i) c)) from
          fun q l i ↦
            let m := mid m₁.1 m₂.1 i
            (compRect k (⟨m₁.2 m.1.1 ⟨i.1, mid_alpha m₁.1 m₂.1 i⟩, q.2.2 m.1.1 ⟨i.1, mid_alpha m₁.1 m₂.1 i⟩⟩,
              ⟨m₂.2 l m.1, q.1.2 l m.1⟩)).2) := by
        dsimp only [compRect]
        refine continuous_pi fun l ↦ continuous_pi fun i ↦ continuous_pi fun c ↦
          Continuous.subtype_mk ?_ _
        refine continuous_pi fun a ↦ continuous_pi fun d ↦ ?_
        let m := mid m₁.1 m₂.1 i
        let i' : fiber m₁.1 m.1.1 := ⟨i.1, mid_alpha m₁.1 m₂.1 i⟩
        let mm := mid (m₁.2 m.1.1 i') (m₂.2 l m.1) a
        have hf₁ : Continuous (fun q : Q ↦ ((q.2.2 m.1.1 i' mm.1.1).1 mm.2 d).1) :=
          continuous_fst.comp (((continuous_apply d).comp ((continuous_apply mm.2).comp
            (continuous_subtype_val.comp ((continuous_apply mm.1.1).comp
              ((continuous_apply i').comp ((continuous_apply m.1.1).comp
                (continuous_snd.comp continuous_snd))))))))
        have hf₂ : Continuous (fun q : Q ↦ ((q.2.2 m.1.1 i' mm.1.1).1 mm.2 d).2) :=
          continuous_snd.comp (((continuous_apply d).comp ((continuous_apply mm.2).comp
            (continuous_subtype_val.comp ((continuous_apply mm.1.1).comp
              ((continuous_apply i').comp ((continuous_apply m.1.1).comp
                (continuous_snd.comp continuous_snd))))))))
        have hg₁ : Continuous (fun q : Q ↦ ((q.1.2 l m.1 c).1 mm.1 d).1) :=
          continuous_fst.comp (((continuous_apply d).comp ((continuous_apply mm.1).comp
            (continuous_subtype_val.comp ((continuous_apply c).comp
              ((continuous_apply m.1).comp ((continuous_apply l).comp
                (continuous_snd.comp continuous_fst))))))))
        have hg₂ : Continuous (fun q : Q ↦ ((q.1.2 l m.1 c).1 mm.1 d).2) :=
          continuous_snd.comp (((continuous_apply d).comp ((continuous_apply mm.1).comp
            (continuous_subtype_val.comp ((continuous_apply c).comp
              ((continuous_apply m.1).comp ((continuous_apply l).comp
                (continuous_snd.comp continuous_fst))))))))
        exact (hg₁.mul hf₁).prodMk ((hg₁.mul hf₂).add hg₂)
      exact (continuous_sigmaMk (σ := fun m : WMap A C ↦
        (∀ l : idx C.1, Rect 1 (fiber m.1 l)) ×
        (∀ (l : idx C.1) (i : fiber m.1 l) (c : idx (C.2 l)),
          Rect k (fiber (m.2 l i) c))) (i := m12)).comp (hF.prodMk hG)
    exact h2.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)
  exact h1.comp Homeomorph.sigmaProdDistrib.continuous

def wIdHom (k : ℕ) (A : WObj.{u}) :
    𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ WHomSpace k A A :=
  cgHom (X := 𝟙_ CompactlyGeneratedWeakHausdorff.{u}) (Y := WHomSpace k A A)
    (ContinuousMap.const _ (wId k A))

def wCompHom (k : ℕ) (A B C : WObj.{u}) :
    WHomSpace k A B ⊗ WHomSpace k B C ⟶ WHomSpace k A C :=
  cgHom (X := WHomSpace k A B ⊗ WHomSpace k B C) (Y := WHomSpace k A C)
    ⟨wComp k, continuous_le_dom (compactGeneration_refines _) (wCompCont k A B C)⟩

theorem wHomType_ext {k : ℕ} {A B : WObj.{u}} (p q : WHomType k A B)
    (hβ : p.1.1 = q.1.1)
    (h1 : (⟨p.1.1, p.2.1⟩ : HomType 1 A.1 B.1) = ⟨q.1.1, q.2.1⟩)
    (h2 : ∀ (j : idx B.1) (i : fiber q.1.1 j),
      wComponent p j ⟨i.1, hβ.symm ▸ i.2⟩ = wComponent q j i) :
    p = q := by
  rcases p with ⟨⟨β₁, αs₁⟩, r₁, s₁⟩
  rcases q with ⟨⟨β₂, αs₂⟩, r₂, s₂⟩
  dsimp only at hβ h1 h2
  subst hβ
  have hr : r₁ = r₂ := eq_of_heq (Sigma.ext_iff.mp h1).2
  have hα : αs₁ = αs₂ := by
    funext j i
    exact congrArg Sigma.fst (h2 j i)
  subst hr hα
  congr 1; congr 1
  funext j i
  exact eq_of_heq (Sigma.ext_iff.mp (h2 j i)).2

theorem wComp_id_left (k : ℕ) {A B : WObj.{u}} (f : WHomType k A B) :
    wComp k (wId k A, f) = f := by
  refine wHomType_ext _ _ (Category.id_comp f.1.1)
    (compRect_id_left 1 (⟨f.1.1, f.2.1⟩ : HomType 1 A.1 B.1)) fun j i ↦ ?_
  change compRect k (idRect k (A.2 i.1), wComponent f j i) = wComponent f j i
  exact compRect_id_left k (wComponent f j i)

theorem wComp_id_right (k : ℕ) {A B : WObj.{u}} (f : WHomType k A B) :
    wComp k (f, wId k B) = f := by
  refine wHomType_ext _ _ (Category.comp_id f.1.1)
    (compRect_id_right 1 (⟨f.1.1, f.2.1⟩ : HomType 1 A.1 B.1)) fun j i ↦ ?_
  change compRect k (wComponent f (mid f.1.1 (𝟙 B.1) i).1.1 ⟨i.1, mid_alpha f.1.1 (𝟙 B.1) i⟩,
    wComponent (wId k B) j (mid f.1.1 (𝟙 B.1) i).1) = wComponent f j i
  have hm : mid f.1.1 (𝟙 B.1) i = ⟨⟨j, rfl⟩, ⟨i.1, i.2⟩⟩ := mid_eq f.1.1 (𝟙 B.1) i j i.2
  have hrec : ∀ (m : Σ b : fiber (𝟙 B.1) j, fiber f.1.1 b.1)
      (h : m = ⟨⟨j, rfl⟩, ⟨i.1, i.2⟩⟩)
      (hα : f.1.1.toFun (some i.1) = some m.1.1),
      compRect k (wComponent f m.1.1 ⟨i.1, hα⟩, wComponent (wId k B) j m.1) =
      compRect k (wComponent f j i, idRect k (B.2 j)) := by
    rintro _ rfl _; rfl
  rw [hrec (mid f.1.1 (𝟙 B.1) i) hm (mid_alpha f.1.1 (𝟙 B.1) i)]
  exact compRect_id_right k (wComponent f j i)

theorem wComp_assoc (k : ℕ) {A B C D : WObj.{u}}
    (f : WHomType k A B) (g : WHomType k B C) (h : WHomType k C D) :
    wComp k (wComp k (f, g), h) = wComp k (f, wComp k (g, h)) := by
  refine wHomType_ext _ _ (Category.assoc f.1.1 g.1.1 h.1.1)
    (compRect_assoc 1 (⟨f.1.1, f.2.1⟩ : HomType 1 A.1 B.1) ⟨g.1.1, g.2.1⟩ ⟨h.1.1, h.2.1⟩)
    fun l i ↦ ?_
  cases hf : f.1.1.toFun (some i.1) with
  | none =>
    have ha : h.1.1.toFun (g.1.1.toFun (f.1.1.toFun (some i.1))) = some l := i.2
    rw [hf, g.1.1.map_point, h.1.1.map_point] at ha; cases ha
  | some j =>
    cases hg : g.1.1.toFun (some j) with
    | none =>
      have ha : h.1.1.toFun (g.1.1.toFun (f.1.1.toFun (some i.1))) = some l := i.2
      rw [hf, hg, h.1.1.map_point] at ha; cases ha
    | some m =>
      have hfg : (f.1.1 ≫ g.1.1).toFun (some i.1) = some m := by
        change g.1.1.toFun (f.1.1.toFun (some i.1)) = some m; rw [hf, hg]
      have hh : h.1.1.toFun (some m) = some l := by
        have ha : h.1.1.toFun (g.1.1.toFun (f.1.1.toFun (some i.1))) = some l := i.2
        rwa [hf, hg] at ha
      let iL : fiber (wComp k (wComp k (f, g), h)).1.1 l := ⟨i.1, i.2⟩
      have hL : wComponent (wComp k (wComp k (f, g), h)) l iL =
          compRect k (compRect k (wComponent f j ⟨i.1, hf⟩, wComponent g m ⟨j, hg⟩),
            wComponent h l ⟨m, hh⟩) := by
        change compRect k (wComponent (wComp k (f, g)) (mid (f.1.1 ≫ g.1.1) h.1.1 iL).1.1
          ⟨i.1, mid_alpha (f.1.1 ≫ g.1.1) h.1.1 iL⟩, wComponent h l (mid (f.1.1 ≫ g.1.1) h.1.1 iL).1) = _
        have h1 : ∀ (m₁ : Σ b : fiber h.1.1 l, fiber (f.1.1 ≫ g.1.1) b.1)
            (hm₁ : m₁ = ⟨⟨m, hh⟩, ⟨i.1, hfg⟩⟩)
            (hα₁ : (f.1.1 ≫ g.1.1).toFun (some i.1) = some m₁.1.1),
            compRect k (wComponent (wComp k (f, g)) m₁.1.1 ⟨i.1, hα₁⟩, wComponent h l m₁.1) =
            compRect k (compRect k (wComponent f j ⟨i.1, hf⟩, wComponent g m ⟨j, hg⟩),
              wComponent h l ⟨m, hh⟩) := by
          rintro _ rfl _
          change compRect k (compRect k (wComponent f (mid f.1.1 g.1.1 ⟨i.1, hfg⟩).1.1
            ⟨i.1, mid_alpha f.1.1 g.1.1 ⟨i.1, hfg⟩⟩, wComponent g m (mid f.1.1 g.1.1 ⟨i.1, hfg⟩).1),
            wComponent h l ⟨m, hh⟩) = _
          have h2 : ∀ (m₂ : Σ b : fiber g.1.1 m, fiber f.1.1 b.1)
              (hm₂ : m₂ = ⟨⟨j, hg⟩, ⟨i.1, hf⟩⟩)
              (hα₂ : f.1.1.toFun (some i.1) = some m₂.1.1),
              compRect k (compRect k (wComponent f m₂.1.1 ⟨i.1, hα₂⟩, wComponent g m m₂.1),
                wComponent h l ⟨m, hh⟩) =
              compRect k (compRect k (wComponent f j ⟨i.1, hf⟩, wComponent g m ⟨j, hg⟩),
                wComponent h l ⟨m, hh⟩) := by
            rintro _ rfl _; rfl
          exact h2 (mid f.1.1 g.1.1 ⟨i.1, hfg⟩) (mid_eq f.1.1 g.1.1 ⟨i.1, hfg⟩ j hf) _
        exact h1 (mid (f.1.1 ≫ g.1.1) h.1.1 iL) (mid_eq (f.1.1 ≫ g.1.1) h.1.1 iL m hfg) _
      have hR : wComponent (wComp k (f, wComp k (g, h))) l i =
          compRect k (wComponent f j ⟨i.1, hf⟩,
            compRect k (wComponent g m ⟨j, hg⟩, wComponent h l ⟨m, hh⟩)) := by
        change compRect k (wComponent f (mid f.1.1 (g.1.1 ≫ h.1.1) i).1.1
          ⟨i.1, mid_alpha f.1.1 (g.1.1 ≫ h.1.1) i⟩,
          wComponent (wComp k (g, h)) l (mid f.1.1 (g.1.1 ≫ h.1.1) i).1) = _
        have hgh : (g.1.1 ≫ h.1.1).toFun (some j) = some l := by
          change h.1.1.toFun (g.1.1.toFun (some j)) = some l; rw [hg, hh]
        have h1 : ∀ (m₁ : Σ b : fiber (g.1.1 ≫ h.1.1) l, fiber f.1.1 b.1)
            (hm₁ : m₁ = ⟨⟨j, hgh⟩, ⟨i.1, hf⟩⟩)
            (hα₁ : f.1.1.toFun (some i.1) = some m₁.1.1),
            compRect k (wComponent f m₁.1.1 ⟨i.1, hα₁⟩, wComponent (wComp k (g, h)) l m₁.1) =
            compRect k (wComponent f j ⟨i.1, hf⟩,
              compRect k (wComponent g m ⟨j, hg⟩, wComponent h l ⟨m, hh⟩)) := by
          rintro _ rfl _
          change compRect k (wComponent f j ⟨i.1, hf⟩,
            compRect k (wComponent g (mid g.1.1 h.1.1 ⟨j, hgh⟩).1.1
              ⟨j, mid_alpha g.1.1 h.1.1 ⟨j, hgh⟩⟩, wComponent h l (mid g.1.1 h.1.1 ⟨j, hgh⟩).1)) = _
          have h2 : ∀ (m₂ : Σ b : fiber h.1.1 l, fiber g.1.1 b.1)
              (hm₂ : m₂ = ⟨⟨m, hh⟩, ⟨j, hg⟩⟩)
              (hα₂ : g.1.1.toFun (some j) = some m₂.1.1),
              compRect k (wComponent f j ⟨i.1, hf⟩,
                compRect k (wComponent g m₂.1.1 ⟨j, hα₂⟩, wComponent h l m₂.1)) =
              compRect k (wComponent f j ⟨i.1, hf⟩,
                compRect k (wComponent g m ⟨j, hg⟩, wComponent h l ⟨m, hh⟩)) := by
            rintro _ rfl _; rfl
          exact h2 (mid g.1.1 h.1.1 ⟨j, hgh⟩) (mid_eq g.1.1 h.1.1 ⟨j, hgh⟩ m hg) _
        exact h1 (mid f.1.1 (g.1.1 ≫ h.1.1) i) (mid_eq f.1.1 (g.1.1 ≫ h.1.1) i j hf) _
      change wComponent (wComp k (wComp k (f, g), h)) l iL = wComponent (wComp k (f, wComp k (g, h))) l i
      rw [hL, hR]
      exact compRect_assoc k (wComponent f j ⟨i.1, hf⟩) (wComponent g m ⟨j, hg⟩)
        (wComponent h l ⟨m, hh⟩)

def W (k : ℕ) : TopologicalCategory.{u, u} where
  Obj := WObj.{u}
  enrichment :=
    { Hom := WHomSpace k
      id := wIdHom k
      comp := wCompHom k
      id_comp := fun A B ↦ by
        apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro f
        change wComp k (ConcreteCategory.hom ((λ_ (WHomSpace k A B)).inv ≫
          wIdHom k A ▷ WHomSpace k A B).hom f) = f
        have hp : ConcreteCategory.hom ((λ_ (WHomSpace k A B)).inv ≫
            wIdHom k A ▷ WHomSpace k A B).hom f = (wId k A, f) := by
          change (ConcreteCategory.hom (((λ_ _).inv ≫ wIdHom k A ▷ _) ≫ fst _ _).hom f,
            ConcreteCategory.hom (((λ_ _).inv ≫ wIdHom k A ▷ _) ≫ snd _ _).hom f) = _
          apply Prod.ext <;> dsimp only
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
              CartesianMonoidalCategory.leftUnitor_inv_fst_assoc]; rfl
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
              CartesianMonoidalCategory.leftUnitor_inv_snd]; rfl
        rw [hp]; exact wComp_id_left k f
      comp_id := fun A B ↦ by
        apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro f
        change wComp k (ConcreteCategory.hom ((ρ_ (WHomSpace k A B)).inv ≫
          WHomSpace k A B ◁ wIdHom k B).hom f) = f
        have hp : ConcreteCategory.hom ((ρ_ (WHomSpace k A B)).inv ≫
            WHomSpace k A B ◁ wIdHom k B).hom f = (f, wId k B) := by
          change (ConcreteCategory.hom (((ρ_ _).inv ≫ _ ◁ wIdHom k B) ≫ fst _ _).hom f,
            ConcreteCategory.hom (((ρ_ _).inv ≫ _ ◁ wIdHom k B) ≫ snd _ _).hom f) = _
          apply Prod.ext <;> dsimp only
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
              CartesianMonoidalCategory.rightUnitor_inv_fst]; rfl
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
              CartesianMonoidalCategory.rightUnitor_inv_snd_assoc]; rfl
        rw [hp]; exact wComp_id_right k f
      assoc := fun A B C D ↦ by
        apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro x
        let f : WHomType k A B := x.1
        let g : WHomType k B C := x.2.1
        let h : WHomType k C D := x.2.2
        change wComp k (ConcreteCategory.hom ((α_ (WHomSpace k A B) (WHomSpace k B C)
            (WHomSpace k C D)).inv ≫ wCompHom k A B C ▷ WHomSpace k C D).hom x) =
          wComp k (ConcreteCategory.hom (WHomSpace k A B ◁ wCompHom k B C D).hom x)
        have hL : ConcreteCategory.hom ((α_ (WHomSpace k A B) (WHomSpace k B C)
            (WHomSpace k C D)).inv ≫ wCompHom k A B C ▷ WHomSpace k C D).hom x =
            (wComp k (f, g), h) := by
          change (ConcreteCategory.hom (((α_ _ _ _).inv ≫ wCompHom k A B C ▷ _) ≫ fst _ _).hom x,
            ConcreteCategory.hom (((α_ _ _ _).inv ≫ wCompHom k A B C ▷ _) ≫ snd _ _).hom x) = _
          apply Prod.ext <;> dsimp only
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
            change wComp k (ConcreteCategory.hom
              (((α_ (WHomSpace k A B) (WHomSpace k B C) (WHomSpace k C D)).inv ≫
                fst _ _) ≫ fst _ _).hom x,
              ConcreteCategory.hom
              (((α_ (WHomSpace k A B) (WHomSpace k B C) (WHomSpace k C D)).inv ≫
                fst _ _) ≫ snd _ _).hom x) = wComp k (f, g)
            congr 1; apply Prod.ext <;> dsimp only
            · rw [Category.assoc, CartesianMonoidalCategory.associator_inv_fst_fst]; rfl
            · rw [Category.assoc, CartesianMonoidalCategory.associator_inv_fst_snd]; rfl
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
              CartesianMonoidalCategory.associator_inv_snd]; rfl
        have hR : ConcreteCategory.hom (WHomSpace k A B ◁ wCompHom k B C D).hom x =
            (f, wComp k (g, h)) := by
          change (ConcreteCategory.hom ((_ ◁ wCompHom k B C D) ≫ fst _ _).hom x,
            ConcreteCategory.hom ((_ ◁ wCompHom k B C D) ≫ snd _ _).hom x) = _
          apply Prod.ext
          · rw [CartesianMonoidalCategory.whiskerLeft_fst]; rfl
          · rw [CartesianMonoidalCategory.whiskerLeft_snd]; rfl
        rw [hL, hR]; exact wComp_assoc k f g h }

def projW1Map (k : ℕ) (A B : WObj.{u}) : WHomSpace k A B ⟶ HomSpace 1 A.1 B.1 :=
  cgHom (X := WHomSpace k A B) (Y := HomSpace 1 A.1 B.1)
    ⟨fun p ↦ ⟨p.1.1, p.2.1⟩, by
      refine continuous_sigma fun m ↦
        (continuous_sigmaMk (σ := fun β : A.1 ⟶ B.1 ↦ ∀ j : idx B.1, Rect 1 (fiber β j))
          (i := m.1)).comp continuous_fst⟩

def tProjW1 (k : ℕ) : W.{u} k ⟶ tE.{u} 1 :=
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (W k) := (W k).enrichment
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tE 1) := (tE 1).enrichment
  { obj := fun A : WObj.{u} ↦ A.1
    map := fun (A B : WObj.{u}) ↦ projW1Map k A B
    map_id := fun _ ↦ by
      apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro _; rfl
    map_comp := fun (A B C : WObj.{u}) ↦ by
      apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro x
      let f : WHomType k A B := x.1
      let g : WHomType k B C := x.2
      have hR : ConcreteCategory.hom (projW1Map k A B ⊗ₘ projW1Map k B C).hom x =
          (⟨f.1.1, f.2.1⟩, ⟨g.1.1, g.2.1⟩) := by
        change (ConcreteCategory.hom ((projW1Map k A B ⊗ₘ projW1Map k B C) ≫ fst _ _).hom x,
          ConcreteCategory.hom ((projW1Map k A B ⊗ₘ projW1Map k B C) ≫ snd _ _).hom x) = _
        apply Prod.ext <;> dsimp only
        · rw [CartesianMonoidalCategory.tensorHom_fst]; rfl
        · rw [CartesianMonoidalCategory.tensorHom_snd]; rfl
      change (⟨(wComp k (f, g)).1.1, (wComp k (f, g)).2.1⟩ : HomType 1 A.1 C.1) =
        compRect 1 (ConcreteCategory.hom (projW1Map k A B ⊗ₘ projW1Map k B C).hom x)
      rw [hR]; rfl }

def totalObj (A : WObj.{u}) : FinitePointed.{u} :=
  FinitePointed.obj (∑ i : Fin A.1.arity, (A.2 ⟨i⟩).arity)

def totalMapOf {A B : WObj.{u}} (m : WMap A B) : totalObj A ⟶ totalObj B :=
  ⟨fun x ↦ match x with
    | none => none
    | some z =>
      let ia := finSigmaFinEquiv.symm z.down
      match hβ : m.1.toFun (some ⟨ia.1⟩) with
      | none => none
      | some j =>
        ((m.2 j ⟨⟨ia.1⟩, hβ⟩).toFun (some ⟨ia.2⟩)).map fun b ↦
          ⟨finSigmaFinEquiv (⟨j.down, b.down⟩ : Σ x : Fin B.1.arity, Fin (B.2 ⟨x⟩).arity)⟩, rfl⟩

abbrev totalMap {k : ℕ} {A B : WObj.{u}} (p : WHomType k A B) : totalObj A ⟶ totalObj B :=
  totalMapOf p.1

theorem totalMapOf_some_none {A B : WObj.{u}} (m : WMap A B) (z : idx (totalObj A))
    (hβ : m.1.toFun (some ⟨(finSigmaFinEquiv.symm z.down).1⟩) = none) :
    (totalMapOf m).toFun (some z) = none := by
  dsimp only [totalMapOf]
  split
  · rfl
  · rename_i j hj; rw [hβ] at hj; cases hj

theorem totalMapOf_some_some {A B : WObj.{u}} (m : WMap A B)
    (z : idx (totalObj A)) (j : idx B.1)
    (hβ : m.1.toFun (some ⟨(finSigmaFinEquiv.symm z.down).1⟩) = some j) :
    (totalMapOf m).toFun (some z) =
      ((m.2 j ⟨⟨(finSigmaFinEquiv.symm z.down).1⟩, hβ⟩).toFun
        (some ⟨(finSigmaFinEquiv.symm z.down).2⟩)).map fun b ↦
        ⟨finSigmaFinEquiv (⟨j.down, b.down⟩ : Σ x : Fin B.1.arity, Fin (B.2 ⟨x⟩).arity)⟩ := by
  dsimp only [totalMapOf]
  split
  · rename_i hn; rw [hβ] at hn; cases hn
  · rename_i j' hj'
    have hjj : j' = j := Option.some.inj (hj'.symm.trans hβ)
    subst hjj; rfl

theorem splitTotal_fst {A B : WObj.{u}} (m : WMap A B)
    (c : idx (totalObj B)) (x : fiber (totalMapOf m) c) :
    m.1.toFun (some ⟨(finSigmaFinEquiv.symm x.1.down).1⟩) =
      some ⟨(finSigmaFinEquiv.symm c.down).1⟩ := by
  have hx := x.2
  cases hβ : m.1.toFun (some ⟨(finSigmaFinEquiv.symm x.1.down).1⟩) with
  | none =>
    rw [totalMapOf_some_none m x.1 hβ] at hx; cases hx
  | some j =>
    rw [totalMapOf_some_some m x.1 j hβ] at hx
    cases hf : (m.2 j ⟨⟨(finSigmaFinEquiv.symm x.1.down).1⟩, hβ⟩).toFun
        (some ⟨(finSigmaFinEquiv.symm x.1.down).2⟩) with
    | none => rw [hf] at hx; cases hx
    | some b =>
      rw [hf] at hx
      have hc : (⟨finSigmaFinEquiv (⟨j.down, b.down⟩ :
          Σ x : Fin B.1.arity, Fin (B.2 ⟨x⟩).arity)⟩ : idx (totalObj B)) = c :=
        Option.some.inj hx
      have hjb : (⟨j.down, b.down⟩ : Σ j : Fin B.1.arity, Fin (B.2 ⟨j⟩).arity) =
          finSigmaFinEquiv.symm c.down :=
        finSigmaFinEquiv.injective
          ((congrArg ULift.down hc).trans (finSigmaFinEquiv.apply_symm_apply c.down).symm)
      have hj : j = ⟨(finSigmaFinEquiv.symm c.down).1⟩ := by
        apply ULift.ext; exact congrArg Sigma.fst hjb
      exact congrArg some hj

theorem splitTotal_snd {A B : WObj.{u}} (m : WMap A B)
    (c : idx (totalObj B)) (x : fiber (totalMapOf m) c) :
    (m.2 ⟨(finSigmaFinEquiv.symm c.down).1⟩
        ⟨⟨(finSigmaFinEquiv.symm x.1.down).1⟩, splitTotal_fst m c x⟩).toFun
      (some ⟨(finSigmaFinEquiv.symm x.1.down).2⟩) =
      some ⟨(finSigmaFinEquiv.symm c.down).2⟩ := by
  have hx := x.2
  rw [totalMapOf_some_some m x.1 ⟨(finSigmaFinEquiv.symm c.down).1⟩
    (splitTotal_fst m c x)] at hx
  cases hf : (m.2 ⟨(finSigmaFinEquiv.symm c.down).1⟩
      ⟨⟨(finSigmaFinEquiv.symm x.1.down).1⟩, splitTotal_fst m c x⟩).toFun
      (some ⟨(finSigmaFinEquiv.symm x.1.down).2⟩) with
  | none => rw [hf] at hx; cases hx
  | some b =>
    rw [hf] at hx
    have hc : (⟨finSigmaFinEquiv (⟨(finSigmaFinEquiv.symm c.down).1, b.down⟩ :
        Σ x : Fin B.1.arity, Fin (B.2 ⟨x⟩).arity)⟩ : idx (totalObj B)) = c :=
      Option.some.inj hx
    have hjb : (⟨(finSigmaFinEquiv.symm c.down).1, b.down⟩ :
        Σ j : Fin B.1.arity, Fin (B.2 ⟨j⟩).arity) = finSigmaFinEquiv.symm c.down :=
      finSigmaFinEquiv.injective
        ((congrArg ULift.down hc).trans (finSigmaFinEquiv.apply_symm_apply c.down).symm)
    have hb : b = ⟨(finSigmaFinEquiv.symm c.down).2⟩ := by
      apply ULift.ext; exact eq_of_heq (Sigma.ext_iff.mp hjb).2
    exact congrArg some hb

def thetaRect (k : ℕ) {A B : WObj.{u}} (p : WHomType k A B) :
    HomType (k + 1) (totalObj A) (totalObj B) :=
  ⟨totalMapOf p.1, fun c ↦
    let jb := finSigmaFinEquiv.symm c.down
    ⟨fun x d ↦
      let ia := finSigmaFinEquiv.symm x.1.down
      Fin.cases ((p.2.1 ⟨jb.1⟩).1 ⟨⟨ia.1⟩, splitTotal_fst p.1 c x⟩ 0)
        (fun d' ↦ (p.2.2 ⟨jb.1⟩ ⟨⟨ia.1⟩, splitTotal_fst p.1 c x⟩ ⟨jb.2⟩).1
          ⟨⟨ia.2⟩, splitTotal_snd p.1 c x⟩ d') d,
    by
      refine ⟨fun x d ↦ ?_, fun q₁ q₂ h ↦ ?_⟩
      · cases d using Fin.cases with
        | zero => exact (p.2.1 ⟨jb.1⟩).2.1 _ 0
        | succ d' => exact (p.2.2 ⟨jb.1⟩ _ ⟨jb.2⟩).2.1 _ d'
      · let ia₁ := finSigmaFinEquiv.symm q₁.2.1.down
        let ia₂ := finSigmaFinEquiv.symm q₂.2.1.down
        have h0 := (p.2.1 ⟨jb.1⟩).2.2
          (a₁ := ((fun _ : Fin 1 ↦ q₁.1 0), ⟨⟨ia₁.1⟩, splitTotal_fst p.1 c q₁.2⟩))
          (a₂ := ((fun _ : Fin 1 ↦ q₂.1 0), ⟨⟨ia₂.1⟩, splitTotal_fst p.1 c q₂.2⟩)) (by
            funext t
            have ht : t = 0 := Subsingleton.elim t 0
            subst ht
            exact congrFun h 0)
        have hq0 : q₁.1 0 = q₂.1 0 := congrFun (congrArg Prod.fst h0) 0
        have hi : ia₁.1 = ia₂.1 :=
          congrArg (fun z : fiber p.1.1 ⟨jb.1⟩ ↦ z.1.down) (congrArg Prod.snd h0)
        have haux : ∀ {i₁ i₂ : Fin A.1.arity} (heq : i₁ = i₂)
            (hβ₁ : p.1.1.toFun (some ⟨i₁⟩) = some ⟨jb.1⟩)
            (hβ₂ : p.1.1.toFun (some ⟨i₂⟩) = some ⟨jb.1⟩)
            (a₁ : Fin (A.2 ⟨i₁⟩).arity) (a₂ : Fin (A.2 ⟨i₂⟩).arity)
            (hf₁ : (p.1.2 ⟨jb.1⟩ ⟨⟨i₁⟩, hβ₁⟩).toFun (some ⟨a₁⟩) = some ⟨jb.2⟩)
            (hf₂ : (p.1.2 ⟨jb.1⟩ ⟨⟨i₂⟩, hβ₂⟩).toFun (some ⟨a₂⟩) = some ⟨jb.2⟩),
            (fun d' : Fin k ↦
              ((p.2.2 ⟨jb.1⟩ ⟨⟨i₁⟩, hβ₁⟩ ⟨jb.2⟩).1 ⟨⟨a₁⟩, hf₁⟩ d').1 * (q₁.1 d'.succ).1 +
              ((p.2.2 ⟨jb.1⟩ ⟨⟨i₁⟩, hβ₁⟩ ⟨jb.2⟩).1 ⟨⟨a₁⟩, hf₁⟩ d').2) =
            (fun d' : Fin k ↦
              ((p.2.2 ⟨jb.1⟩ ⟨⟨i₂⟩, hβ₂⟩ ⟨jb.2⟩).1 ⟨⟨a₂⟩, hf₂⟩ d').1 * (q₂.1 d'.succ).1 +
              ((p.2.2 ⟨jb.1⟩ ⟨⟨i₂⟩, hβ₂⟩ ⟨jb.2⟩).1 ⟨⟨a₂⟩, hf₂⟩ d').2) →
            (∀ d' : Fin k, q₁.1 d'.succ = q₂.1 d'.succ) ∧ HEq a₁ a₂ := by
          intro i₁ i₂ heq hβ₁ hβ₂ a₁ a₂ hf₁ hf₂ he
          subst heq
          have hk := (p.2.2 ⟨jb.1⟩ ⟨⟨i₁⟩, hβ₁⟩ ⟨jb.2⟩).2.2
            (a₁ := ((fun d' : Fin k ↦ q₁.1 d'.succ), ⟨⟨a₁⟩, hf₁⟩))
            (a₂ := ((fun d' : Fin k ↦ q₂.1 d'.succ), ⟨⟨a₂⟩, hf₂⟩)) he
          exact ⟨fun d' ↦ congrFun (congrArg Prod.fst hk) d',
            heq_of_eq (congrArg (fun z : fiber (p.1.2 ⟨jb.1⟩ ⟨⟨i₁⟩, hβ₁⟩) ⟨jb.2⟩ ↦ z.1.down)
              (congrArg Prod.snd hk))⟩
        obtain ⟨hqsucc, ha⟩ := haux hi (splitTotal_fst p.1 c q₁.2)
          (splitTotal_fst p.1 c q₂.2) ia₁.2 ia₂.2
          (splitTotal_snd p.1 c q₁.2) (splitTotal_snd p.1 c q₂.2) (by
            funext d'; exact congrFun h d'.succ)
        apply Prod.ext
        · funext d
          cases d using Fin.cases with
          | zero => exact hq0
          | succ d' => exact hqsucc d'
        · apply Subtype.ext; apply ULift.ext
          apply finSigmaFinEquiv.symm.injective
          exact Sigma.ext hi ha⟩⟩

theorem thetaCont (k : ℕ) (A B : WObj.{u}) :
    Continuous (thetaRect k (A := A) (B := B)) := by
  refine continuous_sigma fun m ↦ ?_
  dsimp only [thetaRect]
  refine continuous_sigmaMk.comp ?_
  refine continuous_pi fun c ↦ Continuous.subtype_mk ?_ _
  refine continuous_pi fun x ↦ continuous_pi fun d ↦ ?_
  cases d using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero]
    let j : idx B.1 := ⟨(finSigmaFinEquiv.symm c.down).1⟩
    let i : fiber m.1 j := ⟨⟨(finSigmaFinEquiv.symm x.1.down).1⟩, splitTotal_fst m c x⟩
    exact (continuous_apply (0 : Fin 1)).comp ((continuous_apply i).comp
      (continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)))
  | succ d' =>
    simp only [Fin.cases_succ]
    let j : idx B.1 := ⟨(finSigmaFinEquiv.symm c.down).1⟩
    let i : fiber m.1 j := ⟨⟨(finSigmaFinEquiv.symm x.1.down).1⟩, splitTotal_fst m c x⟩
    let b : idx (B.2 j) := ⟨(finSigmaFinEquiv.symm c.down).2⟩
    let a' : fiber (m.2 j i) b := ⟨⟨(finSigmaFinEquiv.symm x.1.down).2⟩, splitTotal_snd m c x⟩
    have h1 : Continuous (fun q : (∀ j' : idx B.1, Rect 1 (fiber m.1 j')) ×
        (∀ (j' : idx B.1) (i' : fiber m.1 j') (b' : idx (B.2 j')),
          Rect k (fiber (m.2 j' i') b')) ↦ q.2 j i b) :=
      (continuous_apply b).comp ((continuous_apply i).comp ((continuous_apply j).comp continuous_snd))
    exact (continuous_apply d').comp ((continuous_apply a').comp (continuous_subtype_val.comp h1))

theorem ulift_finSigmaFinEquiv_symm_snd_heq {A : WObj.{u}} (j : idx A.1) (b : idx (A.2 j)) :
    HEq b (⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv
      (⟨j.down, b.down⟩ : Σ x : Fin A.1.arity, Fin (A.2 ⟨x⟩).arity))).2⟩ :
      idx (A.2 ⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv
        (⟨j.down, b.down⟩ : Σ x : Fin A.1.arity, Fin (A.2 ⟨x⟩).arity))).1⟩)) := by
  have h : ∀ (p q : Σ x : Fin A.1.arity, Fin (A.2 ⟨x⟩).arity), p = q →
      HEq (⟨p.2⟩ : idx (A.2 ⟨p.1⟩)) (⟨q.2⟩ : idx (A.2 ⟨q.1⟩)) := by
    rintro p _ rfl; exact HEq.rfl
  exact h ⟨j.down, b.down⟩ _ (Equiv.symm_apply_apply finSigmaFinEquiv _).symm

theorem totalMap_id (k : ℕ) (A : WObj.{u}) :
    totalMap (wId k A) = 𝟙 (totalObj A) := by
  apply Pointed.Hom.ext; funext x
  cases x with
  | none => rfl
  | some z =>
    rw [totalMapOf_some_some (wId k A).1 z ⟨(finSigmaFinEquiv.symm z.down).1⟩ rfl]
    change some ⟨finSigmaFinEquiv (finSigmaFinEquiv.symm z.down)⟩ = some z
    congr 1; apply ULift.ext; exact finSigmaFinEquiv.apply_symm_apply z.down

theorem totalMap_comp {k : ℕ} {A B C : WObj.{u}}
    (f : WHomType k A B) (g : WHomType k B C) :
    totalMap (wComp k (f, g)) = totalMap f ≫ totalMap g := by
  apply Pointed.Hom.ext; funext z
  cases z with
  | none => rfl
  | some z =>
    let ia := finSigmaFinEquiv.symm z.down
    change (totalMapOf (wComp k (f, g)).1).toFun (some z) =
      (totalMapOf g.1).toFun ((totalMapOf f.1).toFun (some z))
    cases h1 : f.1.1.toFun (some ⟨ia.1⟩) with
    | none =>
      have h12 : (wComp k (f, g)).1.1.toFun (some ⟨ia.1⟩) = none := by
        change g.1.1.toFun (f.1.1.toFun (some ⟨ia.1⟩)) = none; rw [h1]; exact g.1.1.map_point
      rw [totalMapOf_some_none (wComp k (f, g)).1 z h12, totalMapOf_some_none f.1 z h1]; rfl
    | some j =>
      cases h2 : g.1.1.toFun (some j) with
      | none =>
        have h12 : (wComp k (f, g)).1.1.toFun (some ⟨ia.1⟩) = none := by
          change g.1.1.toFun (f.1.1.toFun (some ⟨ia.1⟩)) = none; rw [h1, h2]
        rw [totalMapOf_some_none (wComp k (f, g)).1 z h12, totalMapOf_some_some f.1 z j h1]
        cases (f.1.2 j ⟨⟨ia.1⟩, h1⟩).toFun (some ⟨ia.2⟩) with
        | none => rfl
        | some b =>
          exact (totalMapOf_some_none g.1
            ⟨finSigmaFinEquiv (⟨j.down, b.down⟩ : Σ x : Fin B.1.arity, Fin (B.2 ⟨x⟩).arity)⟩
            (by simpa using h2)).symm
      | some l =>
        have h12 : (wComp k (f, g)).1.1.toFun (some ⟨ia.1⟩) = some l := by
          change g.1.1.toFun (f.1.1.toFun (some ⟨ia.1⟩)) = some l; rw [h1, h2]
        rw [totalMapOf_some_some (wComp k (f, g)).1 z l h12, totalMapOf_some_some f.1 z j h1]
        have hcomp : (wComp k (f, g)).1.2 l ⟨⟨ia.1⟩, h12⟩ =
            f.1.2 j ⟨⟨ia.1⟩, h1⟩ ≫ g.1.2 l ⟨j, h2⟩ := by
          dsimp only [wComp]
          have hrec : ∀ (m : Σ b : fiber g.1.1 l, fiber f.1.1 b.1)
              (hm : m = ⟨⟨j, h2⟩, ⟨⟨ia.1⟩, h1⟩⟩)
              (hα : f.1.1.toFun (some ⟨ia.1⟩) = some m.1.1),
              f.1.2 m.1.1 ⟨⟨ia.1⟩, hα⟩ ≫ g.1.2 l m.1 =
              f.1.2 j ⟨⟨ia.1⟩, h1⟩ ≫ g.1.2 l ⟨j, h2⟩ := by
            rintro _ rfl _; rfl
          exact hrec (mid f.1.1 g.1.1 ⟨⟨ia.1⟩, h12⟩) (mid_eq f.1.1 g.1.1 ⟨⟨ia.1⟩, h12⟩ j h1) _
        rw [hcomp]
        cases hf : (f.1.2 j ⟨⟨ia.1⟩, h1⟩).toFun (some ⟨ia.2⟩) with
        | none =>
          change ((g.1.2 l ⟨j, h2⟩).toFun ((f.1.2 j ⟨⟨ia.1⟩, h1⟩).toFun (some ⟨ia.2⟩))).map _ = none
          rw [hf, (g.1.2 l ⟨j, h2⟩).map_point]; rfl
        | some b =>
          let jb : idx (totalObj B) :=
            ⟨finSigmaFinEquiv (⟨j.down, b.down⟩ : Σ x : Fin B.1.arity, Fin (B.2 ⟨x⟩).arity)⟩
          have htg := totalMapOf_some_some g.1 jb l (by simpa [jb] using h2)
          change ((g.1.2 l ⟨j, h2⟩).toFun ((f.1.2 j ⟨⟨ia.1⟩, h1⟩).toFun (some ⟨ia.2⟩))).map _ =
            (totalMapOf g.1).toFun (some jb)
          rw [hf, htg]
          have hrec : ∀ {j₁ j₂ : idx B.1} (hj : j₁ = j₂)
              (h2₁ : g.1.1.toFun (some j₁) = some l) (h2₂ : g.1.1.toFun (some j₂) = some l)
              {b₁ : idx (B.2 j₁)} {b₂ : idx (B.2 j₂)} (hb : HEq b₁ b₂),
              (g.1.2 l ⟨j₁, h2₁⟩).toFun (some b₁) = (g.1.2 l ⟨j₂, h2₂⟩).toFun (some b₂) := by
            rintro j₁ _ rfl _ _ b₁ _ rfl; rfl
          have hjeq : j = ⟨(finSigmaFinEquiv.symm jb.down).1⟩ := by
            apply ULift.ext; simp [jb]
          have hbeq : HEq b (⟨(finSigmaFinEquiv.symm jb.down).2⟩ :
              idx (B.2 ⟨(finSigmaFinEquiv.symm jb.down).1⟩)) :=
            ulift_finSigmaFinEquiv_symm_snd_heq (A := B) j b
          rw [hrec hjeq h2 (by simpa [jb] using h2) hbeq]

theorem thetaRect_id (k : ℕ) (A : WObj.{u}) :
    thetaRect k (wId k A) = idRect (k + 1) (totalObj A) := by
  refine homType_ext (totalMap_id k A) fun c x d ↦ ?_
  dsimp only [thetaRect, idRect]
  cases d using Fin.cases with
  | zero => rfl
  | succ d' =>
    simp only [Fin.cases_succ]
    dsimp only [wId]
    have hrec : ∀ {i j : idx A.1} (h : i = j) (a : idx (A.2 i)) (b : idx (A.2 j))
        (hp : (Eq.rec (motive := fun y _ ↦ A.2 i ⟶ A.2 y) (𝟙 (A.2 i)) h).toFun (some a) = some b),
        (Eq.rec (motive := fun x (h' : i = x) ↦
          ∀ b' : idx (A.2 x),
            Rect k (fiber (Eq.rec (motive := fun y _ ↦ A.2 i ⟶ A.2 y) (𝟙 (A.2 i)) h') b'))
          (idRect k (A.2 i)).2 h b).1 ⟨a, hp⟩ d' = (1, 0) := by
      rintro i _ rfl _ _ _; rfl
    exact hrec _ _ _ _

theorem thetaRect_comp (k : ℕ) {A B C : WObj.{u}}
    (f : WHomType k A B) (g : WHomType k B C) :
    thetaRect k (wComp k (f, g)) = compRect (k + 1) (thetaRect k f, thetaRect k g) := by
  refine homType_ext (totalMap_comp f g) fun c a d ↦ ?_
  let a' : fiber (totalMap (wComp k (f, g))) c := ⟨a.1, (totalMap_comp f g).symm ▸ a.2⟩
  let lc := finSigmaFinEquiv.symm c.down
  let ia := finSigmaFinEquiv.symm a.1.down
  have hfg1 : (f.1.1 ≫ g.1.1).toFun (some ⟨ia.1⟩) = some ⟨lc.1⟩ :=
    splitTotal_fst (wComp k (f, g)).1 c a'
  cases h1 : f.1.1.toFun (some ⟨ia.1⟩) with
  | none =>
    have h := hfg1; change g.1.1.toFun (f.1.1.toFun (some ⟨ia.1⟩)) = some ⟨lc.1⟩ at h
    rw [h1, g.1.1.map_point] at h; cases h
  | some j =>
    have h2 : g.1.1.toFun (some j) = some ⟨lc.1⟩ := by
      have h := hfg1; change g.1.1.toFun (f.1.1.toFun (some ⟨ia.1⟩)) = some ⟨lc.1⟩ at h
      rwa [h1] at h
    have hcomp2 : wComponent (wComp k (f, g)) ⟨lc.1⟩ ⟨⟨ia.1⟩, hfg1⟩ =
        compRect k (wComponent f j ⟨⟨ia.1⟩, h1⟩, wComponent g ⟨lc.1⟩ ⟨j, h2⟩) := by
      change compRect k (wComponent f (mid f.1.1 g.1.1 ⟨⟨ia.1⟩, hfg1⟩).1.1
        ⟨⟨ia.1⟩, mid_alpha f.1.1 g.1.1 ⟨⟨ia.1⟩, hfg1⟩⟩,
        wComponent g ⟨lc.1⟩ (mid f.1.1 g.1.1 ⟨⟨ia.1⟩, hfg1⟩).1) = _
      have hrec : ∀ (m : Σ b : fiber g.1.1 ⟨lc.1⟩, fiber f.1.1 b.1)
          (hm : m = ⟨⟨j, h2⟩, ⟨⟨ia.1⟩, h1⟩⟩)
          (hα : f.1.1.toFun (some ⟨ia.1⟩) = some m.1.1),
          compRect k (wComponent f m.1.1 ⟨⟨ia.1⟩, hα⟩, wComponent g ⟨lc.1⟩ m.1) =
          compRect k (wComponent f j ⟨⟨ia.1⟩, h1⟩, wComponent g ⟨lc.1⟩ ⟨j, h2⟩) := by
        rintro _ rfl _; rfl
      exact hrec (mid f.1.1 g.1.1 ⟨⟨ia.1⟩, hfg1⟩) (mid_eq f.1.1 g.1.1 ⟨⟨ia.1⟩, hfg1⟩ j h1) _
    have hfg2 : ((f.1.2 j ⟨⟨ia.1⟩, h1⟩) ≫ (g.1.2 ⟨lc.1⟩ ⟨j, h2⟩)).toFun (some ⟨ia.2⟩) =
        some ⟨lc.2⟩ := by
      have h := splitTotal_snd (wComp k (f, g)).1 c a'
      have hf1eq : (wComp k (f, g)).1.2 ⟨lc.1⟩ ⟨⟨ia.1⟩, hfg1⟩ =
          f.1.2 j ⟨⟨ia.1⟩, h1⟩ ≫ g.1.2 ⟨lc.1⟩ ⟨j, h2⟩ := congrArg Sigma.fst hcomp2
      rwa [hf1eq] at h
    cases hf1 : (f.1.2 j ⟨⟨ia.1⟩, h1⟩).toFun (some ⟨ia.2⟩) with
    | none =>
      have h := hfg2
      change (g.1.2 ⟨lc.1⟩ ⟨j, h2⟩).toFun ((f.1.2 j ⟨⟨ia.1⟩, h1⟩).toFun (some ⟨ia.2⟩)) = some ⟨lc.2⟩ at h
      rw [hf1, (g.1.2 ⟨lc.1⟩ ⟨j, h2⟩).map_point] at h; cases h
    | some b =>
      have hg1 : (g.1.2 ⟨lc.1⟩ ⟨j, h2⟩).toFun (some b) = some ⟨lc.2⟩ := by
        have h := hfg2
        change (g.1.2 ⟨lc.1⟩ ⟨j, h2⟩).toFun ((f.1.2 j ⟨⟨ia.1⟩, h1⟩).toFun (some ⟨ia.2⟩)) = some ⟨lc.2⟩ at h
        rwa [hf1] at h
      let jb : idx (totalObj B) :=
        ⟨finSigmaFinEquiv (⟨j.down, b.down⟩ : Σ x : Fin B.1.arity, Fin (B.2 ⟨x⟩).arity)⟩
      have htf : (totalMap f).toFun (some a.1) = some jb := by
        rw [totalMapOf_some_some f.1 a.1 j h1, hf1]; rfl
      have htg : (totalMap g).toFun (some jb) = some c := by
        have ha : (totalMap g).toFun ((totalMap f).toFun (some a.1)) = some c := a.2
        rwa [htf] at ha
      dsimp only [thetaRect, compRect]
      rw [mid_eq (totalMap f) (totalMap g) a jb htf]
      cases d using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero]
        dsimp only [wComp, compRect]
        rw [mid_eq f.1.1 g.1.1 ⟨⟨ia.1⟩, hfg1⟩ j h1]
        have hrec0 : ∀ {x y : idx B.1} (h : x = y)
            (hx : f.1.1.toFun (some ⟨ia.1⟩) = some x) (hy : f.1.1.toFun (some ⟨ia.1⟩) = some y)
            (hx' : g.1.1.toFun (some x) = some ⟨lc.1⟩) (hy' : g.1.1.toFun (some y) = some ⟨lc.1⟩),
            ((g.2.1 ⟨lc.1⟩).1 ⟨x, hx'⟩ 0).1 * ((f.2.1 x).1 ⟨⟨ia.1⟩, hx⟩ 0).1 =
              ((g.2.1 ⟨lc.1⟩).1 ⟨y, hy'⟩ 0).1 * ((f.2.1 y).1 ⟨⟨ia.1⟩, hy⟩ 0).1 ∧
            ((g.2.1 ⟨lc.1⟩).1 ⟨x, hx'⟩ 0).1 * ((f.2.1 x).1 ⟨⟨ia.1⟩, hx⟩ 0).2 +
              ((g.2.1 ⟨lc.1⟩).1 ⟨x, hx'⟩ 0).2 =
              ((g.2.1 ⟨lc.1⟩).1 ⟨y, hy'⟩ 0).1 * ((f.2.1 y).1 ⟨⟨ia.1⟩, hy⟩ 0).2 +
              ((g.2.1 ⟨lc.1⟩).1 ⟨y, hy'⟩ 0).2 := by
          rintro x _ rfl _ _ _ _; exact ⟨rfl, rfl⟩
        have hjeq : j = ⟨(finSigmaFinEquiv.symm jb.down).1⟩ := by
          apply ULift.ext; simp [jb]
        have hr := hrec0 hjeq h1 (splitTotal_fst f.1 jb ⟨a.1, htf⟩) h2
          (splitTotal_fst g.1 c ⟨jb, htg⟩)
        exact Prod.ext hr.1 hr.2
      | succ d' =>
        simp only [Fin.cases_succ]
        have hrec1 : ∀ (p₁ p₂ : HomType k (A.2 ⟨ia.1⟩) (C.2 ⟨lc.1⟩)) (heq : p₁ = p₂)
            (hx₁ : p₁.1.toFun (some ⟨ia.2⟩) = some ⟨lc.2⟩)
            (hx₂ : p₂.1.toFun (some ⟨ia.2⟩) = some ⟨lc.2⟩),
            (p₁.2 ⟨lc.2⟩).1 ⟨⟨ia.2⟩, hx₁⟩ d' = (p₂.2 ⟨lc.2⟩).1 ⟨⟨ia.2⟩, hx₂⟩ d' := by
          intro p₁ p₂ heq hx₁ hx₂; subst heq; rfl
        have hLHS := hrec1 (wComponent (wComp k (f, g)) ⟨lc.1⟩ ⟨⟨ia.1⟩, hfg1⟩)
          (compRect k (wComponent f j ⟨⟨ia.1⟩, h1⟩, wComponent g ⟨lc.1⟩ ⟨j, h2⟩))
          hcomp2 (splitTotal_snd (wComp k (f, g)).1 c a') hfg2
        dsimp only [wComponent] at hLHS
        rw [hLHS]
        dsimp only [compRect, wComponent]
        rw [mid_eq (f.1.2 j ⟨⟨ia.1⟩, h1⟩) (g.1.2 ⟨lc.1⟩ ⟨j, h2⟩) ⟨⟨ia.2⟩, hfg2⟩ b hf1]
        have hrec2 : ∀ {j₁ j₂ : idx B.1} (hj : j₁ = j₂)
            (h1₁ : f.1.1.toFun (some ⟨ia.1⟩) = some j₁) (h1₂ : f.1.1.toFun (some ⟨ia.1⟩) = some j₂)
            (h2₁ : g.1.1.toFun (some j₁) = some ⟨lc.1⟩) (h2₂ : g.1.1.toFun (some j₂) = some ⟨lc.1⟩)
            {b₁ : idx (B.2 j₁)} {b₂ : idx (B.2 j₂)} (hb : HEq b₁ b₂)
            (hf₁ : (f.1.2 j₁ ⟨⟨ia.1⟩, h1₁⟩).toFun (some ⟨ia.2⟩) = some b₁)
            (hf₂ : (f.1.2 j₂ ⟨⟨ia.1⟩, h1₂⟩).toFun (some ⟨ia.2⟩) = some b₂)
            (hg₁ : (g.1.2 ⟨lc.1⟩ ⟨j₁, h2₁⟩).toFun (some b₁) = some ⟨lc.2⟩)
            (hg₂ : (g.1.2 ⟨lc.1⟩ ⟨j₂, h2₂⟩).toFun (some b₂) = some ⟨lc.2⟩),
            ((g.2.2 ⟨lc.1⟩ ⟨j₁, h2₁⟩ ⟨lc.2⟩).1 ⟨b₁, hg₁⟩ d').1 *
              ((f.2.2 j₁ ⟨⟨ia.1⟩, h1₁⟩ b₁).1 ⟨⟨ia.2⟩, hf₁⟩ d').1 =
            ((g.2.2 ⟨lc.1⟩ ⟨j₂, h2₂⟩ ⟨lc.2⟩).1 ⟨b₂, hg₂⟩ d').1 *
              ((f.2.2 j₂ ⟨⟨ia.1⟩, h1₂⟩ b₂).1 ⟨⟨ia.2⟩, hf₂⟩ d').1 ∧
            ((g.2.2 ⟨lc.1⟩ ⟨j₁, h2₁⟩ ⟨lc.2⟩).1 ⟨b₁, hg₁⟩ d').1 *
              ((f.2.2 j₁ ⟨⟨ia.1⟩, h1₁⟩ b₁).1 ⟨⟨ia.2⟩, hf₁⟩ d').2 +
              ((g.2.2 ⟨lc.1⟩ ⟨j₁, h2₁⟩ ⟨lc.2⟩).1 ⟨b₁, hg₁⟩ d').2 =
            ((g.2.2 ⟨lc.1⟩ ⟨j₂, h2₂⟩ ⟨lc.2⟩).1 ⟨b₂, hg₂⟩ d').1 *
              ((f.2.2 j₂ ⟨⟨ia.1⟩, h1₂⟩ b₂).1 ⟨⟨ia.2⟩, hf₂⟩ d').2 +
              ((g.2.2 ⟨lc.1⟩ ⟨j₂, h2₂⟩ ⟨lc.2⟩).1 ⟨b₂, hg₂⟩ d').2 := by
          rintro j₁ _ rfl _ _ _ _ b₁ _ rfl _ _ _ _; exact ⟨rfl, rfl⟩
        have hjeq : j = ⟨(finSigmaFinEquiv.symm jb.down).1⟩ := by
          apply ULift.ext; simp [jb]
        have hbeq : HEq b (⟨(finSigmaFinEquiv.symm jb.down).2⟩ :
            idx (B.2 ⟨(finSigmaFinEquiv.symm jb.down).1⟩)) :=
          ulift_finSigmaFinEquiv_symm_snd_heq (A := B) j b
        have hr := hrec2 hjeq h1 (splitTotal_fst f.1 jb ⟨a.1, htf⟩) h2
          (splitTotal_fst g.1 c ⟨jb, htg⟩) hbeq hf1 (splitTotal_snd f.1 jb ⟨a.1, htf⟩)
          hg1 (splitTotal_snd g.1 c ⟨jb, htg⟩)
        exact Prod.ext hr.1 hr.2

def thetaMap (k : ℕ) (A B : WObj.{u}) :
    WHomSpace k A B ⟶ HomSpace (k + 1) (totalObj A) (totalObj B) :=
  cgHom (X := WHomSpace k A B) (Y := HomSpace (k + 1) (totalObj A) (totalObj B))
    ⟨thetaRect k, thetaCont k A B⟩

def tTheta (k : ℕ) : W.{u} k ⟶ tE.{u} (k + 1) :=
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (W k) := (W k).enrichment
  letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tE (k + 1)) := (tE (k + 1)).enrichment
  { obj := totalObj
    map := fun (A B : WObj.{u}) ↦ thetaMap k A B
    map_id := fun (A : WObj.{u}) ↦ by
      apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro _
      change thetaRect k (wId k A) = idRect (k + 1) (totalObj A)
      exact thetaRect_id k A
    map_comp := fun (A B C : WObj.{u}) ↦ by
      apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro x
      let f : WHomType k A B := x.1
      let g : WHomType k B C := x.2
      have hR : ConcreteCategory.hom (thetaMap k A B ⊗ₘ thetaMap k B C).hom x =
          (thetaRect k f, thetaRect k g) := by
        change (ConcreteCategory.hom ((thetaMap k A B ⊗ₘ thetaMap k B C) ≫ fst _ _).hom x,
          ConcreteCategory.hom ((thetaMap k A B ⊗ₘ thetaMap k B C) ≫ snd _ _).hom x) = _
        apply Prod.ext <;> dsimp only
        · rw [CartesianMonoidalCategory.tensorHom_fst]; rfl
        · rw [CartesianMonoidalCategory.tensorHom_snd]; rfl
      change thetaRect k (wComp k (f, g)) =
        compRect (k + 1) (ConcreteCategory.hom (thetaMap k A B ⊗ₘ thetaMap k B C).hom x)
      rw [hR]; exact thetaRect_comp k f g }

end

end WreathOvercategoryEquivSpec

open WreathOvercategoryEquivSpec in
/-- Higher Algebra, Proposition 5.1.2.13 (p. 775), with the subcategories `Tup_n` and
`(E_1^⊗ ∘ E_k^⊗)^0_{/(⟨n⟩)}` defined on pp. 774–775. For every pair of nonnegative integers
`k, n ≥ 0`, let `W k` be the topological category of Construction 5.1.2.10 (whose homotopy
coherent nerve is canonically isomorphic to `E_1^⊗ ∘ E_k^⊗`) and let
`θ : N(W k) ⟶ E_{k+1}^⊗` be the functor induced by `tTheta k`.

Let `Tup_n ⊆ N(Fin_*)_{/⟨n⟩}` be the subcategory whose objects are active maps `⟨m⟩ ⟶ ⟨n⟩`
and whose morphisms are equivalences (isomorphisms) in `Fin_*` over `⟨n⟩`. Let
`(N(W k))^0_{/(⟨n⟩)} ⊆ N(W k)_{/(⟨n⟩)}` be the subcategory whose objects are morphisms
`(⟨m_1⟩, …, ⟨m_a⟩) ⟶ (⟨n⟩)` covering active maps `⟨a⟩ ⟶ ⟨1⟩` and `⟨m_1 + … + m_a⟩ ⟶ ⟨n⟩`,
and whose morphisms over `(⟨n⟩)` cover active maps `⟨a⟩ ⟶ ⟨a'⟩` and bijections
`⟨m_1 + … + m_a⟩ ⟶ ⟨m'_1 + … + m'_{a'}⟩`.

Then `θ` induces a weak homotopy equivalence of simplicial sets
`φ : (N(W k))^0_{/(⟨n⟩)} ⟶ (E_{k+1}^⊗)_{/⟨n⟩} ×_{N(Fin_*)_{/⟨n⟩}} Tup_n`. -/
def littleCubesWreathOvercategoryEquivalence : Prop :=
  let active {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop := f.toFun ⁻¹' {none} = {none}
  let coversActive (e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e = nerveEdge f ∧ active f
  let coversIso (e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e = nerveEdge f ∧ IsIso f
  let edgeOfOver {S : SSet.{u}} {z : S _⦋0⦌}
      (v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌) :
      (Δ[1] : SSet.{u}) ⟶ S :=
    (simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryStdHomEquiv (SSet.const z : (Δ[0] : SSet.{u}) ⟶ S) ⦋0⦌
        (SSet.yonedaEquiv.symm v)).val
  ∀ k n : ℕ,
    let θ : topologicalNerve (W.{u} k) ⟶ E.{u} (k + 1) := topologicalNerveMap (tTheta.{u} k)
    let pW1 : topologicalNerve (W.{u} k) ⟶ FinitePointed.nerve.{u} :=
      topologicalNerveMap (tProjW1.{u} k) ≫ proj.{u} 1
    let pWtot : topologicalNerve (W.{u} k) ⟶ FinitePointed.nerve.{u} := θ ≫ proj.{u} (k + 1)
    let X : WObj.{u} := ⟨FinitePointed.obj 1, fun _ ↦ FinitePointed.obj n⟩
    let SC : SmallSimplicialCategory.{u} := EnrichedCat.of SSet.{u} (singularEnrichment (W.{u} k))
    let xVert : (topologicalNerve (W.{u} k)) _⦋0⦌ :=
      (coherentNerveVertexEquiv SC).symm X
    let nVert : (E.{u} (k + 1)) _⦋0⦌ := θ.app (op ⦋0⦌) xVert
    let fnVert : FinitePointed.nerve.{u} _⦋0⦌ := (proj.{u} (k + 1)).app (op ⦋0⦌) nVert
    let OverW : SSet.{u} := simplicialOvercategory (SSet.const xVert : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (W.{u} k))
    let OverE : SSet.{u} := simplicialOvercategory (SSet.const nVert : (Δ[0] : SSet.{u}) ⟶ E.{u} (k + 1))
    let OverFin : SSet.{u} := simplicialOvercategory (SSet.const fnVert : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})
    let overTheta : OverW ⟶ OverE :=
      Functor.whiskerLeft _ (CategoryTheory.yoneda.map (Under.homMk θ (SSet.const_comp xVert θ)))
    let overProj : OverE ⟶ OverFin :=
      Functor.whiskerLeft _ (CategoryTheory.yoneda.map (Under.homMk (proj.{u} (k + 1)) (SSet.const_comp nVert (proj.{u} (k + 1)))))
    let Tup : OverFin.Subcomplex :=
      { obj d := { σ |
          (∀ i : ⦋0⦌ ⟶ d.unop,
            coversActive (edgeOfOver (SSet.yonedaEquiv (SSet.stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ)))) ∧
          (∀ j : ⦋1⦌ ⟶ d.unop,
            coversIso (SSet.stdSimplex.map j ≫ SSet.yonedaEquiv.symm σ ≫
              simplicialOvercategoryProjection (SSet.const fnVert : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u}))) }
        map {d₁ d₂} α σ hσ := by
          have hMap : ∀ (m : SimplexCategory) (β : m ⟶ d₂.unop),
              SSet.stdSimplex.map β ≫ SSet.yonedaEquiv.symm (OverFin.map α σ) =
                SSet.stdSimplex.map (β ≫ α.unop) ≫ SSet.yonedaEquiv.symm σ := by
            intro m β
            have hα : SSet.yonedaEquiv.symm (OverFin.map α σ) =
                SSet.stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm σ :=
              SSet.yonedaEquiv.injective (by
                rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl)
            rw [hα, ← Category.assoc, ← SSet.stdSimplex.map_comp]
          exact ⟨fun i ↦ by rw [hMap ⦋0⦌ i]; exact hσ.1 (i ≫ α.unop),
            fun j ↦ by rw [← Category.assoc, hMap ⦋1⦌ j, Category.assoc]; exact hσ.2 (j ≫ α.unop)⟩ }
    let OverW0 : OverW.Subcomplex :=
      { obj d := { σ |
          (∀ i : ⦋0⦌ ⟶ d.unop,
            let e := edgeOfOver (SSet.yonedaEquiv (SSet.stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ))
            coversActive (e ≫ pW1) ∧ coversActive (e ≫ pWtot)) ∧
          (∀ j : ⦋1⦌ ⟶ d.unop,
            let β := SSet.stdSimplex.map j ≫ SSet.yonedaEquiv.symm σ ≫
              simplicialOvercategoryProjection (SSet.const xVert : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (W.{u} k))
            coversActive (β ≫ pW1) ∧ coversIso (β ≫ pWtot)) }
        map {d₁ d₂} α σ hσ := by
          have hMap : ∀ (m : SimplexCategory) (β : m ⟶ d₂.unop),
              SSet.stdSimplex.map β ≫ SSet.yonedaEquiv.symm (OverW.map α σ) =
                SSet.stdSimplex.map (β ≫ α.unop) ≫ SSet.yonedaEquiv.symm σ := by
            intro m β
            have hα : SSet.yonedaEquiv.symm (OverW.map α σ) =
                SSet.stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm σ :=
              SSet.yonedaEquiv.injective (by
                rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl)
            rw [hα, ← Category.assoc, ← SSet.stdSimplex.map_comp]
          exact ⟨fun i ↦ by dsimp only; rw [hMap ⦋0⦌ i]; exact hσ.1 (i ≫ α.unop),
            fun j ↦ by dsimp only; rw [← Category.assoc, hMap ⦋1⦌ j, Category.assoc]; exact hσ.2 (j ≫ α.unop)⟩ }
    ∃ φ : (OverW0 : SSet.{u}) ⟶ pullback overProj Tup.ι,
      φ ≫ pullback.fst overProj Tup.ι = OverW0.ι ≫ overTheta ∧
      simplicialGeometricWeakEquivalences φ

end HASpec
