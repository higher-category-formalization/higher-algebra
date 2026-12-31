module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.CompactlyGeneratedProducts
public import HigherToposTheory.Chapter1.DiscreteNerves
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.TruncatedKanComplexes
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed
  Opposite SSet
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory (CompactlyGeneratedWeakHausdorff IsCocartesianEdge IsCocartesianFibration
  IsHomotopyTruncated TopologicalCategory cgHom compactGeneration_refines
  discreteTopologicalNerveIso fullSubcategory isWeakHausdorff_of_t2 nerveEdge overMappingSpace
  overMappingSpaceVertexEquiv topologicalNerve topologicalNerveMap)
open HigherToposTheory.TopologicalCategory (discreteTopologicalCategory)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Corollary 5.1.1.7. Let `C^⊗` be a symmetric monoidal ∞-category, let `n ≥ 1`,
and assume that the underlying ∞-category `C` is equivalent to an `n`-category (that is, the
mapping spaces `Map_C(X, Y)` are `(n - 1)`-truncated for every pair of objects `X, Y ∈ C`, as in
HTT §2.3.4 / Proposition 2.3.4.18). Then for every `k > n`, the canonical forgetful map
`E_k^⊗ → N(Fin_*)` induces an equivalence of ∞-categories `CAlg(C) → Alg_{E_k}(C)`.

Here `C^⊗` is given by a coCartesian fibration of ∞-operads `q : X ⟶ N(Fin_*)` (Example 2.1.2.18),
with underlying ∞-category `C` given by the fiber over `⟨1⟩`. The little `k`-cubes ∞-operad
`E_k^⊗` is the topological nerve of the little `k`-cubes topological category `^t E_k^⊗`
(Definitions 5.1.0.1–5.1.0.2), with canonical projection `proj : E_k^⊗ ⟶ N(Fin_*)` induced by the
forgetful functor to the discrete topological category `Fin_*`. `CAlg(C)` is `Alg (𝟙 _) q` and
`Alg_{E_k}(C)` is `Alg proj q`, and the induced functor `θ : CAlg(C) ⟶ Alg_{E_k}(C)` is uniquely
characterized by compatibility with precomposition `(pre proj).app X` into `Fun(E_k^⊗, X)`. -/
def littleCubesAlgebrasTruncated : Prop :=
  let Cube (k : ℕ) : Type := Fin k → Set.Ioo (-1 : ℝ) 1
  let Rect (k : ℕ) (S : Type u) : Type u :=
    { c : S → Fin k → ℝ × ℝ //
      (∀ s i, 0 < (c s i).1 ∧ -1 ≤ (c s i).2 - (c s i).1 ∧ (c s i).2 + (c s i).1 ≤ 1) ∧
      Function.Injective (fun q : Cube k × S ↦
        fun i : Fin k ↦ (c q.2 i).1 * (q.1 i).1 + (c q.2 i).2) }
  let fiber {M N : FinitePointed.{u}} (α : M ⟶ N) (j : ULift.{u} (Fin N.arity)) : Type u :=
    { i : ULift.{u} (Fin M.arity) // α.toFun (some i) = some j }
  let HomType (k : ℕ) (M N : FinitePointed.{u}) : Type u :=
    Σ α : M ⟶ N, ∀ j : ULift.{u} (Fin N.arity), Rect k (fiber α j)
  let HomSpace (k : ℕ) (M N : FinitePointed.{u}) : CompactlyGeneratedWeakHausdorff.{u} :=
    ⟨CompactlyGenerated.of (HomType k M N), isWeakHausdorff_of_t2 (HomType k M N)⟩
  let mid {L M N : FinitePointed.{u}} (α : L ⟶ M) (β : M ⟶ N)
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
  let idRect (k : ℕ) (M : FinitePointed.{u}) : HomType k M M :=
    ⟨𝟙 M, fun j ↦ ⟨fun _ _ ↦ (1, 0), by
      refine ⟨fun _ _ ↦ by norm_num, fun q₁ q₂ h ↦ ?_⟩
      apply Prod.ext
      · funext i
        apply Subtype.ext
        have hi := congrFun h i
        linarith
      · apply Subtype.ext
        exact Option.some.inj (q₁.2.2.trans q₂.2.2.symm)⟩⟩
  let compRect (k : ℕ) {L M N : FinitePointed.{u}}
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
          have hg_eq : (fun i : Fin k ↦
              ((p.2.2 c).1 m₁.1 i).1 * (x₁ i).1 + ((p.2.2 c).1 m₁.1 i).2) =
              (fun i : Fin k ↦
              ((p.2.2 c).1 m₂.1 i).1 * (x₂ i).1 + ((p.2.2 c).1 m₂.1 i).2) := by
            funext i
            have hi := congrFun h i
            dsimp only [x₁, x₂]
            linarith
          have hpair := @(p.2.2 c).2.2 (x₁, m₁.1) (x₂, m₂.1) hg_eq
          have hm1 : m₁.1 = m₂.1 := congrArg Prod.snd hpair
          have hx : x₁ = x₂ := congrArg Prod.fst hpair
          have haux : ∀ {b₁ b₂ : fiber p.2.1 c} (hb : b₁ = b₂)
              (y₁ : fiber p.1.1 b₁.1) (y₂ : fiber p.1.1 b₂.1),
              (fun i : Fin k ↦ ((p.1.2 b₁.1).1 y₁ i).1 * (q₁.1 i).1 + ((p.1.2 b₁.1).1 y₁ i).2) =
              (fun i : Fin k ↦ ((p.1.2 b₂.1).1 y₂ i).1 * (q₂.1 i).1 + ((p.1.2 b₂.1).1 y₂ i).2) →
              q₁.1 = q₂.1 ∧ y₁.1 = y₂.1 := by
            intro b₁ b₂ hb y₁ y₂ hxy
            subst hb
            have hp' := @(p.1.2 b₁.1).2.2 (q₁.1, y₁) (q₂.1, y₂) hxy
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
                rw [hnone, p.2.1.map_point] at ha
                cases ha
              · rfl
            have hm2a : m₂.2.1 = q₂.2.1 := by
              dsimp only [m₂, mid]
              split
              · rename_i hnone
                have ha : p.2.1.toFun (p.1.1.toFun (some q₂.2.1)) = some c := q₂.2.2
                rw [hnone, p.2.1.map_point] at ha
                cases ha
              · rfl
            exact hm1a.symm.trans (hq2.trans hm2a)⟩⟩
  let compCont (k : ℕ) (L M N : FinitePointed.{u}) :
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
  let cgEvalPair {W X Y : CompactlyGeneratedWeakHausdorff.{u}} (φ : W ⟶ X ⊗ Y) (w : W.obj) :
      ConcreteCategory.hom φ.hom w =
        (ConcreteCategory.hom (φ ≫ fst X Y).hom w, ConcreteCategory.hom (φ ≫ snd X Y).hom w) :=
    rfl
  let idHom (k : ℕ) (M : FinitePointed.{u}) :
      𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ HomSpace k M M :=
    cgHom (X := 𝟙_ CompactlyGeneratedWeakHausdorff.{u}) (Y := HomSpace k M M)
      (ContinuousMap.const _ (idRect k M))
  let compHom (k : ℕ) (L M N : FinitePointed.{u}) :
      HomSpace k L M ⊗ HomSpace k M N ⟶ HomSpace k L N :=
    cgHom (X := HomSpace k L M ⊗ HomSpace k M N) (Y := HomSpace k L N)
      ⟨compRect k, continuous_le_dom (compactGeneration_refines _) (compCont k L M N)⟩
  let tE (k : ℕ) : TopologicalCategory.{u, u} :=
    { Obj := FinitePointed.{u}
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
              rw [cgEvalPair]
              apply Prod.ext <;> dsimp only
              · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
                  CartesianMonoidalCategory.leftUnitor_inv_fst_assoc]; rfl
              · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
                  CartesianMonoidalCategory.leftUnitor_inv_snd]; rfl
            rw [hp]
            refine Sigma.ext (Category.id_comp f.1) (heq_of_eq ?_)
            funext c; apply Subtype.ext; funext a; funext i
            have hmid : (mid (𝟙 M) f.1 a).1 = a := rfl
            apply Prod.ext <;> dsimp [compRect, idRect] <;> rw [hmid] <;> ring
          comp_id := fun M N ↦ by
            apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro f
            change compRect k (ConcreteCategory.hom ((ρ_ (HomSpace k M N)).inv ≫
              HomSpace k M N ◁ idHom k N).hom f) = f
            have hp : ConcreteCategory.hom ((ρ_ (HomSpace k M N)).inv ≫
                HomSpace k M N ◁ idHom k N).hom f = (f, idRect k N) := by
              rw [cgEvalPair]
              apply Prod.ext <;> dsimp only
              · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
                  CartesianMonoidalCategory.rightUnitor_inv_fst]; rfl
              · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
                  CartesianMonoidalCategory.rightUnitor_inv_snd_assoc]; rfl
            rw [hp]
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
          assoc := fun K L M N ↦ by
            apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro x
            let f : HomType k K L := x.1
            let g : HomType k L M := x.2.1
            let h : HomType k M N := x.2.2
            change compRect k (ConcreteCategory.hom ((α_ (HomSpace k K L) (HomSpace k L M)
                (HomSpace k M N)).inv ≫
                compHom k K L M ▷ HomSpace k M N).hom x) =
              compRect k (ConcreteCategory.hom (HomSpace k K L ◁ compHom k L M N).hom x)
            have hL : ConcreteCategory.hom ((α_ (HomSpace k K L) (HomSpace k L M)
                (HomSpace k M N)).inv ≫ compHom k K L M ▷ HomSpace k M N).hom x =
                (compRect k (f, g), h) := by
              rw [cgEvalPair]
              apply Prod.ext <;> dsimp only
              · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
                change compRect k (ConcreteCategory.hom
                  ((α_ (HomSpace k K L) (HomSpace k L M) (HomSpace k M N)).inv ≫
                    fst _ _).hom x) = compRect k (f, g)
                rw [cgEvalPair]
                congr 1; apply Prod.ext <;> dsimp only
                · rw [Category.assoc, CartesianMonoidalCategory.associator_inv_fst_fst]; rfl
                · rw [Category.assoc, CartesianMonoidalCategory.associator_inv_fst_snd]; rfl
              · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
                  CartesianMonoidalCategory.associator_inv_snd]; rfl
            have hR : ConcreteCategory.hom (HomSpace k K L ◁ compHom k L M N).hom x =
                (f, compRect k (g, h)) := by
              rw [cgEvalPair]
              apply Prod.ext
              · rw [CartesianMonoidalCategory.whiskerLeft_fst]; rfl
              · rw [CartesianMonoidalCategory.whiskerLeft_snd]; rfl
            rw [hL, hR]
            refine Sigma.ext (Category.assoc f.1 g.1 h.1) (heq_of_eq ?_)
            funext d; apply Subtype.ext; funext a; funext i
            dsimp [compRect]
            have mid_eq : ∀ {A B C : FinitePointed.{u}} (α : A ⟶ B) (β : B ⟶ C)
                {z : ULift.{u} (Fin C.arity)} (x : fiber (α ≫ β) z) (y : ULift.{u} (Fin B.arity))
                (hy : α.toFun (some x.1) = some y),
                mid α β x = ⟨⟨y, by have hx : β.toFun (α.toFun (some x.1)) = some z := x.2
                                    rwa [hy] at hx⟩, ⟨x.1, hy⟩⟩ := by
              intro A B C α β z x y hy
              dsimp [mid]
              split
              · rename_i hnone; rw [hy] at hnone; cases hnone
              · rename_i y' hy'
                have hyeq : y' = y := Option.some.inj (hy'.symm.trans hy)
                subst hyeq; rfl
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
                apply Prod.ext <;> ring } }
  let tForget (k : ℕ) : tE k ⟶ discreteTopologicalCategory FinitePointed.{u} :=
    letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tE k) := (tE k).enrichment
    { obj := fun M ↦ M
      map := fun M N ↦ cgHom (X := HomSpace k M N)
        (Y := TopologicalCategory.discreteSpace (M ⟶ N))
        ⟨Sigma.fst, continuous_sigma fun _ ↦ continuous_const⟩
      map_id := fun _ ↦ by
        apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro _; rfl
      map_comp := fun L M N ↦ by
        apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro x
        let f : HomType k L M := x.1
        let g : HomType k M N := x.2
        have hp : ConcreteCategory.hom
            (cgHom (X := HomSpace k L M) (Y := TopologicalCategory.discreteSpace (L ⟶ M))
                ⟨Sigma.fst, continuous_sigma fun _ ↦ continuous_const⟩ ⊗ₘ
              cgHom (X := HomSpace k M N) (Y := TopologicalCategory.discreteSpace (M ⟶ N))
                ⟨Sigma.fst, continuous_sigma fun _ ↦ continuous_const⟩).hom x = (f.1, g.1) := by
          rw [cgEvalPair]
          apply Prod.ext <;> dsimp only
          · rw [CartesianMonoidalCategory.tensorHom_fst]; rfl
          · rw [CartesianMonoidalCategory.tensorHom_snd]; rfl
        exact (congrArg (ConcreteCategory.hom
          (eComp CompactlyGeneratedWeakHausdorff.{u}
            (C := discreteTopologicalCategory FinitePointed.{u}) L M N).hom) hp).symm }
  let E (k : ℕ) : SSet.{u} := topologicalNerve (tE k)
  let proj (k : ℕ) : E k ⟶ FinitePointed.nerve.{u} :=
    topologicalNerveMap (tForget k) ≫ (discreteTopologicalNerveIso FinitePointed.{u}).inv
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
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
  ∀ (X : SSet.{u}) [X.Quasicategory] (q : X ⟶ FinitePointed.nerve.{u}),
    IsCocartesianFibration q → isInfinityOperad X q →
    let C : SSet.{u} := pullback q
      (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) : (Δ[0] : SSet.{u}) ⟶ _)
    ∀ (n : ℕ), 1 ≤ n →
      (∀ x y : C _⦋0⦌, IsHomotopyTruncated ((n : ℤ) - 1) (rightMappingSpace x y)) →
      ∀ (k : ℕ), n < k →
        ∃ θ : (Alg (𝟙 FinitePointed.nerve.{u}) q : SSet.{u}) ⟶ (Alg (proj k) q : SSet.{u}),
          θ ≫ (Alg (proj k) q).ι ≫ pullback.fst _ _ =
            (Alg (𝟙 FinitePointed.nerve.{u}) q).ι ≫ pullback.fst _ _ ≫ (pre (proj k)).app X ∧
          categoricalEquivalences θ

end HASpec
