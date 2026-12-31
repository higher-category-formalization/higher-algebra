module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.CompactlyGeneratedProducts
public import HigherToposTheory.Chapter1.DiscreteNerves
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter2.CovariantSimplicialModel
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open CategoryTheory EnrichedCategory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory (CompactlyGeneratedWeakHausdorff IsCocartesianEdge IsInfinityColimit
  TopologicalCategory cgHom compactGeneration_refines discreteTopologicalNerveIso fullSubcategory
  isWeakHausdorff_of_t2 nerveEdge nerveJoinIso nerveToDiscreteSimplicialNerve
  ordinaryFunctorEnriched overMappingSpace overMappingSpaceVertexEquiv simplicialEnrichmentULift
  simplicialNerveFunctor simplicialUndercategory simplicialUndercategoryHomEquiv
  sliceSimplicialEnrichment sliceSimplicialSectionIso topologicalNerve topologicalNerveMap)
open HigherToposTheory.TopologicalCategory (discreteTopologicalCategory)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialJoin
  simplicialJoinBifunctor simplicialJoinInl)
open scoped Simplicial SimplicialUnstraightening CategoryTheory.Prod

universe u

namespace HASpec

private theorem rect_eval_mem {a b x : ℝ} (ha : 0 < a) (h1 : -1 ≤ b - a) (h2 : b + a ≤ 1)
    (hx1 : -1 < x) (hx2 : x < 1) : -1 < a * x + b ∧ a * x + b < 1 := by
  constructor <;> nlinarith

private theorem rect_comp_bounds {a b c d : ℝ} (ha : 0 < a) (h1 : -1 ≤ b - a) (h2 : b + a ≤ 1)
    (hc : 0 < c) (h3 : -1 ≤ d - c) (h4 : d + c ≤ 1) :
    0 < c * a ∧ -1 ≤ (c * b + d) - c * a ∧ (c * b + d) + c * a ≤ 1 := by
  refine ⟨mul_pos hc ha, ?_, ?_⟩ <;> nlinarith

private theorem rect_id_pair_left (p : ℝ × ℝ) : (p.1 * 1, p.1 * 0 + p.2) = p := by
  apply Prod.ext <;> ring

private theorem rect_id_pair_right (p : ℝ × ℝ) : (1 * p.1, 1 * p.2 + 0) = p := by
  apply Prod.ext <;> ring

private theorem rect_assoc_pair (p q r : ℝ × ℝ) :
    (r.1 * (q.1 * p.1), r.1 * (q.1 * p.2 + q.2) + r.2) =
      ((r.1 * q.1) * p.1, (r.1 * q.1) * p.2 + (r.1 * q.2 + r.2)) := by
  apply Prod.ext <;> ring

private theorem rect_comp_lin {a b c d x : ℝ} :
    c * (a * x + b) + d = (c * a) * x + (c * b + d) := by
  ring

private theorem cgHom_pair_eq {W X Y : CompactlyGeneratedWeakHausdorff.{u}}
    (φ : W ⟶ X ⊗ Y) (w : W.obj) (x : X.obj) (y : Y.obj)
    (hx : ConcreteCategory.hom (φ ≫ fst X Y).hom w = x)
    (hy : ConcreteCategory.hom (φ ≫ CartesianMonoidalCategory.snd X Y).hom w = y) :
    ConcreteCategory.hom φ.hom w = (x, y) :=
  Prod.ext hx hy

private theorem cg_id_comp_eq {X Y : CompactlyGeneratedWeakHausdorff.{u}}
    (i : 𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ X) (c : X ⊗ Y ⟶ Y)
    (x₀ : X.obj) (f : X.obj × Y.obj → Y.obj)
    (hi : ∀ u₀, ConcreteCategory.hom i.hom u₀ = x₀)
    (hc : ∀ p : X.obj × Y.obj, ConcreteCategory.hom c.hom p = f p)
    (h : ∀ y : Y.obj, f (x₀, y) = y) :
    (λ_ Y).inv ≫ i ▷ Y ≫ c = 𝟙 Y := by
  apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro y
  have hp : ConcreteCategory.hom ((λ_ Y).inv ≫ i ▷ Y).hom y = (x₀, y) := by
    refine cgHom_pair_eq _ y x₀ y ?_ ?_
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.leftUnitor_inv_fst_assoc]
      exact hi _
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.leftUnitor_inv_snd]; rfl
  change ConcreteCategory.hom c.hom (ConcreteCategory.hom ((λ_ Y).inv ≫ i ▷ Y).hom y) = y
  rw [hp]; exact (hc (x₀, y)).trans (h y)

private theorem cg_comp_id_eq {X Y : CompactlyGeneratedWeakHausdorff.{u}}
    (i : 𝟙_ CompactlyGeneratedWeakHausdorff.{u} ⟶ Y) (c : X ⊗ Y ⟶ X)
    (y₀ : Y.obj) (f : X.obj × Y.obj → X.obj)
    (hi : ∀ u₀, ConcreteCategory.hom i.hom u₀ = y₀)
    (hc : ∀ p : X.obj × Y.obj, ConcreteCategory.hom c.hom p = f p)
    (h : ∀ x : X.obj, f (x, y₀) = x) :
    (ρ_ X).inv ≫ X ◁ i ≫ c = 𝟙 X := by
  apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro x
  have hp : ConcreteCategory.hom ((ρ_ X).inv ≫ X ◁ i).hom x = (x, y₀) := by
    refine cgHom_pair_eq _ x x y₀ ?_ ?_
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
        CartesianMonoidalCategory.rightUnitor_inv_fst]; rfl
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.rightUnitor_inv_snd_assoc]
      exact hi _
  change ConcreteCategory.hom c.hom (ConcreteCategory.hom ((ρ_ X).inv ≫ X ◁ i).hom x) = x
  rw [hp]; exact (hc (x, y₀)).trans (h x)

private theorem cg_assoc_eq {W X Y Z XY YZ : CompactlyGeneratedWeakHausdorff.{u}}
    (c₁ : W ⊗ X ⟶ XY) (c₂ : XY ⊗ Y ⟶ Z) (c₃ : X ⊗ Y ⟶ YZ) (c₄ : W ⊗ YZ ⟶ Z)
    (f₁ : W.obj × X.obj → XY.obj) (f₂ : XY.obj × Y.obj → Z.obj)
    (f₃ : X.obj × Y.obj → YZ.obj) (f₄ : W.obj × YZ.obj → Z.obj)
    (h₁ : ∀ p : W.obj × X.obj, ConcreteCategory.hom c₁.hom p = f₁ p)
    (h₂ : ∀ p : XY.obj × Y.obj, ConcreteCategory.hom c₂.hom p = f₂ p)
    (h₃ : ∀ p : X.obj × Y.obj, ConcreteCategory.hom c₃.hom p = f₃ p)
    (h₄ : ∀ p : W.obj × YZ.obj, ConcreteCategory.hom c₄.hom p = f₄ p)
    (h : ∀ (w : W.obj) (x : X.obj) (y : Y.obj), f₂ (f₁ (w, x), y) = f₄ (w, f₃ (x, y))) :
    (α_ W X Y).inv ≫ c₁ ▷ Y ≫ c₂ = W ◁ c₃ ≫ c₄ := by
  apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro p
  let w : W.obj := p.1
  let x : X.obj := p.2.1
  let y : Y.obj := p.2.2
  have hL : ConcreteCategory.hom ((α_ W X Y).inv ≫ c₁ ▷ Y).hom p = (f₁ (w, x), y) := by
    refine cgHom_pair_eq _ p (f₁ (w, x)) y ?_ ?_
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
      have hwx : ConcreteCategory.hom ((α_ W X Y).inv ≫ fst _ _).hom p = (w, x) := by
        refine cgHom_pair_eq _ p w x ?_ ?_
        · rw [Category.assoc, CartesianMonoidalCategory.associator_inv_fst_fst]; rfl
        · rw [Category.assoc, CartesianMonoidalCategory.associator_inv_fst_snd]; rfl
      change ConcreteCategory.hom c₁.hom (ConcreteCategory.hom ((α_ W X Y).inv ≫ fst _ _).hom p) =
        f₁ (w, x)
      rw [hwx]; exact h₁ (w, x)
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.associator_inv_snd]; rfl
  have hR : ConcreteCategory.hom (W ◁ c₃).hom p = (w, f₃ (x, y)) := by
    refine cgHom_pair_eq _ p w (f₃ (x, y)) ?_ ?_
    · rw [CartesianMonoidalCategory.whiskerLeft_fst]; rfl
    · rw [CartesianMonoidalCategory.whiskerLeft_snd]; exact h₃ (x, y)
  change ConcreteCategory.hom c₂.hom (ConcreteCategory.hom ((α_ W X Y).inv ≫ c₁ ▷ Y).hom p) =
    ConcreteCategory.hom c₄.hom (ConcreteCategory.hom (W ◁ c₃).hom p)
  rw [hL, hR]
  exact (h₂ (f₁ (w, x), y)).trans ((h w x y).trans (h₄ (w, f₃ (x, y))).symm)

private theorem cg_map_comp_eq {X₁ X₂ X₃ Y₁ Y₂ Y₃ : CompactlyGeneratedWeakHausdorff.{u}}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) (cX : X₁ ⊗ X₂ ⟶ X₃) (cY : Y₁ ⊗ Y₂ ⟶ Y₃)
    (h : ∀ (x₁ : X₁.obj) (x₂ : X₂.obj),
      ConcreteCategory.hom f₃.hom (ConcreteCategory.hom cX.hom (x₁, x₂)) =
        ConcreteCategory.hom cY.hom (ConcreteCategory.hom f₁.hom x₁, ConcreteCategory.hom f₂.hom x₂)) :
    cX ≫ f₃ = (f₁ ⊗ₘ f₂) ≫ cY := by
  apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro p
  have hp : ConcreteCategory.hom (f₁ ⊗ₘ f₂).hom p =
      (ConcreteCategory.hom f₁.hom p.1, ConcreteCategory.hom f₂.hom p.2) := by
    refine cgHom_pair_eq _ p _ _ ?_ ?_
    · rw [CartesianMonoidalCategory.tensorHom_fst]; rfl
    · rw [CartesianMonoidalCategory.tensorHom_snd]; rfl
  change ConcreteCategory.hom f₃.hom (ConcreteCategory.hom cX.hom p) =
    ConcreteCategory.hom cY.hom (ConcreteCategory.hom (f₁ ⊗ₘ f₂).hom p)
  rw [hp]; exact h p.1 p.2

private theorem cg_map_comp_fn_eq {X₁ X₂ X₃ Y₁ Y₂ Y₃ : CompactlyGeneratedWeakHausdorff.{u}}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) (cX : X₁ ⊗ X₂ ⟶ X₃) (cY : Y₁ ⊗ Y₂ ⟶ Y₃)
    (g₁ : X₁.obj → Y₁.obj) (g₂ : X₂.obj → Y₂.obj) (g₃ : X₃.obj → Y₃.obj)
    (mX : X₁.obj × X₂.obj → X₃.obj) (mY : Y₁.obj × Y₂.obj → Y₃.obj)
    (h₁ : ∀ x, ConcreteCategory.hom f₁.hom x = g₁ x)
    (h₂ : ∀ x, ConcreteCategory.hom f₂.hom x = g₂ x)
    (h₃ : ∀ x, ConcreteCategory.hom f₃.hom x = g₃ x)
    (hX : ∀ p : X₁.obj × X₂.obj, ConcreteCategory.hom cX.hom p = mX p)
    (hY : ∀ p : Y₁.obj × Y₂.obj, ConcreteCategory.hom cY.hom p = mY p)
    (h : ∀ (x₁ : X₁.obj) (x₂ : X₂.obj), g₃ (mX (x₁, x₂)) = mY (g₁ x₁, g₂ x₂)) :
    cX ≫ f₃ = (f₁ ⊗ₘ f₂) ≫ cY :=
  cg_map_comp_eq f₁ f₂ f₃ cX cY fun x₁ x₂ ↦
    ((congrArg (ConcreteCategory.hom f₃.hom) (hX (x₁, x₂))).trans (h₃ _)).trans
      ((h x₁ x₂).trans
        (((congrArg mY (Prod.ext (h₁ x₁) (h₂ x₂))).symm).trans (hY _).symm))

private theorem stdSimplex_zero_eq {d : SimplexCategoryᵒᵖ} (x y : (Δ[0] : SSet.{u}).obj d) :
    x = y := by
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  ext i
  have hx := ((SimplexCategory.Hom.toOrderHom (stdSimplex.objEquiv x)) i).isLt
  have hy := ((SimplexCategory.Hom.toOrderHom (stdSimplex.objEquiv y)) i).isLt
  simp only [SimplexCategory.len_mk] at hx hy
  omega

/-- Higher Algebra, Corollary 5.1.1.5. The colimit of the sequence of little cubes ∞-operads
`E_0^⊗ → E_1^⊗ → E_2^⊗ → ...`
is equivalent to the commutative ∞-operad `Comm^⊗ = N(Fin_*)`.

For each `k ≥ 0`, `^t E_k^⊗` is the little `k`-cubes topological category (Definitions
5.1.0.1–5.1.0.2) and `E_k^⊗` is its topological nerve, with canonical forgetful projection
`proj k : E_k^⊗ ⟶ N(Fin_*)`. For `k ≤ l`, the iterated stabilization functor `tStabLe hkl` is the
identity on objects and extends each rectilinear embedding `□^k × S → □^k` by the identity on the
remaining `l - k` coordinates `(-1, 1)^{l-k}`, inducing `stabLe hkl : E_k^⊗ ⟶ E_l^⊗` over
`N(Fin_*)`.

The colimit is taken in the ∞-category `Op_∞` of small ∞-operads (Definition 2.1.4.1): for every
simplicial enrichment on `Operads` with hom spaces isomorphic to `equivalenceCore (Alg P Q)`
compatibly with `sliceSimplicialEnrichment`, the sequence `E_0^⊗ → E_1^⊗ → ...` together with the
canonical projections `proj k : E_k^⊗ ⟶ N(Fin_*)` defines an ordinary functor
`F : Join (ULift ℕ) (ULift PUnit) ⥤ ForgetEnrichment (simplicialEnrichmentULift Operads)` whose
associated cocone `c` under the diagram `D : N(ℕ) ⟶ Op_∞` satisfies `IsInfinityColimit D c`. -/
def littleCubesColimit : Prop :=
  let punitNerveIso : nerve PUnit.{u + 2} ≅ (Δ[0] : SSet.{u + 1}) :=
    NatIso.ofComponents (fun d ↦
      Equiv.toIso
        { toFun := fun _ ↦ stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)
          invFun := fun _ ↦
            { obj := fun _ ↦ PUnit.unit
              map := fun _ ↦ 𝟙 PUnit.unit }
          left_inv := fun _ ↦
            CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
          right_inv := fun _ ↦ by exact stdSimplex_zero_eq _ _ })
      (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by exact stdSimplex_zero_eq _ _)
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
      { obj n := { s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f }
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
  let Operads : Type (u + 1) :=
    { P : Σ X : SSet.{u}, X ⟶ FinitePointed.nerve.{u} //
      ∃ _ : P.1.Quasicategory, isInfinityOperad P.1 P.2 }
  let obj (P : Operads) := Over.mk P.1.2
  let Alg (P Q : Operads) :=
    fullSubcategory (overMappingSpace (obj P) (obj Q)) fun F ↦
      isOperadMap P.1.2 Q.1.2 (overMappingSpaceVertexEquiv (obj P) (obj Q)
        (HomotopyCategory.objEquiv F)).left
  let Map (P Q : Operads) := equivalenceCore (Alg P Q : SSet.{u})
  letI : EnrichedCategory SSet.{u} (Over FinitePointed.nerve.{u}) := sliceSimplicialEnrichment _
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
        simpa only [one_mul, add_zero] using congrFun h i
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
          exact rect_comp_bounds hf.1 hf.2.1 hf.2.2 hg.1 hg.2.1 hg.2.2
        · let m₁ := mid p.1.1 p.2.1 q₁.2
          let m₂ := mid p.1.1 p.2.1 q₂.2
          let x₁ : Cube k := fun i ↦
            ⟨((p.1.2 m₁.1.1).1 m₁.2 i).1 * (q₁.1 i).1 + ((p.1.2 m₁.1.1).1 m₁.2 i).2,
              let hf := (p.1.2 m₁.1.1).2.1 m₁.2 i
              rect_eval_mem hf.1 hf.2.1 hf.2.2 (q₁.1 i).2.1 (q₁.1 i).2.2⟩
          let x₂ : Cube k := fun i ↦
            ⟨((p.1.2 m₂.1.1).1 m₂.2 i).1 * (q₂.1 i).1 + ((p.1.2 m₂.1.1).1 m₂.2 i).2,
              let hf := (p.1.2 m₂.1.1).2.1 m₂.2 i
              rect_eval_mem hf.1 hf.2.1 hf.2.2 (q₂.1 i).2.1 (q₂.1 i).2.2⟩
          have hg_eq : (fun i : Fin k ↦
              ((p.2.2 c).1 m₁.1 i).1 * (x₁ i).1 + ((p.2.2 c).1 m₁.1 i).2) =
              (fun i : Fin k ↦
              ((p.2.2 c).1 m₂.1 i).1 * (x₂ i).1 + ((p.2.2 c).1 m₂.1 i).2) := by
            funext i
            exact (rect_comp_lin.trans (congrFun h i)).trans rect_comp_lin.symm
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
  have compCont : ∀ (k : ℕ) (L M N : FinitePointed.{u}),
      Continuous (compRect k (L := L) (M := M) (N := N)) := fun k L M N ↦ by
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
            refine cg_id_comp_eq (idHom k M) (compHom k M M N) (idRect k M) (compRect k)
              (fun _ ↦ rfl) (fun _ ↦ rfl) fun f ↦ ?_
            refine Sigma.ext (Category.id_comp f.1) (heq_of_eq ?_)
            funext c; apply Subtype.ext; funext a; funext i
            have hmid : (mid (𝟙 M) f.1 a).1 = a := rfl
            dsimp only [compRect, idRect]; rw [hmid]; exact rect_id_pair_left _
          comp_id := fun M N ↦ by
            refine cg_comp_id_eq (idHom k N) (compHom k M N N) (idRect k N) (compRect k)
              (fun _ ↦ rfl) (fun _ ↦ rfl) fun f ↦ ?_
            refine Sigma.ext (Category.comp_id f.1) (heq_of_eq ?_)
            funext c; apply Subtype.ext; funext a; funext i
            have hmid : mid f.1 (𝟙 N) a = ⟨⟨c, rfl⟩, ⟨a.1, a.2⟩⟩ := by
              dsimp [mid]
              split
              · rename_i h; cases h.symm.trans a.2
              · rename_i b h
                have hb : b = c := Option.some.inj (h.symm.trans a.2)
                subst hb; rfl
            dsimp only [compRect, idRect]; rw [hmid]; exact rect_id_pair_right _
          assoc := fun K L M N ↦ by
            refine cg_assoc_eq (compHom k K L M) (compHom k K M N)
              (compHom k L M N) (compHom k K L N)
              (compRect k) (compRect k) (compRect k) (compRect k)
              (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) fun f g h ↦ ?_
            refine Sigma.ext (Category.assoc f.1 g.1 h.1) (heq_of_eq ?_)
            funext d; apply Subtype.ext; funext a; funext i
            dsimp only [compRect]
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
                exact rect_assoc_pair _ _ _ } }
  let tForget (k : ℕ) : tE k ⟶ discreteTopologicalCategory FinitePointed.{u} :=
    letI : EnrichedCategory CompactlyGeneratedWeakHausdorff.{u} (tE k) := (tE k).enrichment
    { obj := fun M ↦ M
      map := fun M N ↦ cgHom (X := HomSpace k M N)
        (Y := TopologicalCategory.discreteSpace (M ⟶ N))
        ⟨Sigma.fst, continuous_sigma fun _ ↦ continuous_const⟩
      map_id := fun _ ↦ by
        apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro _; rfl
      map_comp := fun L M N ↦ by
        refine cg_map_comp_eq _ _ _ _ _ fun _ _ ↦ rfl }
  let stabRectLe {k l : ℕ} (hkl : k ≤ l) {S : Type u} (f : Rect k S) : Rect l S :=
    ⟨fun s i ↦ if hi : i.val < k then f.1 s ⟨i.val, hi⟩ else (1, 0), by
      refine ⟨fun s i ↦ ?_, fun q₁ q₂ h ↦ ?_⟩
      · by_cases hi : i.val < k
        · simpa only [hi, dite_true] using f.2.1 s ⟨i.val, hi⟩
        · simp only [hi, dite_false]; norm_num
      · let x₁ : Cube k := fun r ↦ q₁.1 ⟨r.val, Nat.lt_of_lt_of_le r.isLt hkl⟩
        let x₂ : Cube k := fun r ↦ q₂.1 ⟨r.val, Nat.lt_of_lt_of_le r.isLt hkl⟩
        have hk_eq : (fun r : Fin k ↦ (f.1 q₁.2 r).1 * (x₁ r).1 + (f.1 q₁.2 r).2) =
            (fun r : Fin k ↦ (f.1 q₂.2 r).1 * (x₂ r).1 + (f.1 q₂.2 r).2) := by
          funext r
          have hi := congrFun h ⟨r.val, Nat.lt_of_lt_of_le r.isLt hkl⟩
          simpa only [x₁, x₂, r.isLt, dite_true] using hi
        have hpair := @f.2.2 (x₁, q₁.2) (x₂, q₂.2) hk_eq
        apply Prod.ext
        · funext i
          by_cases hi : i.val < k
          · exact congrArg (fun y : Cube k ↦ y ⟨i.val, hi⟩)
              (congrArg (Prod.fst : Cube k × S → Cube k) hpair)
          · apply Subtype.ext
            have hqi := congrFun h i
            simp only [hi, dite_false, one_mul, add_zero] at hqi
            exact hqi
        · exact congrArg (Prod.snd : Cube k × S → S) hpair⟩
  let stabHomFun {k l : ℕ} (hkl : k ≤ l) {M N : FinitePointed.{u}} (f : HomType k M N) :
      HomType l M N :=
    ⟨f.1, fun j ↦ stabRectLe hkl (f.2 j)⟩
  have stabHomCont : ∀ {k l : ℕ} (hkl : k ≤ l) (M N : FinitePointed.{u}),
      Continuous (stabHomFun hkl (M := M) (N := N)) := fun {k l} hkl M N ↦ by
    refine continuous_sigma fun α ↦ ?_
    dsimp only [stabHomFun]
    refine continuous_sigmaMk.comp ?_
    refine continuous_pi fun j ↦ Continuous.subtype_mk ?_ _
    refine continuous_pi fun s ↦ continuous_pi fun i ↦ ?_
    by_cases hi : i.val < k
    · simp only [hi, dite_true]
      exact (continuous_apply (⟨i.val, hi⟩ : Fin k)).comp ((continuous_apply s).comp
        (continuous_subtype_val.comp (continuous_apply j)))
    · simp only [hi, dite_false]
      exact continuous_const
  let tStabLe {k l : ℕ} (hkl : k ≤ l) : tE k ⟶ tE l :=
    @EnrichedFunctor.mk CompactlyGeneratedWeakHausdorff.{u} _ _
      (tE k).Obj (tE k).enrichment (tE l).Obj (tE l).enrichment
      (fun M ↦ M)
      (fun M N ↦ cgHom (X := HomSpace k M N) (Y := HomSpace l M N)
        ⟨stabHomFun hkl, stabHomCont hkl M N⟩)
      (fun M ↦ by
        apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro _
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext j; apply Subtype.ext; funext s; funext i
        change (if hi : i.val < k then ((idRect k M).2 j).1 s ⟨i.val, hi⟩ else (1, 0)) =
          ((idRect l M).2 j).1 s i
        split_ifs <;> rfl)
      (fun L M N ↦ by
        refine cg_map_comp_fn_eq _ _ _ _ _
          (stabHomFun hkl) (stabHomFun hkl) (stabHomFun hkl) (compRect k) (compRect l)
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) fun f g ↦ ?_
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext c; apply Subtype.ext; funext a; funext i
        dsimp only [stabHomFun, stabRectLe, compRect]
        split_ifs with hi
        · rfl
        · norm_num)
  let E (k : ℕ) : SSet.{u} := topologicalNerve (tE k)
  let proj (k : ℕ) : E k ⟶ FinitePointed.nerve.{u} :=
    topologicalNerveMap (tForget k) ≫ (discreteTopologicalNerveIso FinitePointed.{u}).inv
  let stabLe {k l : ℕ} (hkl : k ≤ l) : E k ⟶ E l := topologicalNerveMap (tStabLe hkl)
  let pairE (k : ℕ) : Σ X : SSet.{u}, X ⟶ FinitePointed.nerve.{u} := ⟨E k, proj k⟩
  let pairComm : Σ X : SSet.{u}, X ⟶ FinitePointed.nerve.{u} :=
    ⟨FinitePointed.nerve.{u}, 𝟙 FinitePointed.nerve.{u}⟩
  ∃ (hE : ∀ k : ℕ, ∃ _ : (pairE k).1.Quasicategory, isInfinityOperad (pairE k).1 (pairE k).2)
    (hComm : ∃ _ : pairComm.1.Quasicategory, isInfinityOperad pairComm.1 pairComm.2),
    let operadE (k : ℕ) : Operads := ⟨pairE k, hE k⟩
    let operadComm : Operads := ⟨pairComm, hComm⟩
    ∀ (_ : EnrichedCategory SSet.{u} Operads)
      (e : ∀ P Q : Operads, (P ⟶[SSet.{u}] Q) ≅ (Map P Q : SSet.{u})),
      let j (P Q : Operads) : (P ⟶[SSet.{u}] Q) ⟶ (obj P ⟶[SSet.{u}] obj Q) :=
        (e P Q).hom ≫ (Map P Q).ι ≫ (Alg P Q).ι ≫ (sliceSimplicialSectionIso (obj P) (obj Q)).hom
      (∀ P : Operads, eId SSet.{u} P ≫ j P P = eId SSet.{u} (obj P)) →
      (∀ P Q R : Operads, eComp SSet.{u} P Q R ≫ j P R =
        (j P Q ⊗ₘ j Q R) ≫ eComp SSet.{u} (obj P) (obj Q) (obj R)) →
      let OpInf : SSet.{u + 1} :=
        simplicialNerveFunctor.obj (simplicialEnrichmentULift.{u, u + 1} Operads)
      let arrowOf {P Q : Operads}
          (m : ForgetEnrichment.of SSet.{u + 1}
              (show TransportEnrichment SSet.uliftFunctor.{u + 1, u} Operads from P) ⟶
            ForgetEnrichment.of SSet.{u + 1}
              (show TransportEnrichment SSet.uliftFunctor.{u + 1, u} Operads from Q)) :
          P.1.1 ⟶ Q.1.1 :=
        let s : (P ⟶[SSet.{u}] Q) _⦋0⦌ :=
          ((ForgetEnrichment.homTo SSet.{u + 1} m).app (op ⦋0⦌) PUnit.unit).down
        (overMappingSpaceVertexEquiv (obj P) (obj Q)
          (((e P Q).hom ≫ (Map P Q).ι ≫ (Alg P Q).ι).app (op ⦋0⦌) s)).left
      ∃ (F : Join (ULift.{u + 1} ℕ) PUnit.{u + 2} ⥤
          ForgetEnrichment SSet.{u + 1} (TransportEnrichment SSet.uliftFunctor.{u + 1, u} Operads)),
        (∃ (hObjE : ∀ k : ℕ, F.obj (Join.left (ULift.up k)) =
            ForgetEnrichment.of SSet.{u + 1}
              (show TransportEnrichment SSet.uliftFunctor.{u + 1, u} Operads from operadE k))
          (hObjC : F.obj (Join.right PUnit.unit) =
            ForgetEnrichment.of SSet.{u + 1}
              (show TransportEnrichment SSet.uliftFunctor.{u + 1, u} Operads from operadComm)),
          (∀ {k l : ℕ} (hkl : k ≤ l),
            arrowOf (eqToHom (hObjE k).symm ≫
              F.map ((Join.inclLeft (ULift.{u + 1} ℕ) PUnit.{u + 2}).map
                (homOfLE (show ULift.up k ≤ ULift.up l from hkl))) ≫
              eqToHom (hObjE l)) = stabLe hkl) ∧
          (∀ k : ℕ,
            arrowOf (eqToHom (hObjE k).symm ≫
              F.map (Join.edge (ULift.up k) PUnit.unit) ≫
              eqToHom hObjC) = proj k)) ∧
        let nerveF : nerve (Join (ULift.{u + 1} ℕ) PUnit.{u + 2}) ⟶ OpInf :=
          nerveToDiscreteSimplicialNerve _ ≫
            simplicialNerveFunctor.map (ordinaryFunctorEnriched F)
        let joinMap : simplicialJoin (nerve (ULift.{u + 1} ℕ)) (Δ[0] : SSet.{u + 1}) ⟶ OpInf :=
          simplicialJoinBifunctor.map (𝟙 _ ×ₘ punitNerveIso.inv) ≫
            (nerveJoinIso (ULift.{u + 1} ℕ) PUnit.{u + 2}).inv ≫ nerveF
        let D : nerve (ULift.{u + 1} ℕ) ⟶ OpInf := simplicialJoinInl _ _ ≫ joinMap
        let c : (simplicialUndercategory D) _⦋0⦌ :=
          SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv D Δ[0]).symm ⟨joinMap, rfl⟩)
        IsInfinityColimit D c

end HASpec
