module

public import HigherAlgebra.FinitePointed.Smash
public import HigherAlgebra.Operad.Bifunctor
public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Operad.SmashPattern
import HigherAlgebra.FinitePointed.SmashLaws
-- The private theorem `edgeOver_tensor_map` of this module is used.
import all HigherAlgebra.Operad.BifunctorEdges
-- The private theorems `lift_const_one_baseMap_smash` and `lift_id_const_one_baseMap_smash` of this
-- module are used.
import all HigherAlgebra.Operad.CommutativeAlgebraCoproducts.AlgebraOperad
-- The private theorems `smash_obj_one_left`, `smash_obj_one_right`, and their values on pairs are
-- used.
import all HigherAlgebra.Operad.CommutativeAlgebraCoproducts.ShuffleCalculation
public import HigherAlgebra.Operad.CommutativeAlgebraOperads.MappingSpaceParts
import HigherAlgebra.Quasicategory.MappingSpaceComponents

/-!
# Actions of the smash product on an ∞-operad

Let `π : X ⟶ N(Fin∗)` be an ∞-operad. We study maps `T : X × N(Fin∗) ⟶ X` over the smash product of
finite pointed sets that send pairs of inert edges to inert edges and for which `T(-, ⟨1⟩)` is the
identity (`IsSmashAction`). We write `T(e, g)` for the value at an edge `e` of `X` and a morphism
`g` of finite pointed sets (`actEdge`, and `IsSmashAction.toOne` and `IsSmashAction.fromOne` for the
edges that end or start at a value `T(x, ⟨1⟩) = x`).

Let `a` be an object over `⟨1⟩`. Then `T(a, K)` lies over `K`, and `T(a, g)` lies over `g`.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.FinitePointed
  HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Operad.CommutativeAlgebraCoproducts (const_nerveVertex_eq_nerveEdge_id
  lift_const_one_baseMap_smash lift_id_const_one_baseMap_smash)
open HigherAlgebra.Operad.CommutativeAlgebraCoproducts.CommutativeAlgebraOperad
  (homMk_comp_of_edge_eq smash_obj_one_left smash_obj_one_right)
open HigherAlgebra.Operad.SmashPattern (baseMap)
open HigherToposTheory (IsCocartesianEdge homotopyEnrichmentEdge homotopyHomMap
  homotopyHomPostcompose homotopyHomPrecompose nerveEdge nerveVertex yonedaEquiv_symm_id_edge)
open HigherToposTheory.SimplicialMap (homotopyEnrichmentVertex)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CommutativeAlgebraOperads

/-- The smash product of `m` with the constant map with value `⟨1⟩` is `m`. -/
theorem lift_const_one_baseMap {K : SSet.{u}} (m : K ⟶ FinitePointed.nerve.{u}) :
    lift m (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ≫ baseMap smashFunctor.{u} = m := by
  have h := congrArg (m ≫ ·) lift_id_const_one_baseMap_smash.{u}
  rwa [comp_lift_assoc, Category.comp_id, SSet.comp_const] at h

/-- The smash product of the constant map with value `⟨1⟩` with `m` is `m`. -/
theorem lift_one_const_baseMap {K : SSet.{u}} (m : K ⟶ FinitePointed.nerve.{u}) :
    lift (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) m ≫ baseMap smashFunctor.{u} = m := by
  have h := congrArg (m ≫ ·) lift_const_one_baseMap_smash.{u}
  rwa [comp_lift_assoc, Category.comp_id, SSet.comp_const] at h

variable {X : SSet.{u}}

/-- A map `T : X × N(Fin∗) ⟶ X` over the smash product that sends pairs of inert edges to inert
edges and for which `T(-, ⟨1⟩)` is the identity. -/
structure IsSmashAction (π : X ⟶ FinitePointed.nerve.{u}) (T : X ⊗ FinitePointed.nerve.{u} ⟶ X) :
    Prop where
  /-- The map lies over the smash product and preserves inert edges. -/
  isOperadBifunctor : IsOperadBifunctor (baseMap smashFunctor) π (𝟙 _) π T
  /-- The pointed set `⟨1⟩` acts as the identity. -/
  one : lift (𝟙 X) (SSet.const (nerveVertex (FinitePointed.obj.{u} 1))) ≫ T = 𝟙 X

/-! ### Values of an action -/

/-- The map `T(-, K)`. -/
@[expose] noncomputable def actFunctor (T : X ⊗ FinitePointed.nerve.{u} ⟶ X)
    (K : FinitePointed.{u}) : X ⟶ X :=
  lift (𝟙 X) (SSet.const (nerveVertex K)) ≫ T

/-- The edge `T(e, g)`. -/
noncomputable def actEdge (T : X ⊗ FinitePointed.nerve.{u} ⟶ X) {x y : X _⦋0⦌} (e : Edge x y)
    {K K' : FinitePointed.{u}} (g : K ⟶ K') :
    Edge ((actFunctor T K).app (op ⦋0⦌) x) ((actFunctor T K').app (op ⦋0⦌) y) :=
  Edge.map (X := X ⊗ FinitePointed.nerve.{u}) (e.tensor (nerve.edgeMk g)) T

/-- As a map from `Δ[1]`, the edge `T(e, g)` is the value of `T` at the pair `(e, g)`. -/
theorem symm_actEdge (T : X ⊗ FinitePointed.nerve.{u} ⟶ X) {x y : X _⦋0⦌} (e : Edge x y)
    {K K' : FinitePointed.{u}} (g : K ⟶ K') :
    SSet.yonedaEquiv.symm (actEdge T e g).edge =
      lift (SSet.yonedaEquiv.symm e.edge) (nerveEdge g) ≫ T :=
  symm_tensor_map T e (nerve.edgeMk g : Edge (X := FinitePointed.nerve.{u}) _ _)

/-- The edge `T(e, 𝟙 K)` is the value of the map `T(-, K)` at `e`. -/
theorem actEdge_id_edge (T : X ⊗ FinitePointed.nerve.{u} ⟶ X) {x y : X _⦋0⦌} (e : Edge x y)
    (K : FinitePointed.{u}) : (actEdge T e (𝟙 K)).edge = (e.map (actFunctor T K)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [symm_actEdge, ← const_nerveVertex_eq_nerveEdge_id, Edge.map_edge,
    ← SSet.yonedaEquiv_symm_comp, actFunctor, ← Category.assoc, comp_lift, Category.comp_id,
    SSet.comp_const]

/-- The values of `T` at composable pairs of edges form a triangle. -/
theorem nonempty_compStruct_actEdge (T : X ⊗ FinitePointed.nerve.{u} ⟶ X) {x y z : X _⦋0⦌}
    {e₁ : Edge x y} {e₂ : Edge y z} {e₃ : Edge x z} (τ : Edge.CompStruct e₁ e₂ e₃)
    {K₁ K₂ K₃ : FinitePointed.{u}} {g₁ : K₁ ⟶ K₂} {g₂ : K₂ ⟶ K₃} {g₃ : K₁ ⟶ K₃}
    (h : g₁ ≫ g₂ = g₃) :
    Nonempty (Edge.CompStruct (actEdge T e₁ g₁) (actEdge T e₂ g₂) (actEdge T e₃ g₃)) :=
  ⟨Edge.CompStruct.map (X := X ⊗ FinitePointed.nerve.{u})
    (τ.tensor ((nerve.nonempty_compStruct_iff g₁ g₂ g₃).2 h).some) T⟩

private theorem edgeOver_cast {p : X ⟶ FinitePointed.nerve.{u}} {x y x' y' : X _⦋0⦌}
    {e : Edge x y} {e' : Edge x' y'} (hee' : e.edge = e'.edge) {M M' N N' : FinitePointed.{u}}
    {f : M ⟶ N} {f' : M' ⟶ N'} (he : EdgeOver p e f) (hM : M = M') (hN : N = N')
    (w : f ≫ eqToHom hN = eqToHom hM ≫ f') : EdgeOver p e' f' := by
  subst hM hN
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at w
  subst w
  exact (congrArg (p.app (op ⦋1⦌)) hee'.symm).trans he

namespace IsSmashAction

variable {π : X ⟶ FinitePointed.nerve.{u}} {T : X ⊗ FinitePointed.nerve.{u} ⟶ X}
  (h : IsSmashAction π T)

include h

/-- The value `T(x, ⟨1⟩)` is `x`. -/
theorem actFunctor_one_app (x : X _⦋0⦌) :
    (actFunctor T (FinitePointed.obj 1)).app (op ⦋0⦌) x = x :=
  ConcreteCategory.congr_hom (congr_app h.one (op ⦋0⦌)) x

/-- The value `T(e, 𝟙 ⟨1⟩)` is `e`. -/
theorem actEdge_one {x y : X _⦋0⦌} (e : Edge x y) :
    (actEdge T e (𝟙 (FinitePointed.obj 1))).edge = e.edge :=
  (actEdge_id_edge T e _).trans
    (ConcreteCategory.congr_hom (congr_app h.one (op ⦋1⦌)) e.edge)

/-- For `e : x ⟶ y` and `g : K ⟶ ⟨1⟩`, the edge `T(e, g)` with target `T(y, ⟨1⟩) = y`. -/
noncomputable def toOne {x y : X _⦋0⦌} (e : Edge x y) {K : FinitePointed.{u}}
    (g : K ⟶ FinitePointed.obj 1) : Edge ((actFunctor T K).app (op ⦋0⦌) x) y :=
  Edge.mk (actEdge T e g).edge (actEdge T e g).src_eq
    ((actEdge T e g).tgt_eq.trans (h.actFunctor_one_app y))

/-- For `g : ⟨1⟩ ⟶ K`, the edge `T(x, g)` with source `T(x, ⟨1⟩) = x`. -/
noncomputable def fromOne (x : X _⦋0⦌) {K : FinitePointed.{u}} (g : FinitePointed.obj 1 ⟶ K) :
    Edge x ((actFunctor T K).app (op ⦋0⦌) x) :=
  Edge.mk (actEdge T (Edge.id x) g).edge
    ((actEdge T (Edge.id x) g).src_eq.trans (h.actFunctor_one_app x))
    (actEdge T (Edge.id x) g).tgt_eq

/-! ### Composites -/

section

variable [X.Quasicategory] {x y z : X _⦋0⦌} {e₁ : Edge x y} {e₂ : Edge y z} {e₃ : Edge x z}
  {K K' : FinitePointed.{u}}

/-- The composite of `T(e₁, k)` and `T(e₂, g)`. -/
theorem homMk_actEdge_comp_toOne (he : homMk e₁ ≫ homMk e₂ = homMk e₃) {k : K ⟶ K'}
    {g : K' ⟶ FinitePointed.obj 1} {l : K ⟶ FinitePointed.obj 1} (hl : k ≫ g = l) :
    homMk (actEdge T e₁ k) ≫ homMk (h.toOne e₂ g) = homMk (h.toOne e₃ l) :=
  homMk_comp_of_edge_eq
    (nonempty_compStruct_actEdge T (nonempty_compStruct_iff.2 he).some hl).some rfl rfl
    (h.actFunctor_one_app z) rfl rfl rfl

/-- The composite of `T(e₁, g)` and `e₂`. -/
theorem homMk_toOne_comp (he : homMk e₁ ≫ homMk e₂ = homMk e₃) (g : K ⟶ FinitePointed.obj 1) :
    homMk (h.toOne e₁ g) ≫ homMk e₂ = homMk (h.toOne e₃ g) :=
  homMk_comp_of_edge_eq
    (nonempty_compStruct_actEdge T (nonempty_compStruct_iff.2 he).some (Category.comp_id g)).some
    rfl (h.actFunctor_one_app y) (h.actFunctor_one_app z) rfl (h.actEdge_one e₂) rfl

/-- If `k` is a section of `g`, then `T(x, k)` is a section of `T(x, g)`. -/
theorem homMk_fromOne_comp_toOne (x : X _⦋0⦌) {k : FinitePointed.obj 1 ⟶ K}
    {g : K ⟶ FinitePointed.obj 1} (hk : k ≫ g = 𝟙 _) :
    homMk (h.fromOne x k) ≫ homMk (h.toOne (Edge.id x) g) = 𝟙 _ := by
  rw [← HomotopyCategory.homMk_id]
  exact homMk_comp_of_edge_eq
    (nonempty_compStruct_actEdge T (Edge.CompStruct.idComp (Edge.id x)) hk).some
    (h.actFunctor_one_app x) rfl (h.actFunctor_one_app x) rfl rfl (h.actEdge_one _)

end

/-! ### Underlying morphisms of finite pointed sets -/

/-- The edge `T(e, g)` lies over the smash product of the underlying morphisms. -/
theorem edgeOver_actEdge {x y : X _⦋0⦌} {e : Edge x y} {M M' K K' : FinitePointed.{u}}
    {f : M ⟶ M'} (he : EdgeOver π e f) (g : K ⟶ K') :
    EdgeOver π (actEdge T e g) (smashFunctor.map (CategoryTheory.Prod.mkHom f g)) :=
  edgeOver_tensor_map h.isOperadBifunctor.1 he
    (rfl : EdgeOver (𝟙 FinitePointed.nerve.{u}) (nerve.edgeMk g) g)

/-- The edge `T(e, g)` for a morphism `g : K ⟶ ⟨1⟩` lies over the smash product, where the target
`M' ∧ ⟨1⟩` is identified with `M'`. -/
theorem edgeOver_toOne {x y : X _⦋0⦌} {e : Edge x y} {M M' K : FinitePointed.{u}}
    {f : M ⟶ M'} (he : EdgeOver π e f) (g : K ⟶ FinitePointed.obj 1)
    (hM' : smashFunctor.obj (M', FinitePointed.obj 1) = M') :
    EdgeOver π (h.toOne e g)
      (smashFunctor.map (CategoryTheory.Prod.mkHom f g) ≫ eqToHom hM') :=
  edgeOver_cast rfl (h.edgeOver_actEdge he g) rfl hM'
    (by rw [eqToHom_refl, Category.id_comp])

/-- For an edge `e` with target over `⟨1⟩`, the edge `T(e, 𝟙 K)` lies over the smash product, where
the target `⟨1⟩ ∧ K` is identified with `K`. -/
theorem edgeOver_actEdge_id {x y : X _⦋0⦌} {e : Edge x y} {M : FinitePointed.{u}}
    {f : M ⟶ FinitePointed.obj 1} (he : EdgeOver π e f) {K : FinitePointed.{u}}
    (hK : smashFunctor.obj (FinitePointed.obj 1, K) = K) :
    EdgeOver π (actEdge T e (𝟙 K))
      (smashFunctor.map (CategoryTheory.Prod.mkHom f (𝟙 K)) ≫ eqToHom hK) :=
  edgeOver_cast rfl (h.edgeOver_actEdge he (𝟙 K)) rfl hK
    (by rw [eqToHom_refl, Category.id_comp])

section

variable {a : X _⦋0⦌} (ha : π.app (op ⦋0⦌) a = ComposableArrows.mk₀ (FinitePointed.obj 1))
  {K K' : FinitePointed.{u}}

include ha

/-- For an object `a` over `⟨1⟩`, the edge `T(a, g)` lies over `g`. -/
theorem edgeOver_actEdge_of_one (g : K ⟶ K') : EdgeOver π (actEdge T (Edge.id a) g) g := by
  refine edgeOver_cast rfl (h.edgeOver_actEdge (EdgeOver.id ha) g) (smash_obj_one_left K)
    (smash_obj_one_left K') ?_
  have hg := Functor.congr_hom smashFunctor_strict.{u}.2.1 g
  change smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 (FinitePointed.obj 1)) g) = _ at hg
  rw [hg, Functor.id_map, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- For an object `a` over `⟨1⟩`, the object `T(a, K)` lies over `K`. -/
theorem actFunctor_app_over (K : FinitePointed.{u}) :
    π.app (op ⦋0⦌) ((actFunctor T K).app (op ⦋0⦌) a) = ComposableArrows.mk₀ K :=
  (h.edgeOver_actEdge_of_one ha (𝟙 K)).source

/-- For an object `a` over `⟨1⟩`, the edge `T(a, g) : T(a, K) ⟶ a` lies over `g`. -/
theorem edgeOver_toOne_of_one (g : K ⟶ FinitePointed.obj 1) :
    EdgeOver π (h.toOne (Edge.id a) g) g :=
  h.edgeOver_actEdge_of_one ha g

/-- For an object `a` over `⟨1⟩`, the edge `T(a, g) : a ⟶ T(a, K)` lies over `g`. -/
theorem edgeOver_fromOne (g : FinitePointed.obj 1 ⟶ K) : EdgeOver π (h.fromOne a g) g :=
  h.edgeOver_actEdge_of_one ha g

end

/-- The value of an action at a pair of inert edges is coCartesian. -/
theorem isCocartesianEdge_toOne {x y : X _⦋0⦌} {e : Edge x y} {M M' K : FinitePointed.{u}}
    {f : M ⟶ M'} (hf : IsInert f) (he : IsCocartesianLift π e f) {g : K ⟶ FinitePointed.obj 1}
    (hg : IsInert g) : IsCocartesianEdge π (SSet.yonedaEquiv.symm (h.toOne e g).edge) := by
  change IsCocartesianEdge π (SSet.yonedaEquiv.symm (actEdge T e g).edge)
  rw [symm_actEdge]
  exact (h.isOperadBifunctor.2 _ _ (isInertEdge_iff.2 ⟨M, M', f, hf, he⟩)
    ⟨⟨K, _, g, Category.comp_id _, hg⟩,
      CommutativeAlgebraCoproducts.isCocartesianEdge_id _⟩).2

/-! ### Naturality -/

section

variable [X.Quasicategory]

local notation "V" => homotopyEnrichmentVertex

/-- The edges `T(x, g) : T(x, K) ⟶ x` are natural in `x`, also on mapping spaces. -/
theorem homotopyHomMap_comp_postcompose_toOne {K : FinitePointed.{u}}
    (g : K ⟶ FinitePointed.obj 1) (x y : X _⦋0⦌) :
    homotopyHomMap (actFunctor T K) (x := x) (y := y) rfl rfl ≫
        homotopyHomPostcompose (V X _) (homotopyEnrichmentEdge (h.toOne (Edge.id y) g)) =
      homotopyHomPrecompose (homotopyEnrichmentEdge (h.toOne (Edge.id x) g)) (V X y) := by
  have hW (w : X _⦋0⦌) : lift (SSet.const w) (𝟙 (Δ[1] : SSet.{u})) ≫ (X ◁ nerveEdge g) ≫ T =
      SSet.yonedaEquiv.symm (h.toOne (Edge.id w) g).edge := by
    refine Eq.trans ?_ (symm_actEdge T (Edge.id w) g).symm
    rw [yonedaEquiv_symm_id_edge, lift_whiskerLeft_assoc, Category.id_comp]
  have h₀ : lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
      (X ◁ nerveEdge g) ≫ T = actFunctor T K := by
    rw [lift_whiskerLeft_assoc, actFunctor]
    congr 2
  have h₁ : lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
      (X ◁ nerveEdge g) ≫ T = 𝟙 X := by
    refine Eq.trans ?_ h.one
    rw [lift_whiskerLeft_assoc]
    congr 2
  refine (homotopyHomMap_cylinder_naturality ((X ◁ nerveEdge g) ≫ T) (actFunctor T K) (𝟙 X) x y
    h₀ h₁ (h.toOne (Edge.id x) g) (h.toOne (Edge.id y) g) (hW x) (hW y)).trans ?_
  rw [homotopyHomMap_id]
  exact Category.id_comp _

end

end IsSmashAction

end HigherAlgebra.Operad.CommutativeAlgebraOperads
