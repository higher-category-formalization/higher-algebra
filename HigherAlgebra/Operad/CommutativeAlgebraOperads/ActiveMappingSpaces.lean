module

public import HigherAlgebra.Operad.CommutativeAlgebraOperads.SmashAction
public import HigherAlgebra.Operad.MultimorphismSpace
public import HigherAlgebra.Operad.UnitalInclusions
-- The private morphism `diagonal` and the private theorems on `eqToHom`, `smash_ρ_ρ` and
-- `smash_obj_one_left`, `smash_obj_one_right` are used.
import all HigherAlgebra.Operad.CommutativeAlgebraCoproducts.ShuffleCalculation
import HigherAlgebra.Operad.BifunctorEdges
import HigherAlgebra.Operad.InitialObjects
-- The private theorem `hom_ext` of this module is used.
import all HigherAlgebra.Operad.SymmetricMonoidalSubcategory
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter1.DegenerateEdgeMaps

/-!
# Mapping spaces of an ∞-operad with an action of the smash product

Let `π : X ⟶ N(Fin∗)` be an ∞-operad with an action `T` of the smash product (`IsSmashAction`). We
show that `X` is unital (`IsSmashAction.isInitial`) and that spaces of active morphisms are
products: let `Y` be an object over `M` with inert edges `r i : Y ⟶ a i`, and let `u i : a i ⟶ Y` be
sections of `r i` over the inclusions. For an object `x` over `⟨1⟩`, composition with the edges
`u i` identifies the space of maps `Y ⟶ x` over the active morphism `M ⟶ ⟨1⟩` with the product of
the spaces of maps `a i ⟶ x` over the identity (`IsSmashAction.isHomotopyProduct_precompose`).

For the proof let `B = T(x, M)`, an object over `M`. By the Segal condition, the space of maps
`Y ⟶ B` over the identity of `M` is the product of the spaces of maps `Y ⟶ x` over the morphisms
`ρ M i`, which are the spaces of maps `a i ⟶ x`. Composition with `T(x, M ⟶ ⟨1⟩) : B ⟶ x` gives a
map to the space of active maps `Y ⟶ x`, and it is compatible with the projections to the factors.
It has a section, which sends `v : Y ⟶ x` to the composite of `T(v, M) : T(Y, M) ⟶ T(x, M)` with an
edge `δ : Y ⟶ T(Y, M)` over the diagonal of `M` (`IsSmashAction.exists_diagonal`).
-/

public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory MonoidalCategory
  Opposite SSet
open HigherAlgebra.Operad.CommutativeAlgebraCoproducts.CommutativeAlgebraOperad
open HigherToposTheory (homotopyEnrichmentEdge homotopyHomMap homotopyHomPostcompose
  homotopyHomPrecompose toSimplicialGeometricHomotopyCategory yonedaEquiv_symm_id_edge)
open HigherToposTheory.SimplicialMap (homotopyEnrichmentVertex)
open LeanFormalizations.Quasicategories (IsInitial)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CommutativeAlgebraOperads

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "V" => homotopyEnrichmentVertex

/-! ### The diagonal of a finite pointed set -/

private theorem comp_toFun {M N K : FinitePointed.{u}} (f : M ⟶ N) (g : N ⟶ K)
    (x : Option (ULift.{u} (Fin M.arity))) : (f ≫ g).toFun x = g.toFun (f.toFun x) :=
  rfl

/-- The composite of the diagonal and `M ∧ (M ⟶ ⟨1⟩)` is the identity. -/
private theorem diagonal_comp_allToOne_right (M : FinitePointed.{u}) :
    diagonal M.arity ≫ smashFunctor.map (CategoryTheory.Prod.mkHom (𝟙 M) (allToOne M)) ≫
      eqToHom (smash_obj_one_right M) = 𝟙 M :=
  hom_ext fun i ↦ by
    exact (congrArg (eqToHom (smash_obj_one_right M)).toFun (smashFunctor_map_pair _ _ i i)).trans
      (eqToHom_smash_right_pair M i)

/-- The composite of the diagonal and `(M ⟶ ⟨1⟩) ∧ M` is the identity. -/
private theorem diagonal_comp_allToOne_left (M : FinitePointed.{u}) :
    diagonal M.arity ≫ smashFunctor.map (CategoryTheory.Prod.mkHom (allToOne M) (𝟙 M)) ≫
      eqToHom (smash_obj_one_left M) = 𝟙 M :=
  hom_ext fun i ↦ by
    exact (congrArg (eqToHom (smash_obj_one_left M)).toFun (smashFunctor_map_pair _ _ i i)).trans
      (eqToHom_smash_left_pair M i)

/-- The composite of the diagonal and `ρ M i ∧ M` is the composite of `ρ M i` and the inclusion. -/
private theorem diagonal_comp_ρ_left (M : FinitePointed.{u}) (i : ULift.{u} (Fin M.arity)) :
    diagonal M.arity ≫ smashFunctor.map (CategoryTheory.Prod.mkHom (ρ M i) (𝟙 M)) ≫
      eqToHom (smash_obj_one_left M) = ρ M i ≫ inclusion M i :=
  hom_ext fun j ↦ by
    refine (congrArg (eqToHom (smash_obj_one_left M)).toFun
      (smashFunctor_map_pair (ρ M i) (𝟙 M) j j)).trans ?_
    rw [comp_toFun, ρ_toFun]
    by_cases h : j = i
    · subst h
      rw [ite_eq_left rfl]
      exact eqToHom_smash_left_pair M j
    · rw [ite_eq_right fun h' ↦ h (Option.some.inj h')]
      exact (eqToHom (smash_obj_one_left M)).map_point

/-- The composite of the diagonal and a projection of `M ∧ M`. -/
private theorem diagonal_comp_ρ (M : FinitePointed.{u}) (i j : ULift.{u} (Fin M.arity)) :
    diagonal M.arity ≫ ρ (smashFunctor.obj (M, M)) (smashPair (i, j)) =
      (ρ M i ≫ inclusion M i) ≫ ρ M j := by
  by_cases h : i = j
  · subst h
    rw [Category.assoc, inclusion_comp_ρ_self, Category.comp_id]
    exact diagonal_comp_ρ_self M.arity i
  · refine hom_ext fun k ↦ ?_
    refine (ρ_toFun _ _ _).trans ((ite_eq_right fun h' ↦ h ?_).trans ?_)
    · have := smashPair.injective (Option.some.inj h')
      exact (congrArg Prod.fst this).symm.trans (congrArg Prod.snd this)
    · rw [comp_toFun, comp_toFun, ρ_toFun, ρ_toFun]
      by_cases hk : k = i
      · rw [ite_eq_left (congrArg some hk)]
        exact (ite_eq_right fun h' ↦ h (Option.some.inj h')).symm
      · rw [ite_eq_right fun h' ↦ hk (Option.some.inj h')]
        rfl

variable {X : SSet.{u}} [X.Quasicategory] {π : X ⟶ FinitePointed.nerve.{u}}
  {T : X ⊗ FinitePointed.nerve.{u} ⟶ X}

/-- Two edges over `f` and `g` have a composite over `f ≫ g`. -/
theorem exists_comp_edgeOver {x y z : X _⦋0⦌} {M N K : FinitePointed.{u}} {f : M ⟶ N} {g : N ⟶ K}
    {e : Edge x y} {d : Edge y z} (he : EdgeOver π e f) (hd : EdgeOver π d g) :
    ∃ c : Edge x z, EdgeOver π c (f ≫ g) ∧ homMk e ≫ homMk d = homMk c := by
  obtain ⟨c, ⟨τ⟩⟩ := exists_compStruct e d
  exact ⟨c, he.comp τ hd, nonempty_compStruct_iff.1 ⟨τ⟩⟩

namespace IsSmashAction

variable (h : IsSmashAction π T) (hπ : IsInfinityOperad π)

include h

/-- For an object `a` over `⟨1⟩`, the edges `T(a, ρ K j) : T(a, K) ⟶ a` are coCartesian. -/
theorem isCocartesianLift_toOne {a : X _⦋0⦌}
    (ha : π.app (op ⦋0⦌) a = ComposableArrows.mk₀ (FinitePointed.obj 1)) {K : FinitePointed.{u}}
    (j : ULift.{u} (Fin K.arity)) :
    IsCocartesianLift π (h.toOne (Edge.id a) (ρ K j)) (ρ K j) :=
  ⟨h.edgeOver_toOne_of_one ha _, h.isCocartesianEdge_toOne (f := 𝟙 _)
    (fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩)
    ⟨EdgeOver.id ha, by
      rw [yonedaEquiv_symm_id_edge]
      exact (isInertEdge_const π a).2⟩ (isInert_ρ K j)⟩

include hπ

/-- For an object `Y` over `M` there is an edge `δ : Y ⟶ T(Y, M)` over the diagonal of `M` such that
the composite of `δ` with the edge `T(Y, M) ⟶ Y` induced by `M ⟶ ⟨1⟩` is the identity. -/
private theorem exists_diagonal {M : FinitePointed.{u}} {Y : X _⦋0⦌}
    (hY : π.app (op ⦋0⦌) Y = ComposableArrows.mk₀ M) :
    ∃ δ : Edge Y ((actFunctor T M).app (op ⦋0⦌) Y), EdgeOver π δ (diagonal M.arity) ∧
      homMk δ ≫ homMk (h.toOne (Edge.id Y) (allToOne M)) = 𝟙 _ := by
  choose a r hr using fun i ↦ hπ.1 M _ (ρ M i) (isInert_ρ M i) Y hY
  have ha (i) := (hr i).1.target
  let e : ULift.{u} (Fin (smashFunctor.obj (M, M)).arity) ≃ _ :=
    (smashPair (m := M.arity) (n := M.arity)).symm
  have hTY : π.app (op ⦋0⦌) ((actFunctor T M).app (op ⦋0⦌) Y) =
      ComposableArrows.mk₀ (smashFunctor.obj (M, M)) :=
    (h.edgeOver_actEdge (EdgeOver.id hY) (𝟙 M)).source
  -- The edges from `a i` to `T(a i, M)`.
  have hj (i) := h.edgeOver_fromOne (ha i) (inclusion M i)
  choose w hw hw' using fun i ↦ exists_comp_edgeOver (hr i).1 (hj i)
  choose c hc hc' using fun (k : _ × _) ↦ exists_comp_edgeOver (hw k.1)
    (h.edgeOver_toOne_of_one (ha k.1) (ρ M k.2))
  obtain ⟨δ, hδ, hδ'⟩ := (hπ.2.1 M (smashFunctor.obj (M, M)) (diagonal M.arity) Y _ hY hTY
    (fun k ↦ a (e k).1) (fun k ↦ h.toOne (r (e k).1) (ρ M (e k).2)) (fun k ↦ ⟨by
      have := h.edgeOver_toOne (hr (e k).1).1 (ρ M (e k).2) rfl
      rw [smash_ρ_ρ] at this
      exact (this.trans (congrArg ComposableArrows.mk₁ (Category.comp_id _))).trans
        (congrArg (fun k ↦ ComposableArrows.mk₁ (ρ (smashFunctor.obj (M, M)) k))
        (Equiv.apply_symm_apply smashPair k)),
      h.isCocartesianEdge_toOne (isInert_ρ M _) (hr _) (isInert_ρ M _)⟩)).exists_edge
    (fun k ↦ c (e k)) fun k ↦ by
      have := hc (e k)
      rw [← diagonal_comp_ρ] at this
      exact this.trans (congrArg (fun k ↦ ComposableArrows.mk₁
        (diagonal M.arity ≫ ρ (smashFunctor.obj (M, M)) k)) (Equiv.apply_symm_apply smashPair k))
  refine ⟨δ, hδ, ?_⟩
  have hδc (i j) : homMk δ ≫ homMk (h.toOne (r i) (ρ M j)) = homMk (c (i, j)) := by
    have := nonempty_compStruct_iff.1 (hδ' (smashPair (i, j)))
    rwa [show e (smashPair (i, j)) = (i, j) from Equiv.symm_apply_apply _ _] at this
  -- The composite of `δ` with `T(r i, M)`.
  have hδr (i) : homMk δ ≫ homMk (actEdge T (r i) (𝟙 M)) = homMk (w i) := by
    obtain ⟨d, hd, hd'⟩ := exists_comp_edgeOver hδ
      (h.edgeOver_actEdge_id (hr i).1 (smash_obj_one_left M))
    rw [diagonal_comp_ρ_left] at hd
    rw [hd']
    refine (hπ.2.1 M M _ Y _ hY (h.actFunctor_app_over (ha i) M) _ _
      (h.isCocartesianLift_toOne (ha i))).homMk_eq hd (hw i) fun j ↦ ?_
    rw [← hd', Category.assoc, h.homMk_actEdge_comp_toOne (e₃ := r i)
      (by rw [HomotopyCategory.homMk_id, Category.comp_id]) (Category.id_comp _), hδc]
    exact (hc' (i, j)).symm
  obtain ⟨d, hd, hd'⟩ := exists_comp_edgeOver hδ
    (h.edgeOver_toOne (EdgeOver.id hY) (allToOne M) (smash_obj_one_right M))
  rw [diagonal_comp_allToOne_right] at hd
  rw [hd', ← HomotopyCategory.homMk_id]
  refine (hπ.2.1 M M _ Y _ hY hY _ _ hr).homMk_eq hd (EdgeOver.id hY) fun i ↦ ?_
  rw [HomotopyCategory.homMk_id, Category.id_comp, ← hd', Category.assoc,
    h.homMk_toOne_comp (e₃ := r i) (by rw [HomotopyCategory.homMk_id, Category.id_comp]),
    ← h.homMk_actEdge_comp_toOne (e₁ := r i) (e₂ := Edge.id _) (k := 𝟙 M)
      (by rw [HomotopyCategory.homMk_id, Category.comp_id]) (Category.id_comp _),
    ← Category.assoc, hδr, ← hw', Category.assoc,
    h.homMk_fromOne_comp_toOne _ (CommutativeAlgebraCoproducts.inclusion_comp_allToOne M i),
    Category.comp_id]

/-- The product decomposition of spaces of active maps, assuming that on maps `a i ⟶ T(x, M)` over
an inclusion the composition with `T(x, M ⟶ ⟨1⟩)` agrees with the composition with `T(x, ρ M i)`. -/
private theorem isHomotopyProduct_aux {M : FinitePointed.{u}} {Y x : X _⦋0⦌}
    (hY : π.app (op ⦋0⦌) Y = ComposableArrows.mk₀ M)
    (hx : π.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1))
    {a : ULift.{u} (Fin M.arity) → X _⦋0⦌} {r : ∀ i, Edge Y (a i)}
    (hr : ∀ i, IsCocartesianLift π (r i) (ρ M i)) {u : ∀ i, Edge (a i) Y}
    (hu : ∀ i, EdgeOver π (u i) (inclusion M i)) (hur : ∀ i, homMk (u i) ≫ homMk (r i) = 𝟙 _)
    (hall : ∀ i, (Q).map (mappingSpaceOverPostcompose (a i) (h.toOne (Edge.id x) (allToOne M))
        (h.edgeOver_toOne_of_one hx _) (CommutativeAlgebraCoproducts.inclusion_comp_allToOne M i)) =
      (Q).map (mappingSpaceOverPostcompose (a i) (h.toOne (Edge.id x) (ρ M i))
        (h.edgeOver_toOne_of_one hx _) (inclusion_comp_ρ_self M i)))
    {θ : ∀ i, (Q).obj (mappingSpaceOver π Y x (allToOne M) : SSet.{u}) ⟶
      (Q).obj (mappingSpaceOver π (a i) x (𝟙 (FinitePointed.obj 1)) : SSet.{u})}
    (hθ : ∀ i, RestrictsTo (θ i) (homotopyHomPrecompose (homotopyEnrichmentEdge (u i)) (V X x))) :
    IsHomotopyProduct θ := by
  obtain ⟨δ, hδ, hδ'⟩ := h.exists_diagonal hπ hY
  have hB := h.actFunctor_app_over hx M
  -- Composition with `T(x, M ⟶ ⟨1⟩)`.
  let m := (Q).map (mappingSpaceOverPostcompose Y (h.toOne (Edge.id x) (allToOne M))
    (h.edgeOver_toOne_of_one hx _) (Category.id_comp _))
  have hm : RestrictsTo m _ := restrictsTo_postcompose Y _ _
  -- The section of `m`.
  obtain ⟨s₁, -, hs₁⟩ := exists_restrictsTo_map (p := π) (q := π) (x := Y) (y := x)
    (f := allToOne M) (actFunctor T M) fun e he ↦
      (congrArg (π.app _) (actEdge_id_edge T e M)).symm.trans
        (h.edgeOver_actEdge_id he (smash_obj_one_left M))
  obtain ⟨s₂, hs₂⟩ := exists_restrictsTo_precompose ((actFunctor T M).app (op ⦋0⦌) x) hδ
    (diagonal_comp_allToOne_left M)
  have hs : ((Q).map s₁ ≫ s₂) ≫ m = 𝟙 _ := by
    refine ((hs₁.comp hs₂).comp hm).unique ?_
    rw [Category.assoc, ← homotopyHomPostcompose_precompose_exchange, ← Category.assoc,
      h.homotopyHomMap_comp_postcompose_toOne, precompose_of_homMk (e₃ := Edge.id Y)
        (hδ'.trans (HomotopyCategory.homMk_id _).symm), homotopyHomPrecompose_id]
    exact RestrictsTo.id
  have : IsIso (((Q).map s₁ ≫ s₂) ≫ m) := by rw [hs]; infer_instance
  refine IsHomotopyProduct.of_comp (m := m) ?_ ((Q).map s₁ ≫ s₂)
  -- Composition with `u i` on maps `Y ⟶ x` over `ρ M i`.
  choose v hv using fun i ↦ exists_restrictsTo_precompose x (hu i) (f := 𝟙 M ≫ ρ M i)
    (h := 𝟙 _) (by rw [Category.id_comp, inclusion_comp_ρ_self])
  have hv' (i) : IsIso (v i) := by
    obtain ⟨k, hk⟩ := exists_restrictsTo_precompose x (hr i).1 (f := 𝟙 _) (h := 𝟙 M ≫ ρ M i)
      (by rw [Category.id_comp, Category.comp_id])
    have : IsIso k := isIso_of_restrictsTo_precompose (hr i)
      (by rw [Category.id_comp, Category.comp_id]) hx hk
    have hkv : k ≫ v i = 𝟙 _ := by
      refine (hk.comp (hv i)).unique ?_
      rw [precompose_of_homMk (e₃ := Edge.id _) ((hur i).trans (HomotopyCategory.homMk_id _).symm),
        homotopyHomPrecompose_id]
      exact RestrictsTo.id
    have : IsIso (k ≫ v i) := by rw [hkv]; infer_instance
    exact IsIso.of_isIso_comp_left k (v i)
  convert (isHomotopyProduct_of_isMappingSpaceProduct (hπ.2.1 M M (𝟙 M) Y _ hY hB _ _
    (h.isCocartesianLift_toOne hx)) fun i ↦ h.edgeOver_toOne_of_one hx _).comp_isIso v using 2
    with i
  obtain ⟨k, hk⟩ := exists_restrictsTo_precompose ((actFunctor T M).app (op ⦋0⦌) x) (hu i)
    (Category.comp_id _)
  refine (hm.comp (hθ i)).unique ?_
  rw [homotopyHomPostcompose_precompose_exchange]
  have h₁ := (restrictsTo_postcompose (p := π) Y (h.edgeOver_toOne_of_one hx (ρ M i))
    (f := 𝟙 M) rfl).comp (hv i)
  rw [homotopyHomPostcompose_precompose_exchange] at h₁
  rw [h₁.unique (hk.comp (restrictsTo_postcompose (a i) (h.edgeOver_toOne_of_one hx _)
    (inclusion_comp_ρ_self M i))), ← hall i]
  exact hk.comp (restrictsTo_postcompose (a i) _ _)

/-- An ∞-operad with an action of the smash product is unital. -/
theorem isInitial {z : X _⦋0⦌}
    (hz : π.app (op ⦋0⦌) z = ComposableArrows.mk₀ (FinitePointed.obj 0)) : IsInitial X z := by
  refine (isInitial_iff_isWeaklyContractible_nullary hπ.1 hπ.2.1 hz).2 fun y hy ↦ ?_
  have : IsEmpty (ULift.{u} (Fin (FinitePointed.obj.{u} 0).arity)) :=
    inferInstanceAs (IsEmpty (ULift (Fin 0)))
  exact IsHomotopyProduct.isWeaklyContractible <|
    h.isHomotopyProduct_aux hπ hz hy (a := isEmptyElim) (r := isEmptyElim) isEmptyElim
      (u := isEmptyElim) isEmptyElim isEmptyElim isEmptyElim (θ := isEmptyElim) isEmptyElim

/-- Let `Y` be an object over `M` with inert edges `r i : Y ⟶ a i`, and let `u i` be sections of
`r i` over the inclusions of the elements of `M`. For an object `x` over `⟨1⟩`, composition with the
edges `u i` identifies the space of active maps `Y ⟶ x` with the product of the spaces of maps
`a i ⟶ x` over the identity. -/
theorem isHomotopyProduct_precompose {M : FinitePointed.{u}} {Y x : X _⦋0⦌}
    (hY : π.app (op ⦋0⦌) Y = ComposableArrows.mk₀ M)
    (hx : π.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1))
    {a : ULift.{u} (Fin M.arity) → X _⦋0⦌} {r : ∀ i, Edge Y (a i)}
    (hr : ∀ i, IsCocartesianLift π (r i) (ρ M i)) {u : ∀ i, Edge (a i) Y}
    (hu : ∀ i, EdgeOver π (u i) (inclusion M i)) (hur : ∀ i, homMk (u i) ≫ homMk (r i) = 𝟙 _)
    {θ : ∀ i, (Q).obj (mappingSpaceOver π Y x (allToOne M) : SSet.{u}) ⟶
      (Q).obj (mappingSpaceOver π (a i) x (𝟙 (FinitePointed.obj 1)) : SSet.{u})}
    (hθ : ∀ i, RestrictsTo (θ i) (homotopyHomPrecompose (homotopyEnrichmentEdge (u i)) (V X x))) :
    IsHomotopyProduct θ := by
  refine h.isHomotopyProduct_aux hπ hY hx hr hu hur (fun i ↦ ?_) hθ
  -- Composition with a section of `T(x, ρ M i)` is an equivalence, and so the same holds for
  -- `T(x, ρ M i)` and for the section `T(x, ⟨1⟩ ⟶ M)`, which is also a section of `T(x, M ⟶ ⟨1⟩)`.
  obtain ⟨s, hs, hs', hs''⟩ := hπ.exists_inclusion_edge (fun z ↦ h.isInitial hπ)
    (h.isCocartesianLift_toOne hx i)
  have key {t : Edge x ((actFunctor T M).app (op ⦋0⦌) x)} (ht : EdgeOver π t (inclusion M i))
      {g : M ⟶ FinitePointed.obj 1} (hg : inclusion M i ≫ g = 𝟙 _)
      (htg : homMk t ≫ homMk (h.toOne (Edge.id x) g) = 𝟙 _) :
      (Q).map (mappingSpaceOverPostcompose (a i) t ht (Category.id_comp (inclusion M i))) ≫
        (Q).map (mappingSpaceOverPostcompose (a i) (h.toOne (Edge.id x) g)
          (h.edgeOver_toOne_of_one hx g) hg) = 𝟙 _ := by
    refine ((restrictsTo_postcompose (a i) ht _).comp (restrictsTo_postcompose _ _ hg)).unique ?_
    rw [postcompose_of_homMk (e₃ := Edge.id x) (htg.trans (HomotopyCategory.homMk_id _).symm),
      postcompose_id]
    exact RestrictsTo.id
  have hsi := (isIso_toSimplicialGeometricHomotopyCategory_map_iff _).2
    (hs'' (a i) (hr i).1.target)
  have hc := inclusion_comp_ρ_self M i
  have hρ := key hs hc hs'
  have hρi := IsIso.eq_inv_of_hom_inv_id hρ
  have hw := key (h.edgeOver_fromOne hx (inclusion M i)) hc (h.homMk_fromOne_comp_toOne x hc)
  have hw' := key (h.edgeOver_fromOne hx (inclusion M i))
    (CommutativeAlgebraCoproducts.inclusion_comp_allToOne M i)
    (h.homMk_fromOne_comp_toOne x (CommutativeAlgebraCoproducts.inclusion_comp_allToOne M i))
  have : IsIso ((Q).map (mappingSpaceOverPostcompose (a i) (h.toOne (Edge.id x) (ρ M i))
      (h.edgeOver_toOne_of_one hx _) hc)) := by rw [hρi]; infer_instance
  have hwi := IsIso.eq_inv_of_inv_hom_id hw
  have : IsIso ((Q).map (mappingSpaceOverPostcompose (a i) (h.fromOne x (inclusion M i))
      (h.edgeOver_fromOne hx (inclusion M i)) (Category.id_comp (inclusion M i)))) := by
    rw [hwi]; infer_instance
  rw [← cancel_epi ((Q).map (mappingSpaceOverPostcompose (a i) (h.fromOne x (inclusion M i))
      (h.edgeOver_fromOne hx (inclusion M i)) (Category.id_comp (inclusion M i)))), hw, hw']

end IsSmashAction

end HigherAlgebra.Operad.CommutativeAlgebraOperads
