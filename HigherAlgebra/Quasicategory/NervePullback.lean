module

public import HigherAlgebra.Quasicategory.MappingSpaceOver
public import HigherAlgebra.Quasicategory.HomotopyCategoryOver
public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

/-!
# Base change along the nerve of a functor

Let `p : X ⟶ N(C)` be a map of simplicial sets and `U : E ⥤ C` a functor. An object of the pullback
of `p` along `N(U)` is a pair of an object of `X` and an object of `E` over the same object of `C`.
An edge is a pair of an edge of `X` and a morphism of `E` over the same morphism of `C`. A map `F`
from the pullback to a quasicategory `D` therefore gives objects `pullbackValue F x A` and morphisms
`pullbackArrow F e g` in the homotopy category of `D`, and this file records that they are
functorial.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge nerveVertex)
open scoped Simplicial

universe u

noncomputable section

namespace HigherAlgebra.Quasicategory

variable {C E : Type u} [SmallCategory C] [SmallCategory E] {U : E ⥤ C} {X D : SSet.{u}}
  {p : X ⟶ nerve C}

/-- The object of the base change of `p` along the nerve of `U` that consists of an object `x` of
`X` and an object `A` of `E` over the same object. -/
def pullbackVertex (x : X _⦋0⦌) (A : E) (h : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (U.obj A)) :
    (pullback p (nerveMap U)) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.const x) (SSet.const (nerveVertex A)) (by
    rw [SSet.const_comp, SSet.const_comp, h]
    exact congrArg SSet.const (nerveMap_app_mk₀ U A).symm))

variable {x y z : X _⦋0⦌} {A B B' : E}

/-- The map from the point given by `pullbackVertex`. -/
theorem yonedaEquiv_symm_pullbackVertex
    (h : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (U.obj A)) :
    SSet.yonedaEquiv.symm (pullbackVertex x A h) = pullback.lift (SSet.const x)
      (SSet.const (nerveVertex A)) (by
        rw [SSet.const_comp, SSet.const_comp, h]
        exact congrArg SSet.const (nerveMap_app_mk₀ U A).symm) :=
  Equiv.symm_apply_apply _ _

/-- An edge of `X` and a morphism of `E` over the same morphism of `C` agree in the nerve of
`C`. -/
theorem EdgeOver.symm_edge_comp {e : Edge x y} {g : A ⟶ B} (h : EdgeOver p e (U.map g)) :
    SSet.yonedaEquiv.symm e.edge ≫ p = nerveEdge g ≫ nerveMap U := by
  apply SSet.yonedaEquiv.injective
  rw [nerveEdge_comp_nerveMap, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact Eq.trans h (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve C)) _).symm

/-- The edge of the base change of `p` along the nerve of `U` that consists of an edge `e` of `X`
and a morphism `g` of `E` over the same morphism. -/
def pullbackEdge (e : Edge x y) (g : A ⟶ B) (h : EdgeOver p e (U.map g)) :
    Edge (pullbackVertex x A h.source) (pullbackVertex y B h.target) :=
  Edge.mk (SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm e.edge) (nerveEdge g)
    h.symm_edge_comp))
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (pullback.hom_ext
        (by
          rw [Category.assoc, pullback.lift_fst, pullback.lift_fst,
            stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_zero])
        (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, δ_one_nerveEdge]))))
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (pullback.hom_ext
        (by
          rw [Category.assoc, pullback.lift_fst, pullback.lift_fst,
            stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero])
        (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, δ_zero_nerveEdge]))))

/-- The map from the interval given by `pullbackEdge`. -/
theorem yonedaEquiv_symm_pullbackEdge (e : Edge x y) (g : A ⟶ B) (h : EdgeOver p e (U.map g)) :
    SSet.yonedaEquiv.symm (pullbackEdge e g h).edge =
      pullback.lift (SSet.yonedaEquiv.symm e.edge) (nerveEdge g) h.symm_edge_comp :=
  Equiv.symm_apply_apply _ _

/-- The edge given by two degenerate edges is degenerate. -/
theorem pullbackEdge_id (h : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (U.obj A))
    (h' : EdgeOver p (Edge.id x) (U.map (𝟙 A))) :
    pullbackEdge (Edge.id x) (𝟙 A) h' = Edge.id (pullbackVertex x A h) := by
  refine Edge.ext (SSet.yonedaEquiv.symm.injective ?_)
  rw [yonedaEquiv_symm_pullbackEdge, Edge.id_edge (pullbackVertex x A h),
    ← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_pullbackVertex]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Edge.id_edge,
      ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← SSet.yonedaEquiv_symm_zero,
      stdSimplex.σ_comp_yonedaEquiv_symm]
    exact congrArg SSet.yonedaEquiv.symm (nerve.σ₀_mk₀_eq A).symm

/-- Compatible triangles of `X` and of `E` give a triangle of the base change. -/
theorem nonempty_compStruct_pullbackEdge {e : Edge x y} {e' : Edge y z} {e'' : Edge x z}
    (τ : Edge.CompStruct e e' e'') {g : A ⟶ B} {g' : B ⟶ B'} {g'' : A ⟶ B'} (w : g ≫ g' = g'')
    (h : EdgeOver p e (U.map g)) (h' : EdgeOver p e' (U.map g'))
    (h'' : EdgeOver p e'' (U.map g'')) :
    Nonempty (Edge.CompStruct (pullbackEdge e g h) (pullbackEdge e' g' h')
      (pullbackEdge e'' g'' h'')) := by
  obtain ⟨t, h₀, h₁, h₂, ht⟩ : ∃ t : (nerve E) _⦋2⦌,
      (nerve E).δ 0 t = ComposableArrows.mk₁ g' ∧ (nerve E).δ 1 t = ComposableArrows.mk₁ g'' ∧
      (nerve E).δ 2 t = ComposableArrows.mk₁ g ∧
      p.app (op ⦋2⦌) τ.simplex = (nerveMap U).app (op ⦋2⦌) t :=
    ⟨ComposableArrows.mk₂ g g', nerve.δ₀_mk₂_eq g g', w ▸ nerve.δ₁_mk₂_eq g g',
      nerve.δ₂_mk₂_eq g g', (h.app_simplex h' τ).trans
        (ComposableArrows.ext₂ rfl rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm
          ((Category.id_comp _).trans (Category.comp_id _)).symm)⟩
  have hτ : SSet.yonedaEquiv.symm τ.simplex ≫ p = SSet.yonedaEquiv.symm t ≫ nerveMap U := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, ht]
  have key (i : Fin 3) {a b : X _⦋0⦌} {A' A'' : E} (d : Edge a b) (k : A' ⟶ A'')
      (hd : EdgeOver p d (U.map k)) (h₁ : X.δ i τ.simplex = d.edge)
      (h₂ : (nerve E).δ i t = ComposableArrows.mk₁ k) :
      (pullback p (nerveMap U)).δ i (SSet.yonedaEquiv (pullback.lift _ _ hτ)) =
        (pullbackEdge d k hd).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    refine congrArg SSet.yonedaEquiv (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst,
        stdSimplex.δ_comp_yonedaEquiv_symm, h₁]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd,
        stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg SSet.yonedaEquiv.symm h₂
  exact ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (pullback.lift _ _ hτ))
    (key 2 e g h τ.d₂ h₂) (key 0 e' g' h' τ.d₀ h₀) (key 1 e'' g'' h'' τ.d₁ h₁)⟩

/-- An edge of the base change with coCartesian image in `X` is coCartesian over the nerve
of `E`. -/
theorem isCocartesianEdge_pullbackEdge {e : Edge x y} {g : A ⟶ B} (h : EdgeOver p e (U.map g))
    (he : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)) :
    IsCocartesianEdge (pullback.snd p (nerveMap U))
      (SSet.yonedaEquiv.symm (pullbackEdge e g h).edge) := by
  rw [yonedaEquiv_symm_pullbackEdge]
  exact HigherToposTheory.isCocartesianEdge_of_isPullback
    (IsPullback.of_hasPullback p (nerveMap U)) _ (by rwa [pullback.lift_fst])

/-! ### Values of a map -/

variable (F : pullback p (nerveMap U) ⟶ D)

/-- The value of `F` at the object given by `x` and `A`, as an object of the homotopy category. -/
def pullbackValue (x : X _⦋0⦌) (A : E) (h : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (U.obj A)) :
    D.HomotopyCategory :=
  HomotopyCategory.mk (F.app _ (pullbackVertex x A h))

/-- The value of `F` at the edge given by `e` and `g`, as a morphism of the homotopy category. -/
def pullbackArrow (e : Edge x y) (g : A ⟶ B) (h : EdgeOver p e (U.map g)) :
    pullbackValue F x A h.source ⟶ pullbackValue F y B h.target :=
  HomotopyCategory.homMk ((pullbackEdge e g h).map F)

/-- The value of `F` at a degenerate edge is an identity. -/
theorem pullbackArrow_id (h : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (U.obj A))
    (h' : EdgeOver p (Edge.id x) (U.map (𝟙 A))) :
    pullbackArrow F (Edge.id x) (𝟙 A) h' = 𝟙 (pullbackValue F x A h) := by
  refine Eq.trans ?_ (HomotopyCategory.homMk_id _)
  exact congrArg HomotopyCategory.homMk ((congrArg (Edge.map · F) (pullbackEdge_id h h')).trans
    (Edge.map_id _ F))

/-- The values of `F` at the edges of a compatible pair of triangles compose. -/
theorem pullbackArrow_comp {e : Edge x y} {e' : Edge y z} {e'' : Edge x z}
    (τ : Edge.CompStruct e e' e'') {g : A ⟶ B} {g' : B ⟶ B'} {g'' : A ⟶ B'} (w : g ≫ g' = g'')
    (h : EdgeOver p e (U.map g)) (h' : EdgeOver p e' (U.map g'))
    (h'' : EdgeOver p e'' (U.map g'')) :
    pullbackArrow F e g h ≫ pullbackArrow F e' g' h' = pullbackArrow F e'' g'' h'' := by
  obtain ⟨σ⟩ := nonempty_compStruct_pullbackEdge τ w h h' h''
  exact HomotopyCategory.homMk_comp_homMk (σ.map F)

/-- The value of `F` at a coCartesian edge over an isomorphism is an isomorphism. -/
theorem isIso_pullbackArrow [X.Quasicategory] {e : Edge x y} {g : A ⟶ B} [IsIso g]
    (h : EdgeOver p e (U.map g)) (he : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)) :
    IsIso (pullbackArrow F e g h) := by
  have hc := IsCocartesianLift.isStronglyCocartesian_homMk (p := p) (e := e) ⟨h, he⟩
  have hi : IsIso (HomotopyCategory.homMk e) :=
    Functor.IsStronglyCocartesian.isIso_of_base_isIso (homotopyCategoryToBase p) (U.map g) _
  obtain ⟨I⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct e).1 hi
  obtain ⟨k, hk⟩ := exists_edgeOver (p := p) I.inv h.target h.source
  have hk' : k = U.map (inv g) := by
    rw [Functor.map_inv]
    exact IsIso.eq_inv_of_hom_inv_id ((h.comp I.homInvId hk).unique (EdgeOver.id h.source))
  subst hk'
  refine ⟨pullbackArrow F I.inv (inv g) hk, ?_, ?_⟩
  · exact (pullbackArrow_comp F I.homInvId (IsIso.hom_inv_id g) h hk
      (by rw [U.map_id]; exact EdgeOver.id h.source)).trans (pullbackArrow_id F _ _)
  · exact (pullbackArrow_comp F I.invHomId (IsIso.inv_hom_id g) hk h
      (by rw [U.map_id]; exact EdgeOver.id h.target)).trans (pullbackArrow_id F _ _)

end HigherAlgebra.Quasicategory
