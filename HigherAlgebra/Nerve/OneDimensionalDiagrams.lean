module

public import HigherAlgebra.Nerve.DiagramArrows
public import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
import HigherToposTheory.Chapter1.ReedyStage.Words
import HigherToposTheory.Chapter6.SpacesSliceBoundaryTest
-- The map of `simplicialHomotopyOfCylinder` has no public description, so its definition is
-- unfolded.
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Transformations of diagrams of dimension one

Let `K` be a simplicial set of dimension at most one, and let `F` and `G` be maps from `K` to a
quasicategory `C`. A transformation from `F` to `G` is determined up to choices by its components at
the vertices. Such components come from a transformation if there is a square over every edge of `K`
(`exists_homotopy_of_hasDimensionLE_one`).

For the proof we consider the simplicial set of all pairs of a simplex `t` of `K` and a
transformation on `t` with the given components. A section of its projection to `K` is the
transformation that we want. The projection has the lifting property for the boundaries of the
simplices of dimension 0 and 1, and for `K` no other simplices are needed.

The nerve of a category has dimension at most one if there are no two composable arrows between
different objects and if parallel arrows are equal (`hasDimensionLE_one_nerve`). For diagrams on
such a nerve, every natural transformation of the functors to the homotopy category comes from a
transformation of the diagrams (`exists_homotopyCategoryFunctorMap_eq`).
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

section OneDimensional

variable {K C : SSet.{u}} (F G : K ⟶ C) (b : K _⦋0⦌ → ((Δ[1] : SSet.{u}) ⟶ C))

/-- The map `w` is a transformation from `t ≫ F` to `t ≫ G` with the components `b`. -/
private structure IsPartial {A : SSet.{u}} (t : A ⟶ K) (w : A ⊗ Δ[1] ⟶ C) : Prop where
  source : SSet.ι₀ ≫ w = t ≫ F
  target : SSet.ι₁ ≫ w = t ≫ G
  component (v : A _⦋0⦌) : lift (SSet.const v) (𝟙 _) ≫ w = b (t.app _ v)

variable {F G b}

/-- The map that belongs to a vertex sends the point to this vertex. -/
private theorem yonedaEquiv_symm_app_vertex (v : K _⦋0⦌) :
    (SSet.yonedaEquiv.symm v).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = v :=
  (congrArg _ (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))).trans
    (SSet.yonedaEquiv_symm_app_id v)

/-- Partial transformations can be restricted. -/
private theorem IsPartial.comp {A A' : SSet.{u}} {t : A ⟶ K} {w : A ⊗ Δ[1] ⟶ C}
    (h : IsPartial F G b t w) (θ : A' ⟶ A) : IsPartial F G b (θ ≫ t) (θ ▷ Δ[1] ≫ w) where
  source := by rw [SSet.ι₀_comp_assoc, h.source, Category.assoc]
  target := by rw [SSet.ι₁_comp_assoc, h.target, Category.assoc]
  component v := by
    rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
    exact h.component _

variable (F G b)

/-- The simplicial set of the pairs of a simplex of `K` and a transformation on it with the
components `b`. -/
private def partials : SSet.{u} where
  obj n := {x : (Δ[n.unop.len] ⟶ K) × (Δ[n.unop.len] ⊗ Δ[1] ⟶ C) // IsPartial F G b x.1 x.2}
  map θ := ↾fun x ↦ ⟨(SSet.stdSimplex.map θ.unop ≫ x.1.1,
    SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ x.1.2), x.2.comp _⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg (· ≫ x.1.1) (SSet.stdSimplex.map_id _)).trans (Category.id_comp _)
    · refine (congrArg (· ▷ Δ[1] ≫ x.1.2) (SSet.stdSimplex.map_id _)).trans ?_
      exact (congrArg (· ≫ x.1.2) (id_whiskerRight _ _)).trans (Category.id_comp _)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg (· ≫ x.1.1) (SSet.stdSimplex.map_comp _ _)).trans (Category.assoc _ _ _)
    · refine (congrArg (· ▷ Δ[1] ≫ x.1.2) (SSet.stdSimplex.map_comp _ _)).trans ?_
      exact (congrArg (· ≫ x.1.2) (comp_whiskerRight _ _ _)).trans (Category.assoc _ _ _)

/-- The projection to the simplices of `K`. -/
private def partialsProj : partials F G b ⟶ K where
  app _ := ↾fun x ↦ SSet.yonedaEquiv x.1.1
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x ↦
    (SSet.yonedaEquiv_naturality θ.unop x.1.1).symm

variable {F G b}

/-- A simplex of `partials` as a map. -/
private def partialsMk {n : ℕ} {t : Δ[n] ⟶ K} {w : Δ[n] ⊗ Δ[1] ⟶ C} (h : IsPartial F G b t w) :
    Δ[n] ⟶ partials F G b :=
  SSet.yonedaEquiv.symm ⟨(t, w), h⟩

/-- The projection of `partialsMk`. -/
private theorem partialsMk_proj {n : ℕ} {t : Δ[n] ⟶ K} {w : Δ[n] ⊗ Δ[1] ⟶ C}
    (h : IsPartial F G b t w) : partialsMk h ≫ partialsProj F G b = t :=
  (SSet.yonedaEquiv_symm_comp _ _).trans (Equiv.symm_apply_apply _ _)

/-- Over a vertex there is only one partial transformation. -/
private theorem vertex_unique {f g : Δ[0] ⟶ partials F G b}
    (h : f ≫ partialsProj F G b = g ≫ partialsProj F G b) : f = g := by
  obtain ⟨⟨⟨t, w⟩, hx⟩, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
  obtain ⟨⟨⟨t', w'⟩, hx'⟩, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
  obtain rfl : t = t' := (partialsMk_proj hx).symm.trans (h.trans (partialsMk_proj hx'))
  have key {w : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hw : IsPartial F G b t w) :
      w = snd _ _ ≫ b (t.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
    rw [← hw.component, ← Category.assoc]
    refine (Category.id_comp w).symm.trans (congrArg (· ≫ w) ?_)
    exact CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp)
  obtain rfl : w = w' := (key hx).trans (key hx').symm
  rfl

/-- The lifting property of the projection in the dimensions 0 and 1. -/
private theorem hasLiftingProperty_partialsProj
    (h₀ : ∀ v, (b v).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = F.app _ v)
    (h₁ : ∀ v, (b v).app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = G.app _ v)
    (hb : ∀ e : (Δ[1] : SSet.{u}) ⟶ K, ∃ w, IsPartial F G b e w) (m : ℕ) (hm : m ≤ 1) :
    HasLiftingProperty (SSet.boundary.{u} m).ι (partialsProj F G b) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain _ | _ | m := m
  · have hg : IsPartial F G b g (snd _ _ ≫ b (g.app _ (SSet.stdSimplex.obj₀Equiv.symm 0))) := by
      have hv (v : (Δ[0] : SSet.{u}) _⦋0⦌) : SSet.stdSimplex.obj₀Equiv.symm 0 = v :=
        SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      have hc (Z : K ⟶ C) : g ≫ Z = SSet.const (Z.app _ (g.app _
          (SSet.stdSimplex.obj₀Equiv.symm 0))) := by
        obtain ⟨k, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
        rw [yonedaEquiv_symm_app_vertex, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      refine ⟨?_, ?_, fun v ↦ ?_⟩
      · rw [hc, ← h₀, ← SSet.const_comp]
        rfl
      · rw [hc, ← h₁, ← SSet.const_comp]
        rfl
      · rw [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp, hv]
    exact ⟨⟨⟨partialsMk hg, SSet.boundary.hom_ext₀, partialsMk_proj hg⟩⟩⟩
  · obtain ⟨w, hw⟩ := hb g
    refine ⟨⟨⟨partialsMk hw, SSet.boundary.hom_ext fun i ↦ vertex_unique ?_, partialsMk_proj hw⟩⟩⟩
    rw [Category.assoc, Category.assoc, Category.assoc, partialsMk_proj, sq.w]
  · omega

/-- Two maps are equal if they agree on all simplices. -/
private theorem hom_ext_simplices {f g : K ⟶ C} (h : ∀ (n : ℕ) (t : Δ[n] ⟶ K), t ≫ f = t ≫ g) :
    f = g := by
  ext ⟨⟨n⟩⟩ x
  have := congrArg SSet.yonedaEquiv (h n (SSet.yonedaEquiv.symm x))
  rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this

/-- Let `K` have dimension at most one, and let an arrow `b v` be given for every vertex `v`. If for
every edge of `K` there is a square with the sides given by `F`, `G` and `b`, then there is a
transformation from `F` to `G` with the components `b`. -/
theorem exists_homotopy_of_hasDimensionLE_one [K.HasDimensionLE 1]
    (hb : ∀ e : (Δ[1] : SSet.{u}) ⟶ K, ∃ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      SSet.ι₀ ≫ w = e ≫ F ∧ SSet.ι₁ ≫ w = e ≫ G ∧
      ∀ v, lift (SSet.const v) (𝟙 _) ≫ w = b (e.app _ v)) :
    ∃ α : SSet.Homotopy F G, ∀ v, lift (SSet.const v) (𝟙 _) ≫ α.h = b v := by
  have ends (v : K _⦋0⦌) : (b v).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = F.app _ v ∧
      (b v).app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = G.app _ v := by
    obtain ⟨w, hF, hG, hw⟩ := hb (SSet.const v)
    let p : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
    have hp : (SSet.const v : (Δ[1] : SSet.{u}) ⟶ K).app _ p = v :=
      (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ ↦ K.map θ.op v) (Subsingleton.elim _ (𝟙 _))).trans
        (ConcreteCategory.congr_hom (K.map_id _) v)
    have h := hw p
    rw [hp] at h
    rw [← h]
    exact ⟨(ConcreteCategory.congr_hom (congr_app hF (op ⦋0⦌)) p).trans (congrArg (F.app _) hp),
      (ConcreteCategory.congr_hom (congr_app hG (op ⦋0⦌)) p).trans (congrArg (G.app _) hp)⟩
  have hl := SpacesSliceMapping.hasLiftingProperty_of_boundary_of_dimension (partialsProj F G b) 1
    (SSet.Subcomplex.ι (⊥ : K.Subcomplex)) 2 le_rfl
    (hasLiftingProperty_partialsProj (fun v ↦ (ends v).1) (fun v ↦ (ends v).2) fun e ↦
      (hb e).imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2⟩)
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to _) (SSet.Subcomplex.ι (⊥ : K.Subcomplex))
      (partialsProj F G b) (𝟙 K) := ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  let s := sq.lift
  have hs (n : ℕ) (x : K _⦋n⦌) : SSet.yonedaEquiv (s.app _ x).1.1 = x :=
    ConcreteCategory.congr_hom (congr_app sq.fac_right (op ⦋n⦌)) x
  have hw {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : K.obj n) (z : (Δ[1] : SSet.{u}).obj m) :
      (s.app m (K.map θ x)).1.2.app m (SSet.stdSimplex.objEquiv.symm (𝟙 _), z) =
        (s.app n x).1.2.app m (SSet.stdSimplex.objEquiv.symm θ.unop, z) := by
    refine (congrArg (fun y : (partials F G b).obj m ↦
      y.1.2.app m (SSet.stdSimplex.objEquiv.symm (𝟙 _), z))
        (ConcreteCategory.congr_hom (s.naturality θ) x)).trans ?_
    refine congrArg (fun y ↦ (s.app n x).1.2.app m (y, z)) ?_
    exact congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp θ.unop)
  let H : K ⊗ Δ[1] ⟶ C :=
    { app n := ↾fun x ↦ (s.app n x.1).1.2.app n (SSet.stdSimplex.objEquiv.symm (𝟙 _), x.2)
      naturality n m θ := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ (hw θ x.1 _).trans ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply (s.app n x.1).1.2 θ
          (show (Δ[n.unop.len] ⊗ Δ[1] : SSet.{u}).obj n from
            (SSet.stdSimplex.objEquiv.symm (𝟙 _), x.2)))
        exact congrArg (fun y ↦ (s.app n x.1).1.2.app m
          (SSet.stdSimplex.objEquiv.symm y, (Δ[1] : SSet.{u}).map θ x.2))
            (Category.comp_id θ.unop).symm }
  have hH (n : ℕ) (t : Δ[n] ⟶ K) : t ▷ Δ[1] ≫ H = (s.app _ (SSet.yonedaEquiv t)).1.2 := by
    ext m ⟨y, z⟩
    obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective y
    refine Eq.trans ?_ (hw φ.op (SSet.yonedaEquiv t) z)
    refine congrArg (fun x ↦ (s.app m x).1.2.app m (SSet.stdSimplex.objEquiv.symm (𝟙 _), z)) ?_
    obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective t
    rw [Equiv.apply_symm_apply]
    exact SSet.yonedaEquiv_symm_app_objEquiv_symm _ _
  have hP (n : ℕ) (t : Δ[n] ⟶ K) : IsPartial F G b t (t ▷ Δ[1] ≫ H) := by
    have h := (s.app _ (SSet.yonedaEquiv t)).2
    rwa [← hH, SSet.yonedaEquiv.injective (hs n (SSet.yonedaEquiv t))] at h
  refine ⟨simplicialHomotopyOfCylinder H (hom_ext_simplices fun n t ↦ ?_)
    (hom_ext_simplices fun n t ↦ ?_), fun v ↦ ?_⟩
  · rw [← (hP n t).source, SSet.ι₀_comp_assoc]
  · rw [← (hP n t).target, SSet.ι₁_comp_assoc]
  · have h := (hP 0 (SSet.yonedaEquiv.symm v)).component (SSet.stdSimplex.obj₀Equiv.symm 0)
    rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp] at h
    rwa [yonedaEquiv_symm_app_vertex] at h

end OneDimensional

variable {T : Type u} [SmallCategory T] {C : SSet.{u}} [C.Quasicategory]

/-- If one of two composable arrows of `T` always has equal ends, and parallel arrows of `T` are
equal, then the nerve of `T` has dimension at most one. -/
theorem hasDimensionLE_one_nerve [Quiver.IsThin T]
    (hT : ∀ {x y z : T}, (x ⟶ y) → (y ⟶ z) → x = y ∨ y = z) : (nerve T).HasDimensionLE 1 where
  degenerate_eq_top n hn := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine Set.eq_univ_of_forall fun s ↦ ?_
    change ComposableArrows T (n + 2) at s
    have h₀ : s.obj (Fin.castSucc 0) ⟶ s.obj (Fin.succ 0) :=
      s.map (homOfLE (Fin.castSucc_le_succ 0))
    have h₁ : s.obj (Fin.succ 0) ⟶ s.obj (Fin.succ 1) :=
      s.map (homOfLE (Fin.castSucc_le_succ (1 : Fin (n + 2))))
    rcases hT h₀ h₁ with h | h
    · exact ReedyStage.nerve_degenerate_of_consecutive_eqToHom s 0 h (Subsingleton.elim _ _)
    · exact ReedyStage.nerve_degenerate_of_consecutive_eqToHom s 1 h (Subsingleton.elim _ _)

/-- If the nerve of `T` has dimension at most one, then every natural transformation of the functors
to the homotopy category comes from a transformation of the diagrams. -/
theorem exists_homotopyCategoryFunctorMap_eq [(nerve T).HasDimensionLE 1] {F G : nerve T ⟶ C}
    (c : homotopyCategoryFunctor F ⟶ homotopyCategoryFunctor G) :
    ∃ α : SSet.Homotopy F G, homotopyCategoryFunctorMap α = c := by
  choose b hb using fun v : (nerve T) _⦋0⦌ ↦ exists_arrow_represents (c.app (nerveEquiv v))
  obtain ⟨α, hα⟩ := exists_homotopy_of_hasDimensionLE_one (F := F) (G := G) fun e ↦ by
    obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective s
    have hv (i : Fin 2) : (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge).app _
        (SSet.stdSimplex.obj₀Equiv.symm i) = nerveEquiv.symm ((nerve.edgeMk f).edge.obj i) :=
      ComposableArrows.ext₀ rfl
    obtain ⟨A, ht, hr, hl, hb'⟩ := (represents_symm_mk₁_comp F f).exists_square
      (hb (nerveEquiv.symm y)) (hb (nerveEquiv.symm x)) (represents_symm_mk₁_comp G f)
      (c.naturality f)
    refine ⟨A, ht, hb', fun v ↦ ?_⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
    refine Eq.trans ?_ (congrArg b (hv i)).symm
    fin_cases i
    · exact hl
    · exact hr
  refine ⟨α, NatTrans.ext (funext fun x ↦ ?_)⟩
  refine IsComponent.app_eq ?_
  have h : Represents (lift (SSet.const (nerveEquiv.symm x)) (𝟙 _) ≫ α.h) (c.app x) := by
    exact (hα (nerveEquiv.symm x)).symm ▸ hb (nerveEquiv.symm x)
  exact h

end HigherAlgebra.Nerve
