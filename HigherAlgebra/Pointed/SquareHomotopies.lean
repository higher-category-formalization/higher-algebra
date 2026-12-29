module

public import HigherAlgebra.Pointed.ZeroSquares
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter6.PresheafToposCotensors

/-!
# Maps of squares and paths as homotopies

A map between two squares in the simplicial set of squares is the same as a homotopy
`(Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C`. A path between two null triangles is the same as a homotopy
`Δ[2] ⊗ Δ[1] ⟶ C` that is constant at the ends. We state both translations.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Limits (HasSquareMap)
open HigherAlgebra.Quasicategories (exists_edge_eq edge_app_zero edge_app_one)
open LeanFormalizations.Quasicategories (IsZero cylinderMappingFiber cylinderMappingFiberHomEquiv
  cylinderMappingFiberInclusion cylinderMappingFiberHomEquiv_uncurry
  exists_edge_of_homotopyCategory_hom)
open HigherToposTheory.PresheafToposCotensors (curry_app_vertex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

open nullTriangles

variable {C : SSet.{u}}

private theorem exists_edge_curry {K : SSet.{u}} (N : K ⊗ Δ[1] ⟶ C) :
    ∃ e : SSet.Edge (SSet.functionSpaceVertexEquiv _ C (SSet.ι₀ ≫ N))
      (SSet.functionSpaceVertexEquiv _ C (SSet.ι₁ ≫ N)),
        SSet.yonedaEquiv.symm e.edge = curry N := by
  have h := exists_edge_eq (curry N)
  rwa [curry_app_vertex, curry_app_vertex] at h

private theorem ι_uncurry {K : SSet.{u}} {x y : ((ihom K).obj C) _⦋0⦌} (e : SSet.Edge x y) :
    SSet.functionSpaceVertexEquiv _ C (SSet.ι₀ ≫ uncurry (SSet.yonedaEquiv.symm e.edge)) = x ∧
      SSet.functionSpaceVertexEquiv _ C (SSet.ι₁ ≫ uncurry (SSet.yonedaEquiv.symm e.edge)) = y := by
  have h (k) := curry_app_vertex (uncurry (SSet.yonedaEquiv.symm e.edge)) k
  simp only [curry_uncurry] at h
  exact ⟨(h _).symm.trans (edge_app_zero e), (h _).symm.trans (edge_app_one e)⟩

/-- Let `σ` and `τ` be squares with `X` at 00. There is a map from `σ` to `τ` with the values `𝟙` at
00 and `θ` at 11 exactly when there is a homotopy from `σ` to `τ` which is constant at 00 and an
edge in the class `θ` at 11. -/
theorem hasSquareMap_iff_exists_homotopy [C.Quasicategory] {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {X S Y : C _⦋0⦌} {θ : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y} :
    HasSquareMap (SSet.functionSpaceVertexEquiv _ C σ) (SSet.functionSpaceVertexEquiv _ C τ)
      (𝟙 (SSet.HomotopyCategory.mk X)) θ ↔
    ∃ (N : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (g : SSet.Edge S Y),
      SSet.ι₀ ≫ N = σ ∧ SSet.ι₁ ≫ N = τ ∧
        lift (SSet.const (squareShapeVertex 0 0)) (𝟙 _) ≫ N = SSet.const X ∧
        lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ N = SSet.yonedaEquiv.symm g.edge ∧
        SSet.HomotopyCategory.homMk g = θ := by
  constructor
  · intro h
    obtain ⟨-, -, g, -, -, -, hg⟩ := id h
    obtain ⟨e, h₀, h₁⟩ := h.exists_edge (.id X) (SSet.HomotopyCategory.homMk_id _) g hg
    have w := ι_uncurry e
    refine ⟨uncurry (SSet.yonedaEquiv.symm e.edge), g, (SSet.functionSpaceVertexEquiv _ C).injective
      w.1, (SSet.functionSpaceVertexEquiv _ C).injective w.2, ?_, ?_, hg⟩
    · rw [← comp_evalAtVertex, SSet.yonedaEquiv_symm_comp, ← yonedaEquiv_symm_id_edge, ← h₀]
      rfl
    · rw [← comp_evalAtVertex, SSet.yonedaEquiv_symm_comp, ← h₁]
      rfl
  · rintro ⟨N, g, rfl, rfl, h₀, h₁, hg⟩
    obtain ⟨e, he⟩ := exists_edge_curry N
    refine ⟨e, .id X, g, SSet.yonedaEquiv.symm.injective ?_, SSet.yonedaEquiv.symm.injective ?_,
      SSet.HomotopyCategory.homMk_id _, hg⟩
    · rw [yonedaEquiv_symm_id_edge, ← h₀]
      change SSet.yonedaEquiv.symm ((evalAtVertex (squareShapeVertex 0 0) C).app _ e.edge) = _
      rw [← SSet.yonedaEquiv_symm_comp, he, comp_evalAtVertex, uncurry_curry]
    · rw [← h₁]
      change SSet.yonedaEquiv.symm ((evalAtVertex (squareShapeVertex 1 1) C).app _ e.edge) = _
      rw [← SSet.yonedaEquiv_symm_comp, he, comp_evalAtVertex, uncurry_curry]

variable {X Y : C _⦋0⦌}

/-- A vertex of the mapping space as an arrow. -/
theorem functionSpaceVertexEquiv_arrow (d : (cylinderMappingFiber X Y) _⦋0⦌) :
    SSet.functionSpaceVertexEquiv _ C (SSet.ι₀ ≫
      (cylinderMappingFiberHomEquiv X Y (SSet.const d : (Δ[1] : SSet.{u}) ⟶ _)).val) =
        (cylinderMappingFiberInclusion X Y).app (op ⦋0⦌) d := by
  rw [cylinderMappingFiberHomEquiv_uncurry]
  refine (curry_app_vertex _ _).symm.trans ?_
  rw [curry_uncurry]
  change (SSet.const d ≫ cylinderMappingFiberInclusion X Y).app _ _ = _
  rw [SSet.const_comp]
  simp

/-- A triangle with a zero object in the middle and the long edge `d` is a null triangle. -/
theorem exists_nullTriangle {T : (Δ[2] : SSet.{u}) ⟶ C} {d : (cylinderMappingFiber X Y) _⦋0⦌}
    (hz : IsZero C (T.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)))
    (h : SSet.stdSimplex.δ 1 ≫ T = SSet.ι₀ ≫
      (cylinderMappingFiberHomEquiv X Y (SSet.const d : (Δ[1] : SSet.{u}) ⟶ _)).val) :
    ∃ t : (nullTriangles X Y) _⦋0⦌, triangle.app (op ⦋0⦌) t = SSet.functionSpaceVertexEquiv _ C T ∧
      longEdge.app (op ⦋0⦌) t = d := by
  obtain ⟨t, h₁, h₂⟩ := exists_lift (X := X) (Y := Y) (K := Δ[0])
    (SSet.const (SSet.functionSpaceVertexEquiv _ C T)) (SSet.const d)
    (by rw [SSet.const_comp, SSet.const_comp, SSet.functionSpaceVertexEquiv_pre, h,
      functionSpaceVertexEquiv_arrow]) fun v => by
        rw [SSet.const_comp, evalAtVertex_app_functionSpaceVertexEquiv]
        simpa using hz
  exact ⟨SSet.yonedaEquiv t, by rw [← SSet.yonedaEquiv_comp, h₁, SSet.yonedaEquiv_const],
    by rw [← SSet.yonedaEquiv_comp, h₂, SSet.yonedaEquiv_const]⟩

/-- If a homotopy of triangles restricts on the long edges to an edge `e` of the mapping space and
ends at the null triangle `t`, then `e` ends at the long edge of `t`. -/
theorem longEdge_eq_of_homotopy {t : (nullTriangles X Y) _⦋0⦌} {P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {d d' : (cylinderMappingFiber X Y) _⦋0⦌} {e : SSet.Edge d d'}
    (ht : triangle.app (op ⦋0⦌) t = SSet.functionSpaceVertexEquiv _ C (SSet.ι₁ ≫ P))
    (hP : SSet.stdSimplex.δ 1 ▷ Δ[1] ≫ P =
      (cylinderMappingFiberHomEquiv X Y (SSet.yonedaEquiv.symm e.edge)).val) :
    longEdge.app (op ⦋0⦌) t = d' := by
  apply (mono_iff_injective ((cylinderMappingFiberInclusion X Y).app (op ⦋0⦌))).1 inferInstance
  have h : ((pre (SSet.stdSimplex.δ (1 : Fin 3))).app C).app _ (triangle.app _ t) =
      (cylinderMappingFiberInclusion X Y).app _ (longEdge.app _ t) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, triangle_pre_δ]
    rfl
  rw [← h, ht, SSet.functionSpaceVertexEquiv_pre, ← SSet.ι₁_comp_assoc, hP,
    cylinderMappingFiberHomEquiv_uncurry]
  refine Eq.trans ?_ (ι_uncurry (e.map (cylinderMappingFiberInclusion X Y))).2
  refine congrArg (fun k => SSet.functionSpaceVertexEquiv _ C (SSet.ι₁ ≫ uncurry k)) ?_
  exact SSet.yonedaEquiv_symm_comp _ _

/-- Let `t` and `t'` be null triangles. A morphism `p` between their long edges is the path from `t`
to `t'` exactly when there is a homotopy between the triangles which restricts on the long edges to
an edge in the class `p`. -/
theorem eq_path_iff_exists_homotopy [C.Quasicategory] {T T' : (Δ[2] : SSet.{u}) ⟶ C}
    {t t' : (nullTriangles X Y) _⦋0⦌}
    (h : triangle.app (op ⦋0⦌) t = SSet.functionSpaceVertexEquiv _ C T)
    (h' : triangle.app (op ⦋0⦌) t' = SSet.functionSpaceVertexEquiv _ C T')
    {p : SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t) ⟶
      SSet.HomotopyCategory.mk (longEdge.app (op ⦋0⦌) t')} :
    p = path t t' ↔ ∃ (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C)
      (e : SSet.Edge (longEdge.app (op ⦋0⦌) t) (longEdge.app (op ⦋0⦌) t')),
        SSet.ι₀ ≫ P = T ∧ SSet.ι₁ ≫ P = T' ∧ SSet.stdSimplex.δ 1 ▷ Δ[1] ≫ P =
          (cylinderMappingFiberHomEquiv X Y (SSet.yonedaEquiv.symm e.edge)).val ∧
            SSet.HomotopyCategory.homMk e = p := by
  constructor
  · rintro rfl
    obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom
      (default : SSet.HomotopyCategory.mk t ⟶ SSet.HomotopyCategory.mk t')
    have w := ι_uncurry (e.map triangle)
    refine ⟨uncurry (SSet.yonedaEquiv.symm (e.map triangle).edge), e.map longEdge,
      (SSet.functionSpaceVertexEquiv _ C).injective (w.1.trans h),
      (SSet.functionSpaceVertexEquiv _ C).injective (w.2.trans h'), ?_, homMk_map_longEdge e⟩
    rw [cylinderMappingFiberHomEquiv_uncurry, ← uncurry_pre_app]
    refine congrArg uncurry ?_
    change SSet.yonedaEquiv.symm (triangle.app _ e.edge) ≫ _ =
      SSet.yonedaEquiv.symm (longEdge.app _ e.edge) ≫ cylinderMappingFiberInclusion X Y
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
      triangle_pre_δ, Category.assoc]
  · rintro ⟨P, e, h₀, h₁, hP, rfl⟩
    have w (k) (x : (nullTriangles X Y) _⦋0⦌) (hx : (curry P).app _ k = triangle.app _ x) :
        IsZero C ((curry P ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm 1) C).app _ k) := by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hx, ← ConcreteCategory.comp_apply,
        ← NatTrans.comp_app]
      exact isZero_middle x
    have w₀ : (curry P).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = triangle.app _ t :=
      (curry_app_vertex _ _).trans ((congrArg _ h₀).trans h.symm)
    have w₁ : (curry P).app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = triangle.app _ t' :=
      (curry_app_vertex _ _).trans ((congrArg _ h₁).trans h'.symm)
    obtain ⟨f, hf, hf'⟩ := exists_lift (X := X) (Y := Y) (curry P) (SSet.yonedaEquiv.symm e.edge)
      (by
        apply uncurry_injective
        rw [uncurry_pre_app, uncurry_curry, hP, cylinderMappingFiberHomEquiv_uncurry]
        rfl) fun v => by
          obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
          fin_cases i
          exacts [w _ t w₀, w _ t' w₁]
    have inj := (mono_iff_injective ((triangle (X := X) (Y := Y)).app (op ⦋0⦌))).1 inferInstance
    have v₀ : f.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = t :=
      inj ((ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) _).trans w₀)
    have v₁ : f.app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = t' :=
      inj ((ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) _).trans w₁)
    have hc := exists_edge_eq f
    rw [v₀, v₁] at hc
    obtain ⟨c, rfl⟩ := hc
    rw [← homMk_map_longEdge c]
    refine congrArg _ (SSet.Edge.ext (SSet.yonedaEquiv.symm.injective ?_)).symm
    rw [← hf', SSet.yonedaEquiv_symm_comp]
    rfl

end HigherAlgebra.Pointed
