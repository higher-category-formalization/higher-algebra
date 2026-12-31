module

public import HigherToposTheory.Chapter5.PresheafSlices
public import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherAlgebra.Limits.PullbackCancellation
import HigherToposTheory.Chapter5.PresheafOvercategoryEquivalence
import HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent
import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SaturatedPushoutSquares
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Pushout squares in slices

Let `C` be a quasicategory and `y` an object of `C`. We compare morphisms and pushout squares of
the slice `C_{/y}` with those of `C`.

* `exists_edge_of_comp_eq`: a triangle of `C` lifts along a right fibration, if two of its sides are
  lifted. The third side is lifted on the nose.
* `IsPushoutSquare.exists_hom`: a pushout square is a weak pushout in the homotopy category.
* `IsPushoutSquare.nonempty_iso`: two pushout squares with the same sides have isomorphic last
  vertices.
* `exists_isPushoutSquare`: pushouts with prescribed sides.
* `exists_isPushoutSquare_slice`: pushouts in the slice, with prescribed sides. Their images in `C`
  are pushouts.
* `IsPushoutSquare.exists_lift`: a pushout square of `C` whose last vertex lies over `y` lifts to
  the slice.
* `isInitial_slice`: an object of the slice is initial if its image in `C` is initial.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.Limits (exists_isSquareWithSides)
open HigherToposTheory.LocalMorphismClasses (horn20_base_edges)
open HigherToposTheory.SliceClassification (sliceOver sliceProj structEdge)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open LeanFormalizations.Quasicategories (IsInitial exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial CategoryTheory.Prod

universe u w

namespace HigherAlgebra.BrownRepresentability

/-! ### Lifting triangles along right fibrations -/

section RightFibrations

variable {E X : SSet.{w}} [X.Quasicategory] {p : E ⟶ X} {a c q : E _⦋0⦌}

/-- Let `p` be a right fibration and let `α : a ⟶ q` and `κ : c ⟶ q` be edges of `E`. If `l` is an
edge from `p a` to `p c` with `l ≫ p κ = p α` in the homotopy category, then `l` is the image of an
edge `β : a ⟶ c` with `β ≫ κ = α` in the homotopy category. -/
theorem exists_edge_of_comp_eq (hp : IsRightFibration p) (α : Edge a q) (κ : Edge c q)
    (l : Edge (p.app (op ⦋0⦌) a) (p.app (op ⦋0⦌) c))
    (h : homMk l ≫ homMk (κ.map p) = homMk (α.map p)) :
    ∃ β : Edge a c, β.map p = l ∧ homMk β ≫ homMk κ = homMk α := by
  obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq h
  have hκ : IsCartesianEdge p (SSet.yonedaEquiv.symm κ.edge) :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hp).2 _
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := hκ.exists_triangle (SSet.yonedaEquiv.symm α.edge)
    (by rw [Edge.δ_zero_yonedaEquiv_symm, Edge.δ_zero_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm cs.simplex)
    (by rw [Edge.CompStruct.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]; rfl)
    (by rw [Edge.CompStruct.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]; rfl)
  have h₀ : E.δ 0 (SSet.yonedaEquiv σ) = κ.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hσ₀, Equiv.apply_symm_apply]
  have h₁ : E.δ 1 (SSet.yonedaEquiv σ) = α.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hσ₁, Equiv.apply_symm_apply]
  let β : Edge a c := Edge.mk (E.δ 2 (SSet.yonedaEquiv σ))
    (by
      rw [← α.src_eq, ← h₁]
      exact (SSet.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) (by decide) (yonedaEquiv σ)))
    (by
      rw [← κ.src_eq, ← h₀]
      exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) (yonedaEquiv σ)))
  refine ⟨β, Edge.ext ?_, HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (SSet.yonedaEquiv σ) rfl h₀ h₁)⟩
  change p.app (op ⦋1⦌) (E.δ 2 (SSet.yonedaEquiv σ)) = l.edge
  rw [SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, hσ, Equiv.apply_symm_apply, cs.d₂]

/-- The version of `exists_edge_of_comp_eq` for morphisms of the homotopy category. -/
theorem exists_hom_of_comp_eq [E.Quasicategory] (hp : IsRightFibration p) (α : mk a ⟶ mk q)
    (κ : mk c ⟶ mk q) (l : mk (p.app (op ⦋0⦌) a) ⟶ mk (p.app (op ⦋0⦌) c))
    (h : l ≫ (mapHomotopyCategory p).map κ = (mapHomotopyCategory p).map α) :
    ∃ β : mk a ⟶ mk c, (mapHomotopyCategory p).map β = l ∧ β ≫ κ = α := by
  obtain ⟨α, rfl⟩ : ∃ e : Edge a q, homMk e = α := exists_edge_of_homotopyCategory_hom α
  obtain ⟨κ, rfl⟩ : ∃ e : Edge c q, homMk e = κ := exists_edge_of_homotopyCategory_hom κ
  obtain ⟨l, rfl⟩ : ∃ e : Edge (p.app (op ⦋0⦌) a) (p.app (op ⦋0⦌) c), homMk e = l :=
    exists_edge_of_homotopyCategory_hom l
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h
  obtain ⟨β, hβ, hβ'⟩ := exists_edge_of_comp_eq hp α κ l h
  exact ⟨homMk β, by rw [mapHomotopyCategory_map_homMk, hβ], hβ'⟩

end RightFibrations

/-! ### Pushout squares and the homotopy category -/

section Pushouts

variable {C : SSet.{w}} [C.Quasicategory]

/-- A pushout square is a weak pushout in the homotopy category. -/
theorem _root_.HigherToposTheory.IsPushoutSquare.exists_hom {s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C}
    (hs : IsPushoutSquare s) {x a b c z : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c}
    {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc) (f : mk a ⟶ mk z) (g : mk b ⟶ mk z)
    (hfg : homMk xa ≫ f = homMk xb ≫ g) :
    ∃ k : mk c ⟶ mk z, homMk ac ≫ k = f ∧ homMk bc ≫ k = g := by
  obtain ⟨f, rfl⟩ : ∃ e : Edge a z, homMk e = f := exists_edge_of_homotopyCategory_hom f
  obtain ⟨g, rfl⟩ : ∃ e : Edge b z, homMk e = g := exists_edge_of_homotopyCategory_hom g
  obtain ⟨t, ht⟩ := SliceClassification.exists_square_of_comp_eq xa xb f g hfg
  obtain ⟨k, hk₁, hk₂, -⟩ :=
    SaturatedPushoutSquares.exists_comparison_of_isPushoutSquare hs h ht
  exact ⟨homMk k, hk₁, hk₂⟩

/-- Two pushout squares with the same first sides have isomorphic last vertices. -/
theorem _root_.HigherToposTheory.IsPushoutSquare.nonempty_iso
    {s s' : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C} (hs : IsPushoutSquare s) (hs' : IsPushoutSquare s')
    {x a b c c' : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {ac' : Edge a c'} {bc' : Edge b c'} (h : IsSquareWithSides s xa xb ac bc)
    (h' : IsSquareWithSides s' xa xb ac' bc') : Nonempty (mk c ≅ mk c') := by
  have key {t : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C} {c : C _⦋0⦌} {ac : Edge a c} {bc : Edge b c}
      (h : IsSquareWithSides t xa xb ac bc) :
      colimitConeApex (horn20RightConeIsoSquare.hom ≫ t) = c ∧
        simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ t =
          horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm xa.edge) (SSet.yonedaEquiv.symm xb.edge)
            (by rw [Edge.δ_one_yonedaEquiv_symm, Edge.δ_one_yonedaEquiv_symm]) := by
    constructor
    · change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ horn20RightConeIsoSquare.hom ≫ t) = c
      have hi : simplicialJoinInr (Λ[2, 0] : SSet.{w}) Δ[0] ≫ horn20RightConeIsoSquare.hom =
          SSet.const (squareShapeVertex 1 1) :=
        SaturatedPushoutSquares.inr_horn20RightConeIsoSquare
      rw [← Category.assoc, hi, SSet.const_comp, SSet.yonedaEquiv_const, h.corners.2.2.2]
    · apply horn₂₀.isPushout.hom_ext
      · rw [IsPushout.inl_desc, h.left, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ t) ((Category.assoc _ _ _).trans horn20_base_edges.1)
      · rw [IsPushout.inr_desc, h.top, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ t) ((Category.assoc _ _ _).trans horn20_base_edges.2)
  have := nonempty_iso_colimitConeApex hs hs' ((key h).2.trans (key h').2.symm)
  have e {z z' : C _⦋0⦌} (hz : z = c) (hz' : z' = c') (i : mk z ≅ mk z') :
      Nonempty (mk c ≅ mk c') := by
    subst hz hz'
    exact ⟨i⟩
  exact e (key h).1 (key h').1 this.some

omit [C.Quasicategory] in
/-- Two edges with the same source are the first sides of a pushout square. -/
theorem exists_isPushoutSquare (hC : AdmitsSmallColimits.{u} C) {x a b : C _⦋0⦌} (xa : Edge x a)
    (xb : Edge x b) : ∃ (s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C) (c : C _⦋0⦌) (ac : Edge a c)
      (bc : Edge b c), IsPushoutSquare s ∧ IsSquareWithSides s xa xb ac bc := by
  have : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{w}) :=
    GiraudDisjointness.small_horn20
  obtain ⟨s, hs, h₁, h₂⟩ := SaturatedPushoutSquares.exists_isPushoutSquare (fun d ↦ hC d)
    (SSet.yonedaEquiv.symm xa.edge) (SSet.yonedaEquiv.symm xb.edge)
    (by rw [Edge.δ_one_yonedaEquiv_symm, Edge.δ_one_yonedaEquiv_symm])
  obtain ⟨xa', xb', ac, bc, h⟩ := exists_isSquareWithSides s
  have h₁' : xa.edge = xa'.edge := SSet.yonedaEquiv.symm.injective (h₁.symm.trans h.left.symm)
  have h₂' : xb.edge = xb'.edge := SSet.yonedaEquiv.symm.injective (h₂.symm.trans h.top.symm)
  obtain rfl := (xa'.src_eq.symm.trans (congrArg _ h₁'.symm)).trans xa.src_eq
  obtain rfl := (xa'.tgt_eq.symm.trans (congrArg _ h₁'.symm)).trans xa.tgt_eq
  obtain rfl := (xb'.tgt_eq.symm.trans (congrArg _ h₂'.symm)).trans xb.tgt_eq
  exact ⟨s, _, ac, bc, hs, h₁.symm, h₂.symm, h.bottom, h.right⟩

end Pushouts

/-! ### Slices -/

section Slices

variable {C : SSet.{w}} [C.Quasicategory] {y : C _⦋0⦌}

omit [C.Quasicategory] in
/-- Every edge to `y` is the structure map of a vertex of the slice. -/
theorem exists_structEdge_eq {x : C _⦋0⦌} (f : Edge x y) :
    ∃ (v : (sliceOver y) _⦋0⦌) (h : (sliceProj y).app (op ⦋0⦌) v = x),
      f = (structEdge y v).ofEq h rfl :=
  ⟨overcategoryVertex f, simplicialOvercategoryProjection_overcategoryVertex f,
    Edge.ext (overVertexEdgeStruct_overcategoryVertex f).symm⟩

/-- A morphism of the slice commutes with the structure maps. -/
theorem map_comp_structEdge {v v' : (sliceOver y) _⦋0⦌} (g : mk v ⟶ mk v') :
    ((mapHomotopyCategory (sliceProj y)).map g ≫ homMk (structEdge y v') :
      mk ((sliceProj y).app (op ⦋0⦌) v) ⟶ mk y) = homMk (structEdge y v) := by
  have : (sliceOver y).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨g, rfl⟩ : ∃ e : Edge v v', homMk e = g := exists_edge_of_homotopyCategory_hom g
  exact overEdge_comp_homMk y g

/-- A morphism of the homotopy category of `C` which commutes with the structure maps is the image
of a morphism of the slice. -/
theorem exists_map_sliceProj_eq {v v' : (sliceOver y) _⦋0⦌}
    (f : mk ((sliceProj y).app (op ⦋0⦌) v) ⟶ mk ((sliceProj y).app (op ⦋0⦌) v'))
    (hf : f ≫ homMk (structEdge y v') = homMk (structEdge y v)) :
    ∃ g : mk v ⟶ mk v', (mapHomotopyCategory (sliceProj y)).map g = f := by
  have : (sliceOver y).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨g, hg⟩ := (overHomotopyFunctor y).map_surjective (X := mk v) (Y := mk v')
    (Over.homMk f hf)
  obtain ⟨g, rfl⟩ : ∃ e : Edge v v', homMk e = g := exists_edge_of_homotopyCategory_hom g
  rw [overHomotopyFunctor_map_homMk] at hg
  exact ⟨homMk g, congrArg CommaMorphism.left hg⟩

omit [C.Quasicategory] in
/-- An object of the slice over `y` is initial if its image in `C` is initial. -/
theorem isInitial_slice {v : (sliceOver y) _⦋0⦌}
    (hv : IsInitial C ((sliceProj y).app (op ⦋0⦌) v)) : IsInitial (sliceOver y) v := by
  let K : SSet.{w} := nerve (Discrete PEmpty.{w + 1})
  have hK : Limits.IsInitial K := isInitialNerveDiscretePEmpty
  let c : simplicialJoin K (Δ[0] : SSet.{w}) ⟶ sliceOver y := SSet.const v
  have hc : IsColimitDiagram (c ≫ sliceProj y) := by
    refine (isColimitDiagram_iff_isInitial_of_isInitial hK _).2 ?_
    rwa [SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const]
  have := (isColimitDiagram_iff_isInitial_of_isInitial hK _).1
    (isColimitDiagram_of_isColimitDiagram_comp_projection _ c hc)
  rwa [SSet.comp_const, SSet.yonedaEquiv_const] at this

/-- Two edges of the slice with the same source are the first sides of a pushout square, whose
image in `C` is a pushout square. -/
theorem exists_isPushoutSquare_slice (hC : AdmitsSmallColimits.{u} C)
    {x a b : (sliceOver y) _⦋0⦌} (xa : Edge x a) (xb : Edge x b) :
    ∃ (s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ sliceOver y) (c : (sliceOver y) _⦋0⦌) (ac : Edge a c)
      (bc : Edge b c), IsPushoutSquare s ∧ IsPushoutSquare (s ≫ sliceProj y) ∧
        IsSquareWithSides s xa xb ac bc := by
  have : (sliceOver y).Quasicategory := quasicategory_simplicialOvercategory _
  have : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{w}) := GiraudDisjointness.small_horn20
  obtain ⟨s, c, ac, bc, hs, h⟩ := exists_isPushoutSquare
    (admitsSmallColimits_simplicialOvercategory hC _) xa xb
  refine ⟨s, c, ac, bc, hs, ?_, h⟩
  have := (isColimitDiagram_comp_simplicialOvercategoryProjection_iff hC (SSet.const y)
    (horn20RightConeIsoSquare.hom ≫ s)).2 hs
  exact (congrArg IsColimitDiagram (Category.assoc horn20RightConeIsoSquare.hom s _)).mp this

/-- A pushout square of `C` whose last vertex is the image of an object `v` of the slice over `y`
is the image of a pushout square of the slice with last vertex `v`. -/
theorem _root_.HigherToposTheory.IsPushoutSquare.exists_lift
    {s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ C} (hs : IsPushoutSquare s) (v : (sliceOver y) _⦋0⦌)
    (hv : s.app (op ⦋0⦌) (squareShapeVertex 1 1) = (sliceProj y).app (op ⦋0⦌) v) :
    ∃ t : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ sliceOver y, IsPushoutSquare t ∧ t ≫ sliceProj y = s ∧
      t.app (op ⦋0⦌) (squareShapeVertex 1 1) = v := by
  have hi : simplicialJoinInr (Λ[2, 0] : SSet.{w}) Δ[0] ≫ horn20RightConeIsoSquare.hom =
      SSet.const (squareShapeVertex 1 1) := SaturatedPushoutSquares.inr_horn20RightConeIsoSquare
  have : HasLiftingProperty (simplicialJoinInr (Λ[2, 0] : SSet.{w}) (Δ[0] : SSet.{w}))
      (sliceProj y) :=
    isRightAnodyne_simplicialRightConePoint _ _
      (isRightFibration_simplicialOvercategoryProjection _)
  have sq : CommSq (SSet.const v) (simplicialJoinInr (Λ[2, 0] : SSet.{w}) (Δ[0] : SSet.{w}))
      (sliceProj y) (horn20RightConeIsoSquare.hom ≫ s) :=
    ⟨by rw [← Category.assoc, hi, SSet.const_comp, SSet.const_comp, hv]⟩
  refine ⟨horn20RightConeIsoSquare.inv ≫ sq.lift, ?_, ?_, ?_⟩
  · rw [IsPushoutSquare, Iso.hom_inv_id_assoc]
    exact isColimitDiagram_of_isColimitDiagram_comp_projection _ _ (sq.fac_right.symm ▸ hs)
  · rw [Category.assoc, sq.fac_right, Iso.inv_hom_id_assoc]
  · have h : (SSet.const (squareShapeVertex 1 1) : (Δ[0] : SSet.{w}) ⟶ _) ≫
        horn20RightConeIsoSquare.inv ≫ sq.lift = SSet.const v := by
      rw [← hi, Category.assoc, Iso.hom_inv_id_assoc, sq.fac_left]
    rw [SSet.const_comp] at h
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h

end Slices

end HigherAlgebra.BrownRepresentability
