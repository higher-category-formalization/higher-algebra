module

public import HigherAlgebra.Pointed.SuspensionCubes
public import HigherAlgebra.Pointed.SuspensionGridBoundary
public import HigherAlgebra.Pointed.DistinguishedTriangles

/-!
# The boundary map between two suspension cubes

Let `W` be a diagram on the category `BoundaryIndex n`. It contains a cube on the faces of the
`n`-simplex, a cube on the faces of the `(n + 1)`-simplex, and a square at the empty face, whose
vertices `(0, 0)` and `(1, 1)` are the values of the two cubes at the empty face. We compare the
boundary map of this square with the comparisons of the two cubes with suspensions
(`comp_map_eq_of_isCubeComparison`).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Quasicategories
open HigherAlgebra.SimplexCategory HigherAlgebra.SimplexCategory.Faces
open HigherToposTheory.SliceClassification (homotopyPrecomp)
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Pointed

variable {n : ℕ} {C : SSet.{u}} [C.Quasicategory]
  {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
  {H : smallNerve.{u} (Fin (n + 2) × Fin (n + 2)) ⟶ C}
  {W : smallNerve.{u} (BoundaryIndex n) ⟶ C}

private theorem exists_isComponent {D : Type u} [SmallCategory D] {F G : nerve D ⟶ C}
    (α : SSet.Homotopy F G) {d : D} {x y : C _⦋0⦌}
    (hx : F.app (op ⦋0⦌) (nerveEquiv.symm d) = x) (hy : G.app (op ⦋0⦌) (nerveEquiv.symm d) = y) :
    ∃ f : mk x ⟶ mk y, IsComponent α d f := by
  subst hx hy
  exact ⟨_, isComponent_app α d⟩

/-- The value of the diagram given by a grid at an arrow between indices with the same position. -/
private theorem isValue_boundaryPosition {x y : BoundaryIndex n} (r : x ⟶ y)
    {p : Fin (n + 2) × Fin (n + 2)} (hx : (boundaryPosition n).obj x = p)
    (hy : (boundaryPosition n).obj y = p) :
    IsValue (smallNerveMap (boundaryPosition n) ≫ H) r
      (𝟙 (mk (H.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj p))))) := by
  rw [isValue_comp_iff]
  generalize (boundaryPosition n).map r = r'
  revert r'
  rw [hx, hy]
  intro r'
  obtain rfl : r' = 𝟙 p := _root_.Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  exact isValue_id H rfl

omit [C.Quasicategory] in
private theorem app_empty {m : ℕ} {E : smallNerve.{u} (Faces m) ⟶ C} {x y : C _⦋0⦌}
    {A : C.HomotopyCategory} {c : mk x ⟶ A}
    {κ : mk y ⟶ (functorPower (mapHomotopyCategory (suspension s)) m).obj A}
    (h : IsCubeComparison s E c κ) :
    E.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (empty m))) = y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hf, _⟩ := h
  exact hf.ends_eq.1

/-- The components of a transformation out of a grid at the vertices `(0, 0)` and `(1, 1)` of the
square at the empty face. The second one is the suspension of the first one, up to the boundary
map. -/
private theorem comp_eq_map (hs : IsSuspensionSection s) (hH : IsSectionGrid s H)
    (α : SSet.Homotopy (smallNerveMap (boundaryPosition n) ≫ H) W) {z y y' : C _⦋0⦌}
    {a : mk z ⟶ mk y} {a' : mk ((suspension s).app _ z) ⟶ mk y'}
    (ha : IsComponent α (AsSmall.up.obj ((emptySquare n).obj (0, 0))) a)
    (ha' : IsComponent α (AsSmall.up.obj ((emptySquare n).obj (1, 1))) a')
    {δ : mk y' ⟶ (mapHomotopyCategory (suspension s)).obj (mk y)}
    (hδ : IsBoundaryMap y (squareIso.hom ≫ smallNerveMap (emptySquare n) ≫ W) (s.app _ y)
      (S := (suspension s).app _ y) δ) :
    a' ≫ δ = (mapHomotopyCategory (suspension s)).map a := by
  let N : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    (squareIso.hom ≫ smallNerveMap (emptySquare n)) ▷ Δ[1] ≫ α.h
  have hN (e : Fin 2) : lift (SSet.const (squareShapeVertex e e)) (𝟙 Δ[1]) ≫ N =
      lift (SSet.const (nerveEquiv.symm (AsSmall.up.obj ((emptySquare n).obj (e, e)))))
        (𝟙 Δ[1]) ≫ α.h := by
    have h : (squareIso.{u}.hom ≫ smallNerveMap (emptySquare n)).app (op ⦋0⦌)
        (squareShapeVertex e e) = nerveEquiv.symm (AsSmall.up.obj ((emptySquare n).obj (e, e))) :=
      ComposableArrows.ext₀ rfl
    rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, h]
  have hz : H.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj
      ((Fin.last n).castSucc, (Fin.last n).castSucc))) = z :=
    (app_smallNerveMap_comp (boundaryPosition n) H
      (Functor.congr_obj emptySquare_comp_boundaryPosition (0, 0))).symm.trans ha.ends_eq.1
  have h₀ : SSet.ι₀ ≫ N = (functionSpaceVertexEquiv _ C).symm (s.app _ z) := by
    refine (ι₀_comp_assoc _ _).trans ((congrArg (_ ≫ ·) α.h₀).trans ?_)
    rw [← hz, ← hH.square_eq (Fin.last n), ← emptySquare_comp_boundaryPosition]
    rfl
  have h₁ : SSet.ι₁ ≫ N = squareIso.hom ≫ smallNerveMap (emptySquare n) ≫ W :=
    (ι₁_comp_assoc _ _).trans ((congrArg (_ ≫ ·) α.h₁).trans (Category.assoc _ _ _))
  have h := hasSquareMap_iff_exists_represents.2 ⟨N, h₀, h₁,
    (congrArg (Represents · a) (hN 0)).mpr ha, (congrArg (Represents · a') (hN 1)).mpr ha'⟩
  rw [Equiv.apply_symm_apply] at h
  have h₂ := HasSquareMap.comp h hδ
  rw [Category.comp_id] at h₂
  exact ((hs.isSuspensionSquare _).existsUnique (hs.isSuspensionSquare _).toIsZeroSquare a).unique
    h₂ (hs.hasSquareMap a)

/-- The formal end of the proof, for functors `T` and `P`. -/
private theorem comp_map_eq_of_epi {E : Type*} [Category* E] {T P : E ⥤ E} {Z Y Y' Q A A' : E}
    {a : Z ⟶ Y} {a' : T.obj Z ⟶ Y'} {κ : Y ⟶ P.obj A} {κ' : Y' ⟶ T.obj (P.obj A')} {q : Q ⟶ A}
    {q' : Q ⟶ A'} (hq : IsIso q') (hκ : IsIso κ') {δ : Y' ⟶ T.obj Y} {d : A' ⟶ A} (h : Z = P.obj Q)
    (h' : T.obj Z = T.obj (P.obj Q)) (h₁ : a' ≫ δ = T.map a) (h₂ : a ≫ κ = eqToHom h ≫ P.map q)
    (h₃ : a' ≫ κ' = eqToHom h' ≫ T.map (P.map q')) (hd : q' ≫ d = q) :
    δ ≫ T.map κ = κ' ≫ T.map (P.map d) := by
  have : IsIso (a' ≫ κ') := h₃ ▸ inferInstance
  have : IsIso a' := IsIso.of_isIso_comp_right a' κ'
  rw [← cancel_epi a', ← Category.assoc, h₁, ← CategoryTheory.Functor.map_comp, h₂,
    ← Category.assoc, h₃, Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, hd, CategoryTheory.Functor.map_comp, eqToHom_map]

/-- The map from the corner `(1, 0)` to the corner `(1, 1)` at the whole simplex. -/
abbrev upperToUpper (n : ℕ) :
    (upperFaces n 0).obj (whole (n + 1)) ⟶ (upperFaces n 1).obj (whole (n + 1)) :=
  ObjectProperty.homMk (𝟙 _, (𝟙 _, homOfLE (Fin.zero_le _)))

/-- Let `W` be a diagram on `BoundaryIndex n` that is zero at the nonempty faces that are not large.
Let `σ` be a morphism to the value of `W` at the whole simplex and the corner `(1, 0)` that goes to
zero at the face without the vertex `j`, if `j` is not the last vertex. Let `b` be the morphism to
the cube of the `n`-simplex that is given by `σ` and the face without the last vertex. Let `κ` and
`κ'` be the comparisons of the two cubes for morphisms `c` and `c'`, and suppose that `d` commutes
with the morphisms that are given by `b` and `σ`. Then `κ` and `κ'` commute with the boundary map
`δ` and the suspension of `d`. -/
theorem comp_map_eq_of_isCubeComparison [HasZeroMorphisms C.HomotopyCategory]
    (hs : IsSuspensionSection s) (hW : ∀ x, IsNonemptyIndex n x → ¬ IsLargeIndex n x →
      IsZero C (W.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj x))))
    {w v v' x x' y y' : C _⦋0⦌} {σ : mk w ⟶ mk v}
    (hσ : ∀ j, j ≠ Fin.last (n + 1) → ∀ {v' : C _⦋0⦌} (f : mk v ⟶ mk v'),
      IsValue W ((upperFaces n 0).map (toCoface j)) f → σ ≫ f = 0)
    {b : mk w ⟶ mk x} {i : mk x ⟶ mk v'} {g : mk v ⟶ mk v'} [IsIso i]
    (hi : IsValue W (lowerToUpper (whole n)) i)
    {r : (upperFaces n 0).obj (whole (n + 1)) ⟶
      (upperFaces n 0).obj ((withoutLast n).obj (whole n))}
    (hg : IsValue W r g) (hb : b ≫ i = σ ≫ g) {k : mk v ⟶ mk x'}
    (hk : IsValue W (upperToUpper n) k) {A A' : C.HomotopyCategory} {c : mk x ⟶ A} {c' : mk x' ⟶ A'}
    {κ : mk y ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj A}
    {κ' : mk y' ⟶ (functorPower (mapHomotopyCategory (suspension s)) (n + 1)).obj A'}
    (hκ : IsCubeComparison s (smallNerveMap (lowerFaces n 0) ≫ W) c κ)
    (hκ' : IsCubeComparison s (smallNerveMap (upperFaces n 1) ≫ W) c' κ')
    [IsIso ((σ ≫ k) ≫ c')] [IsIso κ']
    {δ : mk y' ⟶ (mapHomotopyCategory (suspension s)).obj (mk y)}
    (hδ : IsBoundaryMap y (squareIso.hom ≫ smallNerveMap (emptySquare n) ≫ W) (s.app _ y)
      (S := (suspension s).app _ y) δ) {d : A' ⟶ A} (hd : ((σ ≫ k) ≫ c') ≫ d = b ≫ c) :
    δ ≫ (mapHomotopyCategory (suspension s)).map κ =
      κ' ≫ (functorPower (mapHomotopyCategory (suspension s)) (n + 1)).map d := by
  obtain ⟨H, hH, rfl⟩ := hs.exists_isSectionGrid w (n + 1)
  obtain ⟨α, hα⟩ := hH.exists_homotopy_boundaryPosition hs hW (hi.isIso_iff.1 inferInstance)
    rfl hk.ends_eq.1 σ hσ
  -- The positions of the four indices with a whole simplex.
  have p₀ : (boundaryPosition n).obj ((upperFaces n 0).obj (whole (n + 1))) = (0, 0) :=
    boundaryPosition_eq_zero _ rfl (by simp [insertIfZero])
  have p₁ : (boundaryPosition n).obj ((upperFaces n 1).obj (whole (n + 1))) = (0, 0) :=
    boundaryPosition_eq_zero _ rfl (by simp [insertIfZero])
  have p₂ : (boundaryPosition n).obj ((upperFaces n 0).obj ((withoutLast n).obj (whole n))) =
      (0, 0) := boundaryPosition_eq_zero _ rfl (by
    change insertIfZero _ 0 (vertices ((withoutLast n).obj (whole n))) = _
    rw [vertices_withoutLast, vertices_whole]
    refine Finset.eq_univ_of_forall fun j ↦ ?_
    induction j using Fin.lastCases <;> simp [insertIfZero])
  have p₃ : (boundaryPosition n).obj ((lowerFaces n 0).obj (whole n)) = (0, 0) :=
    (Functor.congr_obj lowerFaces_comp_boundaryPosition (whole n)).trans
      (congrArg ((Fin.castSuccFunctor (n + 1)).prod (Fin.castSuccFunctor (n + 1))).obj
        position_whole)
  have hpos {x : BoundaryIndex n} {p : Fin (n + 2) × Fin (n + 2)}
      (h : (boundaryPosition n).obj x = p) := app_smallNerveMap_comp (boundaryPosition n) H h
  -- The components at these indices.
  obtain ⟨β, hβ⟩ := exists_isComponent α (hpos p₃) hi.ends_eq.1
  obtain ⟨γ, hγ⟩ := exists_isComponent α (hpos p₂) hi.ends_eq.2
  obtain ⟨β', hβ'⟩ := exists_isComponent α (hpos p₁) hk.ends_eq.2
  have e₁ := hα.comp_eq_comp _ hγ (isValue_boundaryPosition r p₀ p₂) hg
  have e₂ := hβ.comp_eq_comp _ hγ (isValue_boundaryPosition _ p₃ p₂) hi
  have e₃ := hα.comp_eq_comp _ hβ' (isValue_boundaryPosition _ p₀ p₁) hk
  obtain rfl : β = b := (cancel_mono i).1 (e₂.symm.trans (e₁.trans hb.symm))
  obtain rfl : β' = σ ≫ k := (Category.id_comp _).symm.trans e₃
  -- The components at the empty face.
  have hempty : (lowerFaces n 0).obj (empty n) = (emptySquare n).obj (0, 0) :=
    ObjectProperty.FullSubcategory.ext (_root_.Prod.ext withoutLast_empty rfl)
  have hy : W.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ((emptySquare n).obj (0, 0)))) = y :=
    hempty ▸ (congrArg (W.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans (app_empty hκ)
  have hy' : W.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ((emptySquare n).obj (1, 1)))) = y' :=
    (congrArg (W.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans (app_empty hκ')
  obtain ⟨a, ha⟩ := exists_isComponent α (hpos
    (Functor.congr_obj emptySquare_comp_boundaryPosition (0, 0))) hy
  obtain ⟨a', ha'⟩ := exists_isComponent α ((hpos
    (Functor.congr_obj emptySquare_comp_boundaryPosition (1, 1))).trans
      (hH.app_succ (Fin.last n))) hy'
  have e₄ := comp_eq_map hs hH α ha ha' hδ
  obtain ⟨h₁, e₅⟩ := IsSuspensionCube.comp_eq_of_isSectionGrid hs hH.castSucc
    (congrArg (smallNerveMap · ≫ H) lowerFaces_comp_boundaryPosition) hκ
    (homotopyPrecomp (smallNerveMap (lowerFaces n 0)) α)
    ((isComponent_homotopyPrecomp_iff _ _ (AsSmall.up.obj (whole n)) _).2 hβ)
    ((isComponent_homotopyPrecomp_iff _ _ (AsSmall.up.obj (empty n)) _).2 (hempty ▸ ha))
  obtain ⟨h₂, e₆⟩ := IsSuspensionCube.comp_eq_of_isSectionGrid hs hH
    (congrArg (smallNerveMap · ≫ H) upperFaces_comp_boundaryPosition) hκ'
    (homotopyPrecomp (smallNerveMap (upperFaces n 1)) α)
    ((isComponent_homotopyPrecomp_iff _ _ (AsSmall.up.obj (whole (n + 1))) _).2 hβ')
    ((isComponent_homotopyPrecomp_iff _ _ (AsSmall.up.obj (empty (n + 1))) _).2 ha')
  exact comp_map_eq_of_epi inferInstance ‹IsIso κ'› h₁ h₂ e₄ e₅ e₆ hd

end HigherAlgebra.Pointed
