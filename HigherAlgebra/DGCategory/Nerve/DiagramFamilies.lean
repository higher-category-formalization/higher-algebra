module

public import HigherAlgebra.DGCategory.Nerve.StrictSquares
public import HigherAlgebra.Stable.FiberSequences
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Stable.Evaluation
import HigherToposTheory.Chapter6.PresheafToposCotensors

/-!
# Families of diagrams in the differential graded nerve

Let `C` be the underlying category of a differential graded category `D` and let `M` be the
differential graded nerve of `D`. A functor `J ⥤ C` gives a diagram of shape `nerve J` in `M`. We
show that this is functorial: a functor `P ⥤ J ⥤ C` gives a map from the nerve of `P` to the
simplicial set of diagrams (`diagramFamily`). There are two applications.

* A natural transformation whose components have homotopy inverses gives a homotopy of diagrams
  (`areHomotopic_ofDiagram`).
* A commutative square of functors that gives a fiber sequence at each object gives a fiber sequence
  of diagrams (`exists_hasFiberSequence_ofDiagram`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherAlgebra.DGNerve HigherAlgebra.Stable HigherAlgebra.Limits HigherAlgebra.Pointed
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {k : Type u} [CommRing k] {C : Type (max w v)} {D : DGCategory.{max w v, v} k C}
  [Category.{v} C] (U : D.UnderlyingCategory) (M : D.NerveModel)
  {J P : Type (max w v)} [SmallCategory J] [SmallCategory P]

private theorem edge_ofDiagram_mk₁ (G : J ⥤ C) {i j : J} (f : i ⟶ j) :
    M.edge ((M.ofDiagram U G).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ⟨G.obj i, G.obj j, (U.equiv (G.map f)).1⟩ :=
  M.edge_ofDiagram U G (ComposableArrows.mk₁ f)

variable {U M} in
private theorem isIso_homMk_of_edge_eq_ofDiagram {G : J ⥤ C} {i j : J} {f : i ⟶ j}
    {g : G.obj j ⟶ G.obj i} (h : U.IsHomotopyInverse (G.map f) g) {s t : M.toSSet _⦋0⦌}
    (e : M.toSSet.Edge s t)
    (he : e.edge = (M.ofDiagram U G).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) : IsIso (homMk e) :=
  isIso_homMk_of_edge_eq h _ ((congrArg M.edge he).trans (M.edge_ofDiagram_mk₁ U G f))

/-- A functor from `P` to the diagrams of shape `J` in the underlying category gives a map from the
nerve of `P` to the simplicial set of diagrams in the differential graded nerve. -/
noncomputable def diagramFamily (E : P ⥤ J ⥤ C) :
    (CategoryTheory.nerve P : SSet.{max w v}) ⟶
      (ihom (CategoryTheory.nerve J : SSet.{max w v})).obj M.toSSet :=
  curry (nerveProdComparison J P ≫ M.ofDiagram U (Functor.uncurry.obj E.flip))

/-- The value of a family of diagrams at an object of `J`. -/
theorem diagramFamily_comp_evalAtVertex (E : P ⥤ J ⥤ C) (c : (CategoryTheory.nerve J) _⦋0⦌) :
    M.diagramFamily U E ≫ evalAtVertex c M.toSSet =
      M.ofDiagram U (E ⋙ (evaluation J C).obj (c.obj 0)) := by
  let G : P ⥤ J × P := Functor.prod' ((Functor.const P).obj (c.obj 0)) (𝟭 P)
  have hG : lift (SSet.const c) (𝟙 _) ≫ nerveProdComparison J P = nerveMap G := by
    ext n x
    refine (nerveProdComparison_app J P n _).trans
      (CategoryTheory.Functor.hext (fun i ↦ rfl) fun i j f ↦ heq_of_eq ?_)
    exact Prod.ext ((congrArg c.map (Subsingleton.elim _ (𝟙 _))).trans (c.map_id _)) rfl
  have hG' : G ⋙ Functor.uncurry.obj E.flip = E ⋙ (evaluation J C).obj (c.obj 0) :=
    CategoryTheory.Functor.ext (fun p ↦ rfl) fun p q f ↦ by simp [G]
  rw [comp_evalAtVertex, diagramFamily, uncurry_curry, ← Category.assoc, hG,
    nerveMap_ofDiagram, hG']

/-- The diagram of a family at an object of `P`. -/
theorem diagramFamily_app_zero (E : P ⥤ J ⥤ C) (p : P) :
    (M.diagramFamily U E).app (op ⦋0⦌) (nerveEquiv.symm p) =
      SSet.functionSpaceVertexEquiv _ _ (M.ofDiagram U (E.obj p)) := by
  let G : J ⥤ J × P := Functor.prod' (𝟭 J) ((Functor.const J).obj p)
  have hG : lift (𝟙 _) (SSet.const (nerveEquiv.symm p)) ≫ nerveProdComparison J P =
      nerveMap G := by
    ext n x
    refine (nerveProdComparison_app J P n _).trans
      (CategoryTheory.Functor.hext (fun i ↦ rfl) fun i j f ↦ heq_of_eq ?_)
    exact Prod.ext rfl rfl
  have hG' : G ⋙ Functor.uncurry.obj E.flip = E.obj p :=
    CategoryTheory.Functor.ext (fun p ↦ rfl) fun p q f ↦ by simp [G]
  refine (PresheafToposCotensors.curry_app_vertex _ _).trans ?_
  rw [← hG', ← nerveMap_ofDiagram, ← hG, Category.assoc]

variable {U}

/-- Let `φ : G ⟶ H` be a natural transformation of functors to the underlying category such that all
its components have a homotopy inverse. Then `G` and `H` give homotopic diagrams in the differential
graded nerve. -/
theorem areHomotopic_ofDiagram [M.toSSet.Quasicategory] {G H : J ⥤ C} (φ : G ⟶ H)
    (hφ : ∀ j, ∃ g, U.IsHomotopyInverse (φ.app j) g) :
    AreHomotopic (M.ofDiagram U G) (M.ofDiagram U H) := by
  let I := ULift.{max w v} (Fin 2)
  let T : I ⥤ Fin 2 := (show Monotone (ULift.down : I → Fin 2) from fun _ _ h ↦ h).functor
  let E : I ⥤ J ⥤ C := T ⋙ ComposableArrows.mk₁ φ
  let a : (⟨0⟩ : I) ⟶ ⟨1⟩ := homOfLE (ULift.up_le.2 (by decide))
  let e₀ : (CategoryTheory.nerve I : SSet.{max w v}).Edge _ _ := nerve.edgeMk a
  have he₀ : e₀.edge = ComposableArrows.mk₁ a := rfl
  let e := e₀.map (M.diagramFamily U E)
  have he : IsIso (homMk e) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff e).2
      fun c ↦ ?_
    obtain ⟨g, hg⟩ := hφ (c.obj 0)
    have hg' : U.IsHomotopyInverse ((E ⋙ (evaluation J C).obj (c.obj 0)).map a) g := hg
    have h : (e.map (evalAtVertex c M.toSSet)).edge =
        (M.diagramFamily U E ≫ evalAtVertex c M.toSSet).app (op ⦋1⦌) e₀.edge := rfl
    rw [he₀, diagramFamily_comp_evalAtVertex] at h
    exact isIso_homMk_of_edge_eq_ofDiagram hg' _ h
  rw [areHomotopic_iff_functionSpaceIsoClass_eq]
  have h₀ := M.diagramFamily_app_zero U E ⟨0⟩
  have h₁ : (M.diagramFamily U E).app (op ⦋0⦌) (nerveEquiv.symm ⟨1⟩) =
      SSet.functionSpaceVertexEquiv _ _ (M.ofDiagram U H) := M.diagramFamily_app_zero U E ⟨1⟩
  exact Quotient.sound ⟨eqToIso (congrArg (SSet.HomotopyCategory.mk (X := (ihom _).obj _))
    h₀.symm) ≪≫ asIso (homMk e) ≪≫
    eqToIso (congrArg (SSet.HomotopyCategory.mk (X := (ihom _).obj _)) h₁)⟩

private theorem commSquareDiagram_comp_evaluation {X Y Z T : J ⥤ C} {f : X ⟶ Y} {g : X ⟶ Z}
    {f' : Y ⟶ T} {g' : Z ⟶ T} (sq : CommSq f g f' g') (j : J) :
    (commSquareDiagram f g f' g' sq.w : SquarePoset.{max w v} ⥤ J ⥤ C) ⋙ (evaluation J C).obj j =
      commSquareDiagram (f.app j) (g.app j) (f'.app j) (g'.app j)
        (sq.map ((evaluation J C).obj j)).w := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      first
        | rfl
        | (exact absurd (leOfHom h).1 (by decide))
        | (exact absurd (leOfHom h).2 (by decide))

/-- Let a commutative square of functors to the underlying category be given. Suppose that it gives
a fiber sequence in the differential graded nerve at each object. Then it gives a fiber sequence of
diagrams. -/
theorem exists_hasFiberSequence_ofDiagram (hM : IsStable M.toSSet) [M.toSSet.Quasicategory]
    {X Y Z T : J ⥤ C} {f : X ⟶ Y} {g : X ⟶ Z} {f' : Y ⟶ T} {g' : Z ⟶ T} (sq : CommSq f g f' g')
    (h : ∀ j, IsFiberSequence (M.square U (sq.map ((evaluation J C).obj j)))) :
    ∃ (a : SSet.Edge (X := (ihom (CategoryTheory.nerve J : SSet.{max w v})).obj M.toSSet)
        (SSet.functionSpaceVertexEquiv _ _ (M.ofDiagram U X))
        (SSet.functionSpaceVertexEquiv _ _ (M.ofDiagram U Y)))
      (b : SSet.Edge (X := (ihom (CategoryTheory.nerve J : SSet.{max w v})).obj M.toSSet)
        (SSet.functionSpaceVertexEquiv _ _ (M.ofDiagram U Y))
        (SSet.functionSpaceVertexEquiv _ _ (M.ofDiagram U T))), HasFiberSequence a b := by
  let E : SquarePoset.{max w v} ⥤ J ⥤ C := commSquareDiagram f g f' g' sq.w
  let σ := squareIsoNerve.hom ≫ M.diagramFamily U E
  have hσ (c : (CategoryTheory.nerve J) _⦋0⦌) : σ ≫ evalAtVertex c M.toSSet =
      M.square U (sq.map ((evaluation J C).obj (c.obj 0))) := by
    rw [Category.assoc, diagramFamily_comp_evalAtVertex]
    refine congrArg (fun G ↦ squareIsoNerve.hom ≫ M.ofDiagram U G) ?_
    exact commSquareDiagram_comp_evaluation sq _
  have hσ' : IsFiberSequence σ := by
    refine ⟨(isZero_functionSpace_iff hM _).2 fun c ↦ ?_,
      (isPullbackSquare_functionSpace_iff hM _).2 fun c ↦ ?_⟩
    · have := (h (c.obj 0)).1
      rw [← hσ] at this
      exact this
    · rw [hσ]
      exact (h _).2
  have hv (i j : Fin 2) : σ.app (op ⦋0⦌) (squareShapeVertex i j) =
      SSet.functionSpaceVertexEquiv _ _ (M.ofDiagram U (E.obj ⟨(i, j)⟩)) := by
    refine Eq.trans ?_ (M.diagramFamily_app_zero U E ⟨(i, j)⟩)
    exact congrArg ((M.diagramFamily U E).app (op ⦋0⦌))
      (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨a, p, b, q, hs⟩ := exists_isSquareWithSides σ
  have h₀ : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) =
    SSet.functionSpaceVertexEquiv _ _ (M.ofDiagram U X) := hv 0 0
  have h₁ : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) =
    SSet.functionSpaceVertexEquiv _ _ (M.ofDiagram U Y) := hv 1 0
  have h₂ : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) =
    SSet.functionSpaceVertexEquiv _ _ (M.ofDiagram U T) := hv 1 1
  have key : HasFiberSequence a b := ⟨σ, _, p, q, hσ', hs⟩
  clear hs p q
  revert a b
  rw [h₀, h₁, h₂]
  exact fun a b h ↦ ⟨a, b, h⟩

end HigherAlgebra.DGCategory.NerveModel
