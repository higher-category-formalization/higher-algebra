module

public import HigherAlgebra.DGCategory.Nerve.StrictSquares
public import HigherAlgebra.Limits.SquareMaps
import HigherAlgebra.Limits.Rectangles
import HigherToposTheory.Chapter5.WellOrderedDiagrams

/-!
# Maps between strict squares in the differential graded nerve

Let `D` be a differential graded category with an underlying category `C`. A commutative square in
`C` gives a square in the differential graded nerve. We show that a commutative cube in `C` gives a
map between the squares of two opposite faces. Its values at 00 and 11 are the classes of the maps
of the cube.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory HigherAlgebra.Limits
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Quasicategories (Represents)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory

variable {k : Type u} [CommRing k] {C : Type (max w v)} {D : DGCategory.{max w v, v} k C}
  [Category.{v} C] (U : D.UnderlyingCategory)

/-- The product of the square with the interval, as a partially ordered set. -/
private def Cylinder : Type u := SquarePoset.{u} × ULift.{u} (Fin 2)

private instance : PartialOrder Cylinder.{u} :=
  inferInstanceAs (PartialOrder (SquarePoset.{u} × ULift.{u} (Fin 2)))

private def level (i : Fin 2) : SquarePoset.{u} ⥤ Cylinder.{u} :=
  (show Monotone fun p : SquarePoset.{u} ↦ ((p, ⟨i⟩) : Cylinder.{u}) from
    fun _ _ h ↦ ⟨h, le_rfl⟩).functor

private def levelMap : level.{u} 0 ⟶ level.{u} 1 where
  app _ := homOfLE ⟨le_rfl, Fin.zero_le _⟩
  naturality _ _ _ := Subsingleton.elim _ _

/-- The functor on the cylinder that is given by a natural transformation. -/
private def cylinderFunctor {F G : SquarePoset.{u} ⥤ C} (α : F ⟶ G) : Cylinder.{u} ⥤ C :=
  (show Monotone fun p : Cylinder.{u} ↦ p.2.down from fun _ _ h ↦ h.2).functor.prod'
    (show Monotone fun p : Cylinder.{u} ↦ p.1 from fun _ _ h ↦ h.1).functor ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ α)

private theorem level_comp_cylinderFunctor_zero {F G : SquarePoset.{u} ⥤ C} (α : F ⟶ G) :
    level 0 ⋙ cylinderFunctor α = F :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ h ↦
    (Category.id_comp (F.map h)).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

private theorem level_comp_cylinderFunctor_one {F G : SquarePoset.{u} ⥤ C} (α : F ⟶ G) :
    level 1 ⋙ cylinderFunctor α = G :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ h ↦
    (Category.id_comp (G.map h)).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

private theorem cylinderFunctor_map {F G : SquarePoset.{u} ⥤ C} (α : F ⟶ G) (p : SquarePoset.{u})
    (h : (level 0).obj p ⟶ (level 1).obj p) : (cylinderFunctor α).map h = α.app p :=
  (congrArg (α.app p ≫ ·) (G.map_id p)).trans (Category.comp_id _)

/-- A map of commutative squares gives a natural transformation of the diagrams. -/
private def commSquareDiagramMap {X Y Z T X' Y' Z' T' : C} {f : X ⟶ Y} {g : X ⟶ Z} {h : Y ⟶ T}
    {i : Z ⟶ T} {f' : X' ⟶ Y'} {g' : X' ⟶ Z'} {h' : Y' ⟶ T'} {i' : Z' ⟶ T'}
    {s : f ≫ h = g ≫ i} {s' : f' ≫ h' = g' ≫ i'} (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (d : T ⟶ T') (hf : f ≫ b = a ≫ f') (hg : g ≫ c = a ≫ g') (hh : h ≫ d = b ≫ h')
    (hi : i ≫ d = c ≫ i') :
    commSquareDiagram.{u} f g h i s ⟶ commSquareDiagram.{u} f' g' h' i' s' :=
  let φ : ComposableArrows.mk₁ (ComposableArrows.homMk₁ f i s.symm :
      ComposableArrows.mk₁ g ⟶ ComposableArrows.mk₁ h) ⟶
        ComposableArrows.mk₁ (ComposableArrows.homMk₁ f' i' s'.symm :
          ComposableArrows.mk₁ g' ⟶ ComposableArrows.mk₁ h') :=
    ComposableArrows.homMk₁ (ComposableArrows.homMk₁ a c hg) (ComposableArrows.homMk₁ b d hh)
      (ComposableArrows.hom_ext₁ hf hi)
  { app p := (φ.app p.down.1).app p.down.2
    naturality p q t := by
      have h₁ := congrArg (fun τ ↦ NatTrans.app τ p.down.2) (φ.naturality (homOfLE (leOfHom t).1))
      have h₂ := (φ.app q.down.1).naturality (homOfLE (leOfHom t).2)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
          (Category.assoc _ _ _)))) }

namespace NerveModel

variable (M : D.NerveModel)

private theorem represents_cylinder {F G : SquarePoset.{max w v} ⥤ C} (α : F ⟶ G) (a : Fin 2)
    {x y : M.toSSet _⦋0⦌} {E : M.toSSet.Edge x y}
    (hE : M.edge E.edge = ⟨F.obj ⟨(a, a)⟩, G.obj ⟨(a, a)⟩, (U.equiv (α.app ⟨(a, a)⟩)).1⟩) :
    Represents (lift (SSet.const (squareShapeVertex a a)) (𝟙 _) ≫ squareIsoNerve.hom ▷ Δ[1] ≫
      nerveNatTransCylinder levelMap ≫ M.ofDiagram U (cylinderFunctor α)) (homMk E) := by
  let e : (level 0).obj ⟨(a, a)⟩ ⟶ (level 1).obj (⟨(a, a)⟩ : SquarePoset.{max w v}) :=
    levelMap.app _
  have key : lift (SSet.const (squareShapeVertex a a)) (𝟙 _) ≫ squareIsoNerve.hom ▷ Δ[1] ≫
      nerveNatTransCylinder levelMap = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ e) := by
    refine nerve_hom_ext_of_vertices fun x ↦ ?_
    obtain ⟨b, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    have w {G : SquarePoset.{max w v} ⥤ Cylinder.{max w v}}
        {ι : CategoryTheory.nerve SquarePoset.{max w v} ⟶ CategoryTheory.nerve _ ⊗ Δ[1]}
        (hG : ι ≫ nerveNatTransCylinder levelMap = nerveMap G) :
        ((ι ≫ nerveNatTransCylinder levelMap).app (op ⦋0⦌)
          (squareIsoNerve.hom.app _ (squareShapeVertex a a))).obj 0 = G.obj ⟨(a, a)⟩ := by
      rw [hG]
      fin_cases a <;> rfl
    fin_cases b
    exacts [w (ι₀_nerveNatTransCylinder levelMap), w (ι₁_nerveNatTransCylinder levelMap)]
  refine ⟨E, ?_, rfl⟩
  rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _), key]
  refine SSet.yonedaEquiv.injective (M.edge_injective ?_)
  refine (congrArg M.edge (Equiv.apply_symm_apply _ _)).trans (hE.trans ?_)
  refine Eq.trans ?_ ((congrArg M.edge ?_).trans
    (M.edge_ofDiagram U (cylinderFunctor α) (ComposableArrows.mk₁ e))).symm
  · exact congrArg (fun t ↦ (⟨F.obj ⟨(a, a)⟩, G.obj ⟨(a, a)⟩, (U.equiv t).1⟩ :
      Σ X Y, (D.Map X Y).X 0)) (cylinderFunctor_map α _ _).symm
  · exact (SSet.yonedaEquiv_symm_comp _ _).symm ▸ Equiv.apply_symm_apply _ _

variable {M}

/-- A commutative cube in the underlying category gives a map between the squares of two opposite
faces. Its values at 00 and 11 are the classes of the maps `a` and `d` of the cube. -/
theorem hasSquareMap_square {X Y Z T X' Y' Z' T' : C} {f : X ⟶ Y} {g : X ⟶ Z} {h : Y ⟶ T}
    {i : Z ⟶ T} {f' : X' ⟶ Y'} {g' : X' ⟶ Z'} {h' : Y' ⟶ T'} {i' : Z' ⟶ T'}
    (s : CommSq f g h i) (s' : CommSq f' g' h' i') {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    {d : T ⟶ T'} (hf : f ≫ b = a ≫ f') (hg : g ≫ c = a ≫ g') (hh : h ≫ d = b ≫ h')
    (hi : i ≫ d = c ≫ i') {x x' t t' : M.toSSet _⦋0⦌} {E : M.toSSet.Edge x x'}
    {E' : M.toSSet.Edge t t'} (hE : M.edge E.edge = ⟨X, X', (U.equiv a).1⟩)
    (hE' : M.edge E'.edge = ⟨T, T', (U.equiv d).1⟩) :
    HasSquareMap (SSet.functionSpaceVertexEquiv _ _ (M.square U s))
      (SSet.functionSpaceVertexEquiv _ _ (M.square U s')) (homMk E) (homMk E') := by
  let α : commSquareDiagram f g h i s.w ⟶ commSquareDiagram f' g' h' i' s'.w :=
    commSquareDiagramMap a b c d hf hg hh hi
  refine hasSquareMap_iff_exists_represents.2 ⟨squareIsoNerve.hom ▷ Δ[1] ≫
    nerveNatTransCylinder levelMap ≫ M.ofDiagram U (cylinderFunctor α), ?_, ?_,
      M.represents_cylinder U α 0 hE, M.represents_cylinder U α 1 hE'⟩
  · refine (SSet.ι₀_comp_assoc _ _).trans (congrArg (squareIsoNerve.hom ≫ ·) ?_)
    rw [← Category.assoc, ι₀_nerveNatTransCylinder, M.nerveMap_ofDiagram,
      level_comp_cylinderFunctor_zero]
  · refine (SSet.ι₁_comp_assoc _ _).trans (congrArg (squareIsoNerve.hom ≫ ·) ?_)
    rw [← Category.assoc, ι₁_nerveNatTransCylinder, M.nerveMap_ofDiagram,
      level_comp_cylinderFunctor_one]

end NerveModel

end HigherAlgebra.DGCategory
