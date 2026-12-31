module

public import HigherAlgebra.DGCategory.Nerve.ComplexHomotopyCategory
public import HigherAlgebra.Homology.BoundedChainComplex
public import HigherAlgebra.Homology.MappingCone
public import HigherAlgebra.Pointed.FiberSequences
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import HigherAlgebra.DGCategory.Nerve.DerivedCategory
import HigherAlgebra.DGCategory.Nerve.FullSubcategoryCofibers
import HigherAlgebra.Homology.CochainRegrading
import HigherAlgebra.Homology.ConnectiveCover
import HigherAlgebra.Homology.HomotopyClassesHomology
import HigherAlgebra.Homology.MappingConeHomology
import HigherAlgebra.Projective.RightExactExtension
import Mathlib.Algebra.Homology.FullSubcategory

/-!
# Homology in the nerve of complexes of projective objects

Let `A` be an abelian category. We consider the differential graded nerve of the bounded below chain
complexes of projective objects of `A`. We prove the following facts about the homology of its
objects.
* Homology is a functor on the homotopy category of the nerve.
* A cofiber sequence gives a long exact sequence of homology.
* Let the complex of `x` vanish in negative degrees, and let the homology of `y` vanish in positive
  degrees. Then the maps from `x` to `y` in the homotopy category are the maps from `H₀(x)` to
  `H₀(y)`.
* If `A` has enough projective objects, then every object `x` receives an edge from an object whose
  complex vanishes in negative degrees, such that the edge is an isomorphism on homology in
  nonnegative degrees.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge)
open HomologicalComplex (homologyMap)
open HigherAlgebra.Homology HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A]
  (M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel)

/-- The chain complex of a vertex, as a complex in `A`. -/
noncomputable abbrev complex (x : M.toSSet _⦋0⦌) : ChainComplex A ℤ :=
  ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj (M.vertex x).obj

variable {M}

/-- The chain map of an edge, as a map of complexes in `A`. -/
noncomputable abbrev complexMap {x y : M.toSSet _⦋0⦌} (E : M.toSSet.Edge x y) :
    M.complex x ⟶ M.complex y :=
  ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).map (M.edgeEquivFullChainMap x y E).hom

variable (M) in
/-- Homology in degree `n` is a functor on the homotopy category of the nerve. -/
theorem exists_homologyFunctor (n : ℤ) :
    ∃ G : M.toSSet.HomotopyCategory ⥤ A,
      (∀ x, G.obj (SSet.HomotopyCategory.mk x) = (M.complex x).homology n) ∧
      ∀ (x y : M.toSSet _⦋0⦌) (E : M.toSSet.Edge x y),
        Arrow.mk (G.map (homMk E)) =
          Arrow.mk (homologyMap (complexMap E) n) := by
  obtain ⟨F, -, -, -, hobj, -, hmap⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  let H : HomotopyCategory (isProjective A).FullSubcategory (.down ℤ) ⥤ A :=
    CategoryTheory.Quotient.lift _ ((isProjective A).ι.mapHomologicalComplex (.down ℤ) ⋙
      HomologicalComplex.homologyFunctor A _ n)
        fun _ _ _ _ ⟨h⟩ => ((isProjective A).ι.mapHomotopy h).homologyMap_eq n
  exact ⟨F ⋙ H, fun x => congrArg H.obj (hobj x), fun x y E => congrArg H.mapArrow.obj (hmap x y E)⟩

/-- Isomorphic objects of the homotopy category of the nerve have isomorphic homology. -/
theorem nonempty_homology_iso {x y : M.toSSet _⦋0⦌}
    (h : Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y)) (n : ℤ) :
    Nonempty ((M.complex x).homology n ≅ (M.complex y).homology n) := by
  obtain ⟨G, hG, -⟩ := M.exists_homologyFunctor n
  exact h.map fun i => eqToIso (hG x).symm ≪≫ G.mapIso i ≪≫ eqToIso (hG y)

/-- The mapping cone of a map between bounded below complexes is bounded below. -/
theorem boundedBelow_of_isMappingCone {B : Type*} [Category* B] [Preadditive B]
    {X Y K : ChainComplex B ℤ} {f : X ⟶ Y} {i : Y ⟶ K} {j : ∀ n : ℤ, X.X (n - 1) ⟶ K.X n}
    (h : IsMappingCone f i j) (hX : boundedBelow B X) (hY : boundedBelow B Y) :
    boundedBelow B K := by
  rw [boundedBelow_iff] at hX hY ⊢
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, hb⟩ := hY
  exact ⟨min a b, fun n hn => (IsZero.iff_id_eq_zero _).2 (h.hom_ext_f
    ((hb n (by lia)).eq_of_src _ _) ((ha (n - 1) (by lia)).eq_of_src _ _))⟩

/-- A cofiber sequence whose first map is the edge `E` gives a long exact sequence of homology. -/
theorem exists_homology_exact {σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ M.toSSet}
    (hσ : IsCofiberSequence σ) {x y z : M.toSSet _⦋0⦌} {E : M.toSSet.Edge x y}
    (hE : SSet.yonedaEquiv (squareTopEdge σ) = E.edge)
    (hz : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = z) :
    ∃ (p : ∀ n, (M.complex y).homology n ⟶ (M.complex z).homology n)
      (δ : ∀ n, (M.complex z).homology n ⟶ (M.complex x).homology (n - 1))
      (w : ∀ n, homologyMap (complexMap E) n ≫ p n = 0)
      (w' : ∀ n, p n ≫ δ n = 0)
      (w'' : ∀ n, δ n ≫ homologyMap (complexMap E) (n - 1) = 0),
      (∀ n, (ShortComplex.mk _ _ (w n)).Exact) ∧ (∀ n, (ShortComplex.mk _ _ (w' n)).Exact) ∧
        ∀ n, (ShortComplex.mk _ _ (w'' n)).Exact := by
  subst hz
  have : HasFiniteBiproducts (isProjective A).FullSubcategory := .of_hasFiniteCoproducts
  have := hasBinaryBiproducts_of_finite_biproducts (isProjective A).FullSubcategory
  have := hasZeroObject_of_hasFiniteBiproducts (isProjective A).FullSubcategory
  obtain ⟨K, i, j, h⟩ := exists_isMappingCone (M.edgeEquivFullChainMap x y E).hom
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := ChainComplex (isProjective A).FullSubcategory ℤ)
  obtain ⟨k, rfl, hk⟩ := M.exists_iso_of_isCofiberSequence
    ⟨Z, hZ, .of_forall fun n => (HomologicalComplex.eval _ _ n).map_isZero hZ⟩
    boundedBelow_of_isMappingCone hσ hE h
  obtain ⟨w, δ, w', w'', h₁, h₂, h₃⟩ := (h.map (isProjective A).ι).exists_homology_exact
  let e (n : ℤ) := (nonempty_homology_iso (hk.map Iso.symm) n).some
  refine ⟨fun n => homologyMap
      (((isProjective A).ι.mapHomologicalComplex (.down ℤ)).map i) n ≫ (e n).hom,
    fun n => (e n).inv ≫ δ n, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_,
    fun n => ?_⟩
  · rw [reassoc_of% w n, zero_comp]
  · rw [Category.assoc, Iso.hom_inv_id_assoc, w']
  · rw [Category.assoc, w'', comp_zero]
  · refine ShortComplex.exact_of_iso (S₁ := .mk _ _ (w n))
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (e n) ?_ ?_) (h₁ n)
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact Category.id_comp _
  · refine ShortComplex.exact_of_iso (S₁ := .mk _ _ (w' n))
      (ShortComplex.isoMk (Iso.refl _) (e n) (Iso.refl _) ?_ ?_) (h₂ n)
    · exact Category.id_comp _
    · exact ((e n).hom_inv_id_assoc _).trans (Category.comp_id _).symm
  · refine ShortComplex.exact_of_iso (S₁ := .mk _ _ (w'' n))
      (ShortComplex.isoMk (e n) (Iso.refl _) (Iso.refl _) ?_ ?_) (h₃ n)
    · exact ((e n).hom_inv_id_assoc _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

variable (M) in
/-- Every map between the complexes of two vertices is the chain map of an edge. -/
theorem exists_edge_complexMap_eq {x y : M.toSSet _⦋0⦌} (f : M.complex x ⟶ M.complex y) :
    ∃ E : M.toSSet.Edge x y, complexMap E = f := by
  let f' : M.vertex x ⟶ M.vertex y := ObjectProperty.homMk
    { f := fun i => ObjectProperty.homMk (f.f i)
      comm' := fun i j _ => ObjectProperty.hom_ext _ (f.comm i j) }
  obtain ⟨E, hE⟩ := (M.edgeEquivFullChainMap x y).surjective f'
  refine ⟨E, ?_⟩
  rw [complexMap, hE]
  rfl

/-- The homology of a complex vanishes in the degrees in which the complex vanishes. -/
theorem isZero_homology_of_isZero {x : M.toSSet _⦋0⦌} {n : ℤ}
    (h : IsZero ((M.vertex x).obj.X n)) : IsZero ((M.complex x).homology n) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (ShortComplex.exact_of_isZero_X₂ _ ((isProjective A).ι.map_isZero h))

/-- Let the complex of `x` vanish in negative degrees, and let the homology of `y` vanish in
positive degrees. Then every functor that is given by homology in degree zero is bijective on the
maps from `x` to `y`. -/
theorem homologyFunctor_map_bijective {G : M.toSSet.HomotopyCategory ⥤ A}
    (hG : ∀ (x y : M.toSSet _⦋0⦌) (E : M.toSSet.Edge x y),
      Arrow.mk (G.map (homMk E)) = Arrow.mk (homologyMap (complexMap E) 0))
    {x y : M.toSSet _⦋0⦌} (hx : ∀ n < 0, IsZero ((M.vertex x).obj.X n))
    (hy : ∀ n > 0, IsZero ((M.complex y).homology n)) :
    Function.Bijective (G.map : (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) → _) := by
  have := M.quasicategory
  let := HasDerivedCategory.standard A
  have hP (n : ℤ) : Projective ((M.complex x).X n) := ((M.vertex x).obj.X n).property
  have hx' (n : ℤ) (hn : n < 0) : IsZero ((M.complex x).X n) :=
    (isProjective A).ι.map_isZero (hx n hn)
  have key (E : M.toSSet.Edge x y) :
      ∃ (e : G.obj (SSet.HomotopyCategory.mk x) = _) (e' : G.obj (SSet.HomotopyCategory.mk y) = _),
      G.map (homMk E) =
        eqToHom e ≫ homologyMap (complexMap E) 0 ≫ eqToHom e'.symm :=
    (Arrow.mk_eq_mk_iff _ _).1 (hG x y E)
  constructor
  · intro f g h
    obtain ⟨E, rfl⟩ : ∃ E : M.toSSet.Edge x y, homMk E = f :=
      exists_edge_of_homotopyCategory_hom f
    obtain ⟨E', rfl⟩ : ∃ E : M.toSSet.Edge x y, homMk E = g :=
      exists_edge_of_homotopyCategory_hom g
    have h₀ : homologyMap (complexMap E) 0 =
        homologyMap (complexMap E') 0 := by
      obtain ⟨_, _, h₁⟩ := key E
      obtain ⟨_, _, h₂⟩ := key E'
      rwa [h₁, h₂, cancel_epi, cancel_mono] at h
    obtain ⟨H⟩ := (nonempty_homotopy_zero_iff_homologyMap_eq_zero 0 hP hx' hy
      (complexMap E - complexMap E')).2 (by rw [HomologicalComplex.homologyMap_sub, h₀, sub_self])
    have h₁ := (projectiveComplexesToDerived_map_bijective (M.vertex x).property
      (M.vertex y).obj).1 (a₁ := (HomotopyCategory.quotient _ _).map
        (M.edgeEquivFullChainMap x y E).hom) (a₂ := (HomotopyCategory.quotient _ _).map
          (M.edgeEquivFullChainMap x y E').hom)
            (chainComplexToDerived_map_eq_of_homotopy (Homotopy.equivSubZero.symm H))
    obtain ⟨F, -, hF, -, -, -, hmap⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
    exact F.map_injective (Arrow.mk_injective _ _
      ((hmap x y E).trans ((congrArg Arrow.mk h₁).trans (hmap x y E').symm)))
  · intro γ
    obtain ⟨e, e', -⟩ := key ((M.edgeEquivFullChainMap x y).symm (ObjectProperty.homMk 0))
    obtain ⟨f, hf⟩ := exists_homologyMap_eq_of_projective 0 hP hx' hy
      (eqToHom e.symm ≫ γ ≫ eqToHom e')
    obtain ⟨E, hE⟩ := M.exists_edge_complexMap_eq f
    obtain ⟨_, _, h⟩ := key E
    refine ⟨homMk E, ?_⟩
    rw [h, hE, hf]
    simp

variable [EnoughProjectives A]

/-- An edge that is an isomorphism on homology is an isomorphism in the homotopy category. -/
theorem isIso_homMk_of_isIso_homologyMap {x y : M.toSSet _⦋0⦌} (E : M.toSSet.Edge x y)
    (h : ∀ n, IsIso (homologyMap (complexMap E) n)) : IsIso (homMk E) := by
  let := HasDerivedCategory.standard A
  obtain ⟨G, _, _, -, -, hG⟩ := M.exists_fullyFaithful_functor_derivedCategory
  have : QuasiIso (complexMap E) := ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).2 (h n)⟩
  have := quasiIso_cochainComplex_map (complexMap E)
  have h' : IsIso ((chainComplexToDerived A).map (complexMap E)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A _).2 this
  have : IsIso (G.map (homMk E)) :=
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (eqToIso (hG x y E))).2 h'
  exact isIso_of_reflects_iso _ G

variable (M) in
/-- Every chain complex `K` in `A` receives a map from the complex of an object of the nerve that
vanishes in the degrees below `a`, such that the map is an isomorphism on homology in the degrees
from `a` on. -/
theorem exists_vertex_isIso_homologyMap (K : ChainComplex A ℤ) (a : ℤ) :
    ∃ (p : M.toSSet _⦋0⦌) (f : M.complex p ⟶ K), (∀ n < a, IsZero ((M.vertex p).obj.X n)) ∧
      ∀ n ≥ a, IsIso (homologyMap f n) := by
  obtain ⟨P, f, hP, hP', hf⟩ := exists_projective_isIso_homologyMap K a
  let P' := HomologicalComplex.liftObjectProperty _ P hP
  have h (n : ℤ) (hn : n < a) : IsZero (P'.X n) :=
    (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ ((hP' n hn).eq_of_src _ _))
  obtain ⟨p, hp⟩ := M.vertex_bijective.2 ⟨P', (boundedBelow_iff _).2 ⟨a, h⟩⟩
  have key (L : (boundedBelow (isProjective A).FullSubcategory).FullSubcategory)
      (hL : M.vertex p = L) (h : ∀ n < a, IsZero (L.obj.X n))
      (f : ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj L.obj ⟶ K)
      (hf : ∀ n ≥ a, IsIso (homologyMap f n)) :
      ∃ (p : M.toSSet _⦋0⦌) (f : M.complex p ⟶ K), (∀ n < a, IsZero ((M.vertex p).obj.X n)) ∧
        ∀ n ≥ a, IsIso (homologyMap f n) := by
    subst hL
    exact ⟨p, f, h, hf⟩
  exact key _ hp h f hf

/-- Every object `x` receives an edge from an object whose complex vanishes in negative degrees,
such that the edge is an isomorphism on homology in nonnegative degrees. -/
theorem exists_edge_isIso_homologyMap (x : M.toSSet _⦋0⦌) :
    ∃ (p : M.toSSet _⦋0⦌) (E : M.toSSet.Edge p x), (∀ n < 0, IsZero ((M.vertex p).obj.X n)) ∧
      ∀ n ≥ 0, IsIso (homologyMap (complexMap E) n) := by
  obtain ⟨p, f, hp, hf⟩ := M.exists_vertex_isIso_homologyMap (M.complex x) 0
  obtain ⟨E, hE⟩ := M.exists_edge_complexMap_eq f
  exact ⟨p, E, hp, hE ▸ hf⟩

/-- If the homology of `x` vanishes below degree `a`, then `x` is isomorphic in the homotopy
category to an object whose complex vanishes below degree `a`. -/
theorem exists_iso_of_isZero_homology_of_lt {x : M.toSSet _⦋0⦌} {a : ℤ}
    (hx : ∀ n < a, IsZero ((M.complex x).homology n)) :
    ∃ p : M.toSSet _⦋0⦌, (∀ n < a, IsZero ((M.vertex p).obj.X n)) ∧
      Nonempty (SSet.HomotopyCategory.mk p ≅ SSet.HomotopyCategory.mk x) := by
  obtain ⟨p, f, hp, hf⟩ := M.exists_vertex_isIso_homologyMap (M.complex x) a
  obtain ⟨E, rfl⟩ := M.exists_edge_complexMap_eq f
  have := isIso_homMk_of_isIso_homologyMap E fun n => by
    obtain hn | hn := lt_or_ge n a
    · exact (isZero_homology_of_isZero (hp n hn)).isIso (hx n hn) _
    · exact hf n hn
  exact ⟨p, hp, ⟨asIso (homMk E)⟩⟩

/-- If the homology of `x` vanishes in negative degrees, then `x` is isomorphic in the homotopy
category to an object whose complex vanishes in negative degrees. -/
theorem exists_iso_of_isZero_homology {x : M.toSSet _⦋0⦌}
    (hx : ∀ n < 0, IsZero ((M.complex x).homology n)) :
    ∃ p : M.toSSet _⦋0⦌, (∀ n < 0, IsZero ((M.vertex p).obj.X n)) ∧
      Nonempty (SSet.HomotopyCategory.mk p ≅ SSet.HomotopyCategory.mk x) :=
  exists_iso_of_isZero_homology_of_lt hx

end HigherAlgebra.DGCategory.NerveModel
