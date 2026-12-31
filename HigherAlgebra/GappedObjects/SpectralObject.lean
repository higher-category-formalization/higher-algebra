module

public import HigherAlgebra.GappedObjects.BoundaryMaps
public import HigherAlgebra.Stable.Pretriangulated
public import HigherAlgebra.Triangulated.SpectralObjectHomology
public import Mathlib.CategoryTheory.Triangulated.SpectralObject
import HigherToposTheory.Chapter5.WellOrderedDiagrams
import HigherToposTheory.Chapter7.CohomologyProductFunctoriality

/-!
# The spectral object of a gapped object

Let `F` be a gapped object with values `F (i, j)` in a stable quasicategory `C`. For `i ≤ j ≤ k`
the values `F (i, j) ⟶ F (i, k) ⟶ F (j, k)` with the boundary map form a distinguished triangle of
the homotopy category. The boundary maps are natural in the triple. So the values of `F` form a
spectral object in the triangulated homotopy category, in the sense of Verdier.

The spectral object is defined for given boundary maps and a given isomorphism from the shift by one
to the suspension functor, so its connecting maps are known by definition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory Opposite
open HigherToposTheory HigherAlgebra.Pointed HigherAlgebra.Quasicategories HigherAlgebra.Stable
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra

/-- An arrow `i ⟶ j` of a partially ordered set as a pair `i ≤ j`. -/
@[simps]
def OrderedPairs.ofArrow (I : Type u) [PartialOrder I] : ComposableArrows I 1 ⥤ OrderedPairs I where
  obj D := ⟨(D.obj 0, D.obj 1), leOfHom (D.map' 0 1)⟩
  map φ := homOfLE ⟨leOfHom (φ.app 0), leOfHom (φ.app 1)⟩

namespace GappedObjects

variable {I : Type u} [PartialOrder I] {C : SSet.{u}} [C.Quasicategory]
  {F : nerve (OrderedPairs I) ⟶ C} {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

/-- The morphisms between the values of a functor on pairs are compatible with composition. -/
theorem valueHom_comp (F : nerve (OrderedPairs I) ⟶ C) {p q r : OrderedPairs I} (h : p ≤ q)
    (h' : q ≤ r) : valueHom F (h.trans h') = valueHom F h ≫ valueHom F h' :=
  (CohomologyProductFunctoriality.homotopyCategoryFunctor F).map_comp (homOfLE h) (homOfLE h')

/-- The values of a functor on pairs, as a functor to the homotopy category. -/
@[simps]
def valueFunctor (F : nerve (OrderedPairs I) ⟶ C) : OrderedPairs I ⥤ C.HomotopyCategory where
  obj p := mk (F.app _ (nerveEquiv.symm p))
  map f := valueHom F (leOfHom f)
  map_id p := valueHom_refl F p
  map_comp f g := valueHom_comp F (leOfHom f) (leOfHom g)

omit [C.Quasicategory] in
/-- The maps `F (i, j) ⟶ F (i, k) ⟶ F (j, k)` are represented by the cofiber sequence of
`i ≤ j ≤ k`. -/
theorem IsGapped.representsCofiberSequence (hF : IsGapped F) {i j k : I} (hij : i ≤ j)
    (hjk : j ≤ k) : RepresentsCofiberSequence (cornerSquare F hij hjk)
      (valueHom F (p := ⟨(i, j), hij⟩) (q := ⟨(i, k), hij.trans hjk⟩) ⟨le_rfl, hjk⟩)
      (valueHom F (p := ⟨(i, k), hij.trans hjk⟩) (q := ⟨(j, k), hjk⟩) ⟨hij, le_rfl⟩) := by
  refine ⟨(isGapped_iff_isCofiberSequence F).1 hF i j k hij hjk, ⟨_, ?_, rfl⟩, ⟨_, ?_, rfl⟩⟩ <;>
  · refine (SSet.yonedaEquiv_symm_comp _ F).symm.trans ?_
    first | rw [squareTopEdge] | rw [squareRightEdge]
    rw [cornerSquare_eq, ← Category.assoc]
    refine congrArg (· ≫ F) (nerve_hom_ext_of_vertices fun x ↦ ?_)
    obtain ⟨b, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases b <;> rfl

variable [Preadditive C.HomotopyCategory] [HasZeroObject C.HomotopyCategory]
  [HasShift C.HomotopyCategory ℤ] [∀ n : ℤ, (shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory]
  {e : shiftFunctor C.HomotopyCategory (1 : ℤ) ≅ mapHomotopyCategory (suspension σ)}

/-- The spectral object of a gapped object `F` with boundary maps `d`. Its value at `i ≤ j` is
`F (i, j)`, and its connecting maps are the maps `d` followed by the inverse of `e`. The map `d a b`
is given for all pairs `a` and `b` such that the second entry of `a` is equal to the first entry of
`b`. -/
noncomputable def IsGapped.spectralObject (hF : IsGapped F) (hσ : IsSuspensionSection σ)
    (H : IsSuspensionTriangulation σ e)
    (d : ∀ a b : OrderedPairs I, a.1.2 = b.1.1 → (mk (F.app _ (nerveEquiv.symm b)) ⟶
      (mapHomotopyCategory (suspension σ)).obj (mk (F.app _ (nerveEquiv.symm a)))))
    (hd : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
      IsBoundary σ F hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl)) :
    Triangulated.SpectralObject C.HomotopyCategory I where
  ω₁ := OrderedPairs.ofArrow I ⋙ valueFunctor F
  δ' :=
    { app D := d ⟨(D.obj 0, D.obj 1), leOfHom (D.map' 0 1)⟩ ⟨(D.obj 1, D.obj 2),
        leOfHom (D.map' 1 2)⟩ rfl ≫ e.inv.app _
      naturality D D' φ := by
        have h := hF.valueHom_comp_eq hσ (leOfHom (φ.app 0)) (leOfHom (φ.app 1))
          (leOfHom (φ.app 2)) (hd (leOfHom (D.map' 0 1)) (leOfHom (D.map' 1 2)))
          (hd (leOfHom (D'.map' 0 1)) (leOfHom (D'.map' 1 2)))
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv.app _) h).trans ?_)
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        exact congrArg (_ ≫ ·) (e.inv.naturality _) }
  distinguished' D := (H _ _ _ _ _ _).1 ⟨_, hF.representsCofiberSequence _ _, hd _ _⟩

variable (hF : IsGapped F) (hσ : IsSuspensionSection σ) (H : IsSuspensionTriangulation σ e)
  {d : ∀ a b : OrderedPairs I, a.1.2 = b.1.1 → (mk (F.app _ (nerveEquiv.symm b)) ⟶
    (mapHomotopyCategory (suspension σ)).obj (mk (F.app _ (nerveEquiv.symm a))))}
  (hd : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
    IsBoundary σ F hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl))
  {i j j' k : I} (hij : i ≤ j) (hjk : j' ≤ k) (h : j = j')

/-- The connecting maps of the spectral object are the given boundary maps. -/
theorem IsGapped.spectralObject_connecting :
    (hF.spectralObject hσ H d hd).connecting hij hjk h =
      d ⟨(i, j), hij⟩ ⟨(j', k), hjk⟩ h ≫ e.inv.app _ := by
  subst h
  exact Triangulated.SpectralObject.connecting_rfl _ _ _

/-- The connecting maps of the homology of the spectral object are the images of the shifted
boundary maps, up to the identification of the shifts. -/
theorem IsGapped.homology_spectralObject_connecting {A : Type*} [Category* A] [Abelian A]
    (G : C.HomotopyCategory ⥤ A) [G.IsHomological] (n n' : ℤ) (hn : n + 1 = n') :
    ((hF.spectralObject hσ H d hd).homology G).connecting hij hjk h n n' hn =
      G.map ((d ⟨(i, j), hij⟩ ⟨(j', k), hjk⟩ h ≫ e.inv.app _)⟦n⟧') ≫
        G.map ((shiftFunctorAdd' C.HomotopyCategory (1 : ℤ) n n' (by lia)).inv.app _) := by
  rw [Triangulated.SpectralObject.homology_connecting, hF.spectralObject_connecting hσ H hd]
  exact G.map_comp _ _

/-- For a monotone map `s` from the integers to `I`, a map between two objects on a page of the
homological spectral sequence is the differential exactly when it is compatible with the images of
the shifted boundary maps. -/
theorem IsGapped.isImageDifferential_iff {A : Type*} [Category* A] [Abelian A]
    (G : C.HomotopyCategory ⥤ A) [G.IsHomological] (s : ℤ →o I) {r : ℤ} (hr : 1 ≤ r)
    {p q p' q' : ℤ} (hp : p' = p - r) (hq : q' = q + r - 1) {x} :
    let X := (hF.spectralObject hσ H d hd).homology G
    let c (a b : OrderedPairs I) (h : a.1.2 = b.1.1) :=
      G.map ((d a b h ≫ e.inv.app _)⟦-(p + q)⟧') ≫
        G.map ((shiftFunctorAdd' C.HomotopyCategory 1 (-(p + q)) (-(p' + q')) (by lia)).inv.app
          (mk (F.app _ (nerveEquiv.symm a))))
    X.IsImageDifferential s hr hp hq x ↔
      Limits.factorThruImage (X.transition s r hr p q) ≫ x =
          c ⟨(s (p' - r), s p'), s.monotone (by lia)⟩ ⟨(s (p - r), s p), s.monotone (by lia)⟩
            (congrArg s hp) ≫ Limits.factorThruImage (X.transition s r hr p' q') ∧
        x ≫ Limits.image.ι (X.transition s r hr p' q') =
          Limits.image.ι (X.transition s r hr p q) ≫
            c ⟨(s (p' - 1), s (p' + r - 1)), s.monotone (by lia)⟩
              ⟨(s (p - 1), s (p + r - 1)), s.monotone (by lia)⟩ (congrArg s (by lia)) := by
  intro X c
  have h₁ := hF.homology_spectralObject_connecting hσ H hd (s.monotone (show p' - r ≤ p' by lia))
    (s.monotone (show p - r ≤ p by lia)) (congrArg s hp) G (-(p + q)) (-(p' + q')) (by lia)
  have h₂ := hF.homology_spectralObject_connecting hσ H hd
    (s.monotone (show p' - 1 ≤ p' + r - 1 by lia)) (s.monotone (show p - 1 ≤ p + r - 1 by lia))
    (congrArg s (show p' + r - 1 = p - 1 by lia)) G (-(p + q)) (-(p' + q')) (by lia)
  exact and_congr (Eq.congr_right (congrArg (· ≫ _) h₁)) (Eq.congr_right (congrArg (_ ≫ ·) h₂))

end GappedObjects

end HigherAlgebra
