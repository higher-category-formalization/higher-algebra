module

public import HigherAlgebra.Stable.FiberSequences
public import HigherAlgebra.Stable.ShiftFunctors
public import HigherAlgebra.Stable.Triangulated
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Stable.SuspensionUnit
import HigherAlgebra.Triangulated.GivenShift
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories

/-!
# The triangulated homotopy category for a given shift

Let `C` be a stable quasicategory with a functorial choice `σ` of suspension squares. Let the
integers act on the homotopy category by shifts, and let `e` be an isomorphism from the shift by one
to the suspension functor. We show that the homotopy category is a triangulated category in
Mathlib's sense with this shift. Its distinguished triangles are the cofiber sequences with their
boundary maps, transported along `e`. The shift by `n` is isomorphic to the `n`th power of the
suspension functor. A functor to an abelian category which sends fiber sequences to exact sequences
is a homological functor.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
open HigherToposTheory HigherAlgebra.Limits HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk objEquiv)
open scoped Simplicial ZeroObject

universe v w u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} {σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

/-- A cofiber sequence which represents `f` and `g` gives a fiber sequence of edges. -/
theorem _root_.HigherAlgebra.Pointed.RepresentsCofiberSequence.exists_hasFiberSequence
    (hC : IsStable C) {A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {X Y Z : C _⦋0⦌} {f : mk X ⟶ mk Y}
    {g : mk Y ⟶ mk Z} (h : RepresentsCofiberSequence A f g) :
    ∃ (a : Edge X Y) (b : Edge Y Z), homMk a = f ∧ homMk b = g ∧ HasFiberSequence a b := by
  obtain ⟨hA, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩ := h
  obtain ⟨a', p, b', q, hs⟩ := exists_isSquareWithSides A
  have ea : a.edge = a'.edge := SSet.yonedaEquiv.symm.injective (ha.trans hs.left.symm)
  have eb : b.edge = b'.edge := SSet.yonedaEquiv.symm.injective (hb.trans hs.bottom.symm)
  obtain rfl := (a'.src_eq.symm.trans (congrArg _ ea.symm)).trans a.src_eq
  obtain rfl := (a'.tgt_eq.symm.trans (congrArg _ ea.symm)).trans a.tgt_eq
  obtain rfl := (b'.tgt_eq.symm.trans (congrArg _ eb.symm)).trans b.tgt_eq
  exact ⟨a, b, rfl, rfl, A, _, p, q, (hC.isFiberSequence_iff_isCofiberSequence A).2 hA,
    hs.of_edge_eq ea rfl eb rfl⟩

section Triangulation

variable [Preadditive C.HomotopyCategory] [HasZeroObject C.HomotopyCategory]
  [HasShift C.HomotopyCategory ℤ]

/-- The distinguished triangles of the homotopy category are the cofiber sequences with their
boundary maps for the suspension squares `σ`, transported along the isomorphism `e` from the shift
by one to the suspension functor. -/
@[expose] def IsSuspensionTriangulation
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
    [Pretriangulated C.HomotopyCategory] (σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (e : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)) : Prop :=
  ∀ (X Y Z : C.HomotopyCategory) (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ (mapHomotopyCategory (suspension σ)).obj X),
      IsTriangle σ f g h ↔ Triangle.mk f g (h ≫ e.inv.app X) ∈ distTriang C.HomotopyCategory

/-- Let `C` be a stable quasicategory. For every shift by the integers on the homotopy category and
every isomorphism `e` from the shift by one to the suspension functor, the homotopy category is a
triangulated category whose triangles come from the cofiber sequences. -/
theorem IsStable.exists_isSuspensionTriangulation [C.Quasicategory] (hC : IsStable C)
    [HasFiniteProducts C.HomotopyCategory] (hσ : IsSuspensionSection σ)
    (e : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)) :
    ∃ (_ : ∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive)
      (_ : Pretriangulated C.HomotopyCategory),
      IsTriangulated C.HomotopyCategory ∧ IsSuspensionTriangulation σ e := by
  have := hC.isEquivalence_mapHomotopyCategory_suspension hσ
  have : HasBinaryBiproducts C.HomotopyCategory := .of_hasBinaryProducts
  exact (hC.triangulationAxioms hσ).exists_isTriangulated e

variable [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory] {A : Type w} [Category.{v} A] [Abelian A]

/-- A functor from the homotopy category to an abelian category is homological if it sends the fiber
sequences of `C` to exact sequences. -/
theorem IsSuspensionTriangulation.isHomological (hC : IsStable C)
    {e : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)}
    (H : IsSuspensionTriangulation σ e) (G : C.HomotopyCategory ⥤ A)
    (hG : ∀ {a x b : C _⦋0⦌} {f : Edge a x} {g : Edge x b}, HasFiberSequence f g →
      (ComposableArrows.mk₂ (G.map (homMk f)) (G.map (homMk g))).Exact) :
    G.IsHomological := by
  have key (T : Triangle C.HomotopyCategory) (hT : T ∈ distTriang C.HomotopyCategory) :
      ∃ w : G.map T.mor₁ ≫ G.map T.mor₂ = 0, (ShortComplex.mk _ _ w).Exact := by
    obtain ⟨X, Y, Z, f, g, h⟩ := T
    obtain ⟨A, hA, -⟩ := (H X Y Z f g (h ≫ e.hom.app _)).2 (by
      rwa [Category.assoc, Iso.hom_inv_id_app, Category.comp_id])
    obtain ⟨a, b, rfl, rfl, hab⟩ := hA.exists_hasFiberSequence hC
    exact ⟨(hG hab).zero 0, (hG hab).exact 0⟩
  have hz : G.map (0 : (0 : C.HomotopyCategory) ⟶ 0) = 0 := by
    obtain ⟨w, -⟩ := key _ (contractible_distinguished (0 : C.HomotopyCategory))
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) (G.map_id _).symm).trans w)
  have : G.PreservesZeroMorphisms := ⟨fun X Y ↦ by
    rw [show (0 : X ⟶ Y) = (0 : X ⟶ 0) ≫ (0 : (0 : C.HomotopyCategory) ⟶ 0) ≫
      (0 : 0 ⟶ Y) by simp, G.map_comp, G.map_comp, hz]
    simp⟩
  exact ⟨fun T hT ↦ (key T hT).choose_spec⟩

end Triangulation

/-- The functors `G n` are isomorphic to the shifts by `n`, if they add up and `G 1` is the shift by
one. -/
private theorem nonempty_iso_shiftFunctor {D : Type*} [Category* D] [HasShift D ℤ] (G : ℤ → D ⥤ D)
    (h₀ : Nonempty (𝟭 D ≅ G 0)) (h₁ : Nonempty (CategoryTheory.shiftFunctor D (1 : ℤ) ≅ G 1))
    (h : ∀ m n, Nonempty (G m ⋙ G n ≅ G (m + n))) (n : ℤ) :
    Nonempty (CategoryTheory.shiftFunctor D n ≅ G n) := by
  obtain ⟨i₀⟩ := h₀
  obtain ⟨i₁⟩ := h₁
  induction n using Int.induction_on with
  | zero => exact ⟨shiftFunctorZero D ℤ ≪≫ i₀⟩
  | succ n ih =>
    obtain ⟨i⟩ := ih
    obtain ⟨j⟩ := h n 1
    exact ⟨shiftFunctorAdd D _ _ ≪≫ Functor.isoWhiskerRight i _ ≪≫ Functor.isoWhiskerLeft _ i₁ ≪≫ j⟩
  | pred n ih =>
    obtain ⟨i⟩ := ih
    obtain ⟨j⟩ := h (-n - 1) 1
    rw [sub_add_cancel] at j
    exact ⟨shiftFunctorAdd' D _ (-1) _ rfl ≪≫ Functor.isoWhiskerRight (i ≪≫ j.symm ≪≫
      Functor.isoWhiskerLeft _ i₁.symm) _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ ((shiftFunctorAdd' D (1 : ℤ) (-1) 0 (by simp)).symm ≪≫
          shiftFunctorZero D ℤ) ≪≫ Functor.rightUnitor _⟩

/-- If the shift by one is isomorphic to the suspension functor, then the shift by `n` is isomorphic
to the `n`th power of the suspension functor. For `n < 0` this is a power of the loop functor. -/
theorem IsStable.nonempty_shiftFunctor_iso [C.Quasicategory] (hC : IsStable C)
    (hσ : IsSuspensionSection σ) (hτ : IsLoopSection τ) [HasShift C.HomotopyCategory ℤ]
    (e : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)) (n : ℤ) :
    Nonempty (CategoryTheory.shiftFunctor C.HomotopyCategory n ≅
      mapHomotopyCategory (shiftFunctor σ τ n)) :=
  nonempty_iso_shiftFunctor (fun n ↦ mapHomotopyCategory (shiftFunctor σ τ n))
    ⟨(eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id C))).symm⟩
    ⟨e ≪≫ eqToIso (by rw [shiftFunctor, functorZPow_one])⟩
    (hC.nonempty_mapHomotopyCategory_shiftFunctor_iso hσ hτ) n

end HigherAlgebra.Stable
