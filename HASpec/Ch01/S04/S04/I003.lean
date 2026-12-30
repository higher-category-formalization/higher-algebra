module

public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import LeanFormalizations.Quasicategories.StableQuasicategories
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Triangulated.Triangulated

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HigherToposTheory
open LeanFormalizations.Quasicategories (IsStableQuasicategory)

universe u

/-- Higher Algebra, Remark 1.4.4.3 (p. 156). A stable ∞-category is compactly generated
exactly when its homotopy category is locally small, has small coproducts and has a
small family of compact objects jointly detecting zero objects. Compactness is the
finite subcoproduct test of 1.4.4.1(3).

The same ordinary criterion makes sense for a triangulated category without any
chosen enhancement. The second equivalence gives its formulation by vanishing of
maps out of all shifts. The family may be enlarged by shifts, so the witnesses
to the two conditions need not be the same. -/
@[expose] public def HASpec.triangulatedCompactGeneration : Prop :=
  let Compact {D : Type (u + 1)} [Category.{u + 1} D] (X : D) : Prop :=
    ∀ (J : Type (u + 1)) [Small.{u} J] (Y : J → D) (c : Cofan Y),
      Nonempty (IsColimit c) → ∀ f : X ⟶ c.pt,
        ∃ (s : Finset J) (d : Cofan (fun j : ↥s ↦ Y j.val)) (hd : IsColimit d)
          (g : X ⟶ d.pt), g ≫ Cofan.IsColimit.desc hd (fun j ↦ c.inj j.val) = f
  let Generated (D : Type (u + 1)) [Category.{u + 1} D] : Prop :=
    LocallySmall.{u} D ∧ HasCoproducts.{u} D ∧
      ∃ (I : Type u) (G : I → D), (∀ i, Compact (G i)) ∧
        ∀ Y : D, (∀ i, Nonempty (Unique (G i ⟶ Y))) → IsZero Y
  (∀ (C : SSet.{u + 1}) [C.Quasicategory], IsStableQuasicategory C →
    (IsCompactlyGeneratedQuasicategory.{u, u + 1} C ↔ Generated C.HomotopyCategory)) ∧
  ∀ (D : Type (u + 1)) [Category.{u + 1} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D],
    Generated D ↔
      LocallySmall.{u} D ∧ HasCoproducts.{u} D ∧
        ∃ (I : Type u) (G : I → D), (∀ i, Compact (G i)) ∧
          ∀ Y : D, (∀ (i : I) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Y), f = 0) → IsZero Y
