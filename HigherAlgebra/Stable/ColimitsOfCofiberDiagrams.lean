module

public import HigherAlgebra.Nerve.SmallKanExtensions
public import HigherAlgebra.Nerve.SmallNerveProducts
public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Limits.InitialPart
import HigherAlgebra.Limits.ProductDiagrams
import HigherAlgebra.Stable.ColimitsOfCofiberSequences

/-!
# Kan extensions of diagrams of cofiber sequences

Let `B` be a map from the nerve of `J × (Fin 2 × Fin 2)` to a stable quasicategory such that the
square at each object of `J` is a cofiber sequence. So `B` consists of three functors on `J` with
cofiber sequences `B₀₀ a ⟶ B₁₀ a ⟶ B₁₁ a`, and of a functor `B₀₁` whose values are zero objects.

Let `P` be a property of the objects of `J`, and suppose that `B₀₀` satisfies the left Kan extension
condition from `P` at an object `d`. Then `B₁₀` satisfies it at `d` if and only if `B₁₁` does
(`isLeftKanAt_middle_iff`). A functor whose values are zero objects always satisfies it
(`isLeftKanAt_of_isZero`).

The condition says that a cone over the arrows to `d` is a colimit cone. The restriction of `B` to
this cone is a family of cofiber sequences, so the first statement follows from the statement on
colimit cones and cofiber sequences.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherAlgebra.SimplicialSet
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.FullInclusionKanExtension
open LeanFormalizations.Quasicategories (IsZero)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Stable

variable {J : Type} [SmallCategory J] {C : SSet.{u}} [C.Quasicategory]
  {B : smallNerve.{u} (J × (Fin 2 × Fin 2)) ⟶ C} {P : ObjectProperty J} {d : J}

/-- The cone over the arrows to `d` from objects with the property `P`. -/
private noncomputable abbrev cone (P : ObjectProperty J) (d : J) :=
  inducedCommaCone (smallProperty.{u} P) (𝟙 (smallNerve.{u} J))
    (nerveVertex (AsSmall.up.obj d : AsSmall.{u} J))

/-- The squares of `B` over the arrows to `d`. -/
private noncomputable abbrev family (B : smallNerve.{u} (J × (Fin 2 × Fin 2)) ⟶ C)
    (P : ObjectProperty J) (d : J) :=
  cone.{u} P d ▷ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≫ _ ◁ squareIso.hom ≫ (smallNerveProdIso _ _).hom ≫ B

omit [C.Quasicategory] in
private theorem sliceLeft_family (i j : Fin 2) :
    sliceLeft (family B P d) (squareShapeVertex i j) =
      cone P d ≫ smallNerveMap (inclusionAt J (i, j)) ≫ B := rfl

omit [C.Quasicategory] in
private theorem isLeftKanAt_iff (p : Fin 2 × Fin 2) :
    IsLeftKanAt P (smallNerveMap (inclusionAt J p) ≫ B) d ↔
      IsColimitConeAt (simplicialJoinInr _ _)
        (sliceLeft (family B P d) (squareShapeVertex p.1 p.2)) := by
  rw [sliceLeft_family, isColimitConeAt_simplicialJoinInr_iff]
  exact Iff.rfl

omit [C.Quasicategory] in
private theorem isCofiberSequence_family (hB : ∀ a, IsCofiberSequence (squareInclusion a ≫ B)) (x) :
    IsCofiberSequence (sliceRight (family B P d) x) := by
  obtain ⟨a, ha⟩ := nerveVertex_surjective ((cone P d).app _ x)
  rw [family, ← tensorHom_id, sliceRight_tensorHom_comp, Category.id_comp, ← ha]
  exact hB (ULift.down a)

/-- Let `B` be a diagram of cofiber sequences in a stable quasicategory. If the first objects of the
sequences satisfy the left Kan extension condition at `d`, then the second objects do if and only if
the third objects do. -/
theorem isLeftKanAt_middle_iff (hC : IsStable C)
    (hB : ∀ a, IsCofiberSequence (squareInclusion a ≫ B))
    (h : IsLeftKanAt P (smallNerveMap (inclusionAt J (0, 0)) ≫ B) d) :
    IsLeftKanAt P (smallNerveMap (inclusionAt J (1, 0)) ≫ B) d ↔
      IsLeftKanAt P (smallNerveMap (inclusionAt J (1, 1)) ≫ B) d := by
  rw [isLeftKanAt_iff] at h ⊢
  rw [isLeftKanAt_iff]
  exact isColimitConeAt_middle_iff hC (isRightConePoint_simplicialJoinInr _) _
    (isCofiberSequence_family hB) h

/-- A diagram of zero objects is a left Kan extension of each of its restrictions. -/
theorem isLeftKanAt_of_isZero {F : smallNerve.{u} J ⟶ C}
    (h : ∀ a : J, IsZero C (F.app _ (nerveVertex (AsSmall.up.obj a)))) :
    IsLeftKanAt P F d := by
  rw [IsLeftKanAt, ← isColimitConeAt_simplicialJoinInr_iff]
  refine isColimitConeAt_of_forall_isInitial (isRightConePoint_simplicialJoinInr _) _ fun x ↦ ?_
  obtain ⟨a, ha⟩ := nerveVertex_surjective ((cone P d).app _ x)
  have := (h (ULift.down a)).1
  exact (congrArg (fun z ↦ LeanFormalizations.Quasicategories.IsInitial C (F.app _ z)) ha).mp this

end HigherAlgebra.Stable
