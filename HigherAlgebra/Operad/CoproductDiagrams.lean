module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter3.CocartesianSliceExponentials
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Coproduct diagrams over finite pointed sets

Higher Algebra, Construction 2.4.3.1, p. 297. A simplex of the family over a
base simplex is a diagram on its pullback of the nerve of Γ∗. The first factor
is the parameter, and the second supplies a single ordinary input. The target
can be any simplicial set. The fibers in Remark 2.4.3.2 and the operad in
Proposition 2.4.3.3 use this same projection.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory.CocartesianSliceExponentials

universe u

namespace HigherAlgebra

namespace FinitePointed

/-- An object of Γ∗ is a finite pointed set with one distinguished non-basepoint. -/
def ChosenInput : Type u := Σ M : FinitePointed.{u}, ULift.{u} (Fin M.arity)

namespace ChosenInput

/-- A morphism sends the distinguished input to the distinguished input. -/
instance : SmallCategory ChosenInput.{u} where
  Hom A B := {α : A.1 ⟶ B.1 // α.toFun (some A.2) = some B.2}
  id _ := ⟨𝟙 _, rfl⟩
  comp {A B D} f g := ⟨f.1 ≫ g.1, by
    change g.1.toFun (f.1.toFun (some A.2)) = some D.2
    rw [f.2, g.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- Forget the input, retaining the pointed set and the actual pointed map. -/
def projection : ChosenInput.{u} ⥤ FinitePointed.{u} where
  obj A := A.1
  map f := f.1

end ChosenInput

end FinitePointed

namespace Operad.CoproductDiagrams

open FinitePointed.ChosenInput

noncomputable section

variable {C D K L : SSet.{u}}

/-- The family C∐ with its structure map to the nerve of finite pointed sets. -/
abbrev family (C : SSet.{u}) : Over FinitePointed.nerve.{u} :=
  exponential (nerveMap projection) C

/-- Apply a map of simplicial sets to all values in the family. -/
def map (q : C ⟶ D) : family C ⟶ family D :=
  postcomposeOver (nerveMap projection) q

/-- Construction 2.4.3.1. Classify maps over the base by ordinary simplicial maps,
with the two factors of the pullback in the order K, N(Γ∗). -/
def classify (k : K ⟶ FinitePointed.nerve.{u}) (C : SSet.{u}) :
    (Over.mk k ⟶ family C) ≃ (pullback k (nerveMap projection) ⟶ C) :=
  (transposeEquiv _ _ _).trans
    (Iso.homCongr (pullbackSymmetry _ _) (Iso.refl _))

variable {k : K ⟶ FinitePointed.nerve.{u}} {l : L ⟶ FinitePointed.nerve.{u}}

/-- Restrict the parameter along the given triangle, retaining the chosen input. -/
def restrict (i : Over.mk k ⟶ Over.mk l) :
    pullback k (nerveMap projection) ⟶ pullback l (nerveMap projection) :=
  pullback.lift (pullback.fst _ _ ≫ i.left) (pullback.snd _ _)
    (by
      have hi : i.left ≫ l = k := Over.w i
      rw [Category.assoc, hi, pullback.condition])

/-- Naturality in the parameter over the nerve of finite pointed sets. -/
theorem classify_precomp (i : Over.mk k ⟶ Over.mk l) (F : Over.mk l ⟶ family C) :
    classify k C (i ≫ F) = restrict i ≫ classify l C F := by
  let p := nerveMap projection.{u}
  change (pullbackSymmetry k p).hom ≫ transposeEquiv p k C (i ≫ F) =
    restrict i ≫ (pullbackSymmetry l p).hom ≫ transposeEquiv p l C F
  rw [transposeEquiv_precompose, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, Over.whiskerLeft_left_fst]
    simp [restrict, p]
  · rw [Category.assoc, Over.whiskerLeft_left_snd]
    simp [restrict, p]

/-- Naturality in the simplicial set of values. -/
theorem classify_postcomp (F : Over.mk k ⟶ family C) (q : C ⟶ D) :
    classify k D (F ≫ map q) = classify k C F ≫ q := by
  let p := nerveMap projection.{u}
  change (pullbackSymmetry k p).hom ≫ transposeEquiv p k D (F ≫ postcomposeOver p q) =
    ((pullbackSymmetry k p).hom ≫ transposeEquiv p k C F) ≫ q
  rw [transposeEquiv_postcompose, Category.assoc]

/-- The universal diagram on the pullback of the family itself. -/
def evaluation (C : SSet.{u}) : pullback (family C).hom (nerveMap projection) ⟶ C :=
  classify (family C).hom C (𝟙 (family C))

/-- Recover every classified diagram by restricting the universal one. -/
theorem classify_eq_restrict (F : Over.mk k ⟶ family C) :
    classify k C F = restrict (l := (family C).hom) F ≫ evaluation C := by
  exact (congrArg (classify k C) (Category.comp_id F).symm).trans
    (classify_precomp (l := (family C).hom) F (𝟙 (family C)))

/-- Every diagram is obtained from the universal diagram by a unique map over the base. -/
theorem existsUnique_classifying (k : K ⟶ FinitePointed.nerve.{u})
    (F : pullback k (nerveMap projection) ⟶ C) :
    ∃! g : Over.mk k ⟶ family C, restrict (l := (family C).hom) g ≫ evaluation C = F := by
  simp only [← classify_eq_restrict]
  refine ⟨(classify k C).symm F, (classify k C).apply_symm_apply F, ?_⟩
  intro g hg
  exact (classify k C).injective (hg.trans ((classify k C).apply_symm_apply F).symm)

end

end Operad.CoproductDiagrams

end HigherAlgebra
