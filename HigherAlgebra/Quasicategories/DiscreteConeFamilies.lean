module

public import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import HigherAlgebra.Limits.ProductDiagrams
-- The private theorem `exists_coneOfCylinders` makes a cone from a family of cylinders.
import all HigherAlgebra.Operad.StrictConcatenation

/-!
# Families of cones over discrete diagrams

A family of cones over a discrete diagram, with parameters in a simplicial set `T`, is the same as
a family of maps `T ⊗ Δ[1] ⟶ X` with a common restriction to the start of the cylinder. We describe
the restrictions of the cylinders and the members of the family.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CategoryTheory.SemiCartesianMonoidalCategory (snd)
open CategoryTheory.CartesianMonoidalCategory (lift)
open HigherAlgebra.Limits (transpose transpose_bijective comp_transpose)
open HigherToposTheory (simplicialLeftCone simplicialLeftConePoint simplicialLeftConeDiagram)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory.DiscreteConeFamilies

noncomputable section

variable {J : Type u} {T T' X Y : SSet.{u}}

/-- The family of cone points. -/
def apex (l : simplicialLeftCone (nerve (Discrete J)) ⊗ T ⟶ X) : T ⟶ X :=
  lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫ simplicialLeftConePoint.app _ ▷ T ≫ l

/-- The cylinder given by one of the edges out of the cone point. -/
def cylinder (l : simplicialLeftCone (nerve (Discrete J)) ⊗ T ⟶ X) (i : J) : T ⊗ Δ[1] ⟶ X :=
  (β_ T Δ[1]).hom ≫ discreteConeLeg i ▷ T ≫ l

@[reassoc]
private theorem lift_point : lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫ snd Δ[0] T = 𝟙 T :=
  CartesianMonoidalCategory.lift_snd _ _

@[reassoc]
private theorem snd_point :
    snd Δ[0] T ≫ lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) = 𝟙 (Δ[0] ⊗ T) := by
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [Category.assoc, lift_point, Category.id_comp, Category.comp_id]

private theorem point_whiskerRight (l : simplicialLeftCone (nerve (Discrete J)) ⊗ T ⟶ X) :
    simplicialLeftConePoint.app _ ▷ T ≫ l = snd Δ[0] T ≫ apex l :=
  (snd_point_assoc _).symm

@[reassoc]
private theorem snd_ι₀ : snd Δ[0] T ≫ ι₀ ≫ (β_ T Δ[1]).hom = stdSimplex.δ (1 : Fin 2) ▷ T := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.braiding_hom_fst, ι₀_snd,
      CartesianMonoidalCategory.whiskerRight_fst, stdSimplex.δ_one_eq_const, SSet.comp_const,
      SSet.comp_const]
  · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.braiding_hom_snd, ι₀_fst,
      CartesianMonoidalCategory.whiskerRight_snd, Category.comp_id]

@[reassoc]
private theorem snd_ι₁ : snd Δ[0] T ≫ ι₁ ≫ (β_ T Δ[1]).hom = stdSimplex.δ (0 : Fin 2) ▷ T := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.braiding_hom_fst, ι₁_snd,
      CartesianMonoidalCategory.whiskerRight_fst, stdSimplex.δ_zero_eq_const, SSet.comp_const,
      SSet.comp_const]
  · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.braiding_hom_snd, ι₁_fst,
      CartesianMonoidalCategory.whiskerRight_snd, Category.comp_id]

private theorem discrete_hom_ext {Z : SSet.{u}} {f f' : nerve (Discrete J) ⟶ Z}
    (h : ∀ i, discreteVertex i ≫ f = discreteVertex i ≫ f') : f = f' :=
  Cofan.IsColimit.hom_ext (nonempty_isColimit_discreteVertex J).some _ _ h

/-- Cylinders with a common start come from a family of cones. -/
theorem exists_cone (W : T ⟶ X) (H : J → (T ⊗ Δ[1] ⟶ X)) (h : ∀ i, ι₀ ≫ H i = W) :
    ∃ l : simplicialLeftCone (nerve (Discrete J)) ⊗ T ⟶ X, apex l = W ∧
      ∀ i, cylinder l i = H i := by
  obtain ⟨l, hl, hl'⟩ := Operad.StrictConcatenation.exists_coneOfCylinders W H h
  exact ⟨l, (congrArg (lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫ ·) hl).trans
    (lift_point_assoc W), hl'⟩

private theorem braiding_cylinder (l : simplicialLeftCone (nerve (Discrete J)) ⊗ T ⟶ X) (i : J) :
    (β_ Δ[1] T).hom ≫ cylinder l i = discreteConeLeg i ▷ T ≫ l :=
  SymmetricCategory.symmetry_assoc _ _ _

/-- A family of cones is determined by the cone points and the cylinders. -/
theorem cone_hom_ext {l l' : simplicialLeftCone (nerve (Discrete J)) ⊗ T ⟶ X}
    (h : apex l = apex l') (h' : ∀ i, cylinder l i = cylinder l' i) : l = l' := by
  have h₁ (i : J) : discreteConeLeg i ≫ transpose l = discreteConeLeg i ≫ transpose l' := by
    rw [comp_transpose, comp_transpose, ← braiding_cylinder, h', braiding_cylinder]
  obtain ⟨x, hx⟩ : ∃ x, simplicialLeftConePoint.app _ ≫ transpose l = SSet.const x :=
    ⟨yonedaEquiv (simplicialLeftConePoint.app _ ≫ transpose l),
      ((SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)).symm⟩
  have hx' : simplicialLeftConePoint.app _ ≫ transpose l' = SSet.const x := by
    rw [← hx, comp_transpose, comp_transpose]
    exact congrArg transpose ((point_whiskerRight l').trans
      ((congrArg (snd Δ[0] T ≫ ·) h.symm).trans (point_whiskerRight l).symm))
  have h₂ (i : J) : stdSimplex.δ 1 ≫ discreteConeLeg i ≫ transpose l = SSet.const x := by
    rw [← Category.assoc, δ_one_discreteConeLeg, hx]
  exact transpose_bijective.injective ((existsUnique_discreteCone x _ h₂).unique
    ⟨hx, fun _ ↦ rfl⟩ ⟨hx', fun i ↦ (h₁ i).symm⟩)

private theorem eq_of_snd {f g : T ⟶ X} (h : snd Δ[0] T ≫ f = snd Δ[0] T ≫ g) : f = g := by
  rw [← lift_point_assoc f, h, lift_point_assoc]

/-- The cylinders start at the cone points. -/
@[reassoc (attr := simp)]
theorem ι₀_cylinder (l : simplicialLeftCone (nerve (Discrete J)) ⊗ T ⟶ X) (i : J) :
    ι₀ ≫ cylinder l i = apex l := by
  refine eq_of_snd ?_
  refine .trans ?_ (point_whiskerRight l)
  rw [cylinder, snd_ι₀_assoc, ← comp_whiskerRight_assoc, δ_one_discreteConeLeg]

/-- The cylinders end at the values of the diagram. -/
theorem ι₁_cylinder (l : simplicialLeftCone (nerve (Discrete J)) ⊗ T ⟶ X) (i : J) :
    snd Δ[0] T ≫ ι₁ ≫ cylinder l i =
      discreteVertex i ▷ T ≫ simplicialLeftConeDiagram.app (nerve (Discrete J)) ▷ T ≫ l := by
  rw [cylinder, snd_ι₁_assoc, ← comp_whiskerRight_assoc, δ_zero_discreteConeLeg,
    comp_whiskerRight_assoc]

/-- The cone points of a family with new parameters. -/
theorem comp_apex (s : T' ⟶ T) (l : simplicialLeftCone (nerve (Discrete J)) ⊗ T ⟶ X) :
    apex (simplicialLeftCone (nerve (Discrete J)) ◁ s ≫ l) = s ≫ apex l := by
  refine eq_of_snd ((point_whiskerRight _).symm.trans ?_)
  rw [← whisker_exchange_assoc, point_whiskerRight]
  exact CartesianMonoidalCategory.whiskerLeft_snd_assoc _ _ _

/-- The cylinders of a family with new parameters. -/
theorem comp_cylinder (s : T' ⟶ T) (l : simplicialLeftCone (nerve (Discrete J)) ⊗ T ⟶ X) (i : J) :
    cylinder (simplicialLeftCone (nerve (Discrete J)) ◁ s ≫ l) i = s ▷ Δ[1] ≫ cylinder l i := by
  rw [cylinder, cylinder, ← whisker_exchange_assoc, BraidedCategory.braiding_naturality_left_assoc]

/-- The cone points of the image of a family. -/
theorem apex_comp (l : simplicialLeftCone (nerve (Discrete J)) ⊗ T ⟶ X) (g : X ⟶ Y) :
    apex (l ≫ g) = apex l ≫ g := by
  simp only [apex, Category.assoc]

/-- The cylinders of the image of a family. -/
theorem cylinder_comp (l : simplicialLeftCone (nerve (Discrete J)) ⊗ T ⟶ X) (g : X ⟶ Y) (i : J) :
    cylinder (l ≫ g) i = cylinder l i ≫ g := by
  simp only [cylinder, Category.assoc]

/-- The edges of a member of a family. -/
theorem discreteConeLeg_sliceLeft (l : simplicialLeftCone (nerve (Discrete J)) ⊗ T ⟶ X) (i : J)
    (v : T _⦋0⦌) :
    discreteConeLeg i ≫ sliceLeft l v = lift (SSet.const v) (𝟙 _) ≫ cylinder l i := by
  have h : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ (β_ T Δ[1]).hom =
      lift (𝟙 _) (SSet.const v) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [cylinder, ← Category.assoc, h, sliceLeft, ← Category.assoc, ← Category.assoc,
    CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_whiskerRight,
    Category.comp_id, Category.id_comp, SSet.comp_const]

/-- The cone point of a member of a family. -/
theorem simplicialLeftConePoint_sliceLeft
    (l : simplicialLeftCone (nerve (Discrete J)) ⊗ T ⟶ X) (v : T _⦋0⦌) :
    simplicialLeftConePoint.app _ ≫ sliceLeft l v = SSet.const ((apex l).app _ v) := by
  refine .trans ?_ (SSet.const_comp _ _)
  rw [sliceLeft, ← Category.assoc]
  refine (congrArg (· ≫ l) ?_).trans
    ((Category.assoc _ _ _).trans (congrArg (lift (𝟙 _) (SSet.const v) ≫ ·)
      (point_whiskerRight l))) |>.trans ?_
  · rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
    exact ((CartesianMonoidalCategory.lift_whiskerRight _ _ _).trans
      (by rw [Category.id_comp])).symm
  · exact CartesianMonoidalCategory.lift_snd_assoc _ _ _

/-- There is a family of discrete diagrams with given values. -/
theorem exists_diagram (z : J → (T ⟶ X)) :
    ∃ f : nerve (Discrete J) ⊗ T ⟶ X, ∀ i, discreteVertex i ▷ T ≫ f = snd Δ[0] T ≫ z i := by
  let χ := (nonempty_isColimit_discreteVertex J).some
  obtain ⟨g, hg⟩ := transpose_bijective.surjective
    (χ.desc (Cofan.mk _ fun i : J ↦ transpose (snd Δ[0] T ≫ z i)))
  refine ⟨g, fun i ↦ transpose_bijective.injective ?_⟩
  rw [← comp_transpose, hg]
  exact χ.fac _ (Discrete.mk i)

/-- A family of discrete diagrams is determined by its values. -/
theorem diagram_hom_ext {f f' : nerve (Discrete J) ⊗ T ⟶ X}
    (h : ∀ i, discreteVertex i ▷ T ≫ f = discreteVertex i ▷ T ≫ f') : f = f' := by
  refine transpose_bijective.injective (discrete_hom_ext fun i ↦ ?_)
  rw [comp_transpose, comp_transpose, h]

/-- The diagram of a family of cones is given by the ends of the cylinders. -/
theorem diagram_eq_iff {f : nerve (Discrete J) ⊗ T ⟶ X} {z : J → (T ⟶ X)}
    (hf : ∀ i, discreteVertex i ▷ T ≫ f = snd Δ[0] T ≫ z i)
    (l : simplicialLeftCone (nerve (Discrete J)) ⊗ T' ⟶ X) (s : T' ⟶ T) :
    simplicialLeftConeDiagram.app _ ▷ T' ≫ l = nerve (Discrete J) ◁ s ≫ f ↔
      ∀ i, ι₁ ≫ cylinder l i = s ≫ z i := by
  have h (i : J) : discreteVertex i ▷ T' ≫ nerve (Discrete J) ◁ s ≫ f = snd Δ[0] T' ≫ s ≫ z i := by
    rw [← whisker_exchange_assoc, hf]
    exact CartesianMonoidalCategory.whiskerLeft_snd_assoc _ _ _
  refine ⟨fun h' i ↦ eq_of_snd ?_, fun h' ↦ diagram_hom_ext fun i ↦ ?_⟩
  · rw [ι₁_cylinder, h', h]
  · rw [h, ← h', ι₁_cylinder]

end

end HigherAlgebra.Quasicategory.DiscreteConeFamilies
