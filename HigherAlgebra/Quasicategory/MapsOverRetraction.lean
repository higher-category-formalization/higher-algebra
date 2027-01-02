module

public import HigherAlgebra.Quasicategory.MapsOverEvaluation
public import HigherAlgebra.Quasicategory.RelativeLimitReflection
public import HigherToposTheory.Chapter5.AdjunctionUnit

/-!
# Restriction of maps over a base along a deformation retract

Let `i : L ⟶ K` be a map of simplicial sets with a retraction `r : K ⟶ L`, and let `H` be a homotopy
from the identity of `K` to `r ≫ i` which is constant on `L` and lies over `L`. Then restriction
along `i`, from the maps `K ⟶ X` over `S` to the maps `L ⟶ X` over `S`, is left adjoint to
restriction along `r`. The unit at a map `F` is the composite of `H` and `F`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (comp_lift comp_lift_assoc fst lift lift_fst lift_snd lift_snd_assoc
  lift_whiskerRight snd whiskerRight_fst whiskerRight_snd whiskerRight_snd_assoc
  whiskerLeft_fst_assoc whiskerLeft_snd)
open HigherToposTheory (AdjunctionUnitTransformation overMappingSpace overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint
  uncurry_functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A B S X : SSet.{u}}

variable {a : A ⟶ S} {b : B ⟶ S} {p : X ⟶ S}

/-! ### Composition of a homotopy and a family -/

section Family

variable {K K' P : SSet.{u}} (H : A ⊗ Δ[1] ⟶ B) (g : K ⟶ (ihom B).obj X)

/-- The composites of a homotopy `H` and the maps in a family `g`. -/
private noncomputable def homotopyFamily : A ⊗ (K ⊗ Δ[1]) ⟶ X :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H) (snd _ _ ≫ fst _ _) ≫ uncurry g

private theorem whiskerRight_homotopyFamily {i : P ⟶ A} {j : P ⟶ B}
    (h : i ▷ Δ[1] ≫ H = fst _ _ ≫ j) :
    i ▷ _ ≫ homotopyFamily H g = P ◁ fst _ _ ≫ j ▷ K ≫ uncurry g := by
  have h' : lift (fst P (K ⊗ Δ[1]) ≫ i) (snd _ _ ≫ snd _ _) ≫ H = fst _ _ ≫ j := by
    have h₁ := congrArg (lift (fst P (K ⊗ Δ[1])) (snd _ _ ≫ snd _ _) ≫ ·) h
    rwa [← Category.assoc, lift_whiskerRight, ← Category.assoc, lift_fst] at h₁
  rw [homotopyFamily, ← Category.assoc, ← Category.assoc (P ◁ _)]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, lift_fst, ← Category.assoc, comp_lift, whiskerRight_fst,
      whiskerRight_snd_assoc, h', Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc]
  · rw [Category.assoc, lift_snd, whiskerRight_snd_assoc, Category.assoc, whiskerRight_snd,
      whiskerLeft_snd]

private theorem whiskerLeft_homotopyFamily (c : K' ⟶ K) :
    A ◁ (c ▷ Δ[1]) ≫ homotopyFamily H g = homotopyFamily H (c ≫ g) := by
  rw [homotopyFamily, homotopyFamily, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [comp_lift_assoc]

private theorem homotopyFamily_comp_pre (r : B ⟶ P) (g : K ⟶ (ihom P).obj X) :
    homotopyFamily H (g ≫ (pre r).app X) = homotopyFamily (H ≫ r) g := by
  rw [homotopyFamily, homotopyFamily, uncurry_pre_app, ← Category.assoc, lift_whiskerRight,
    Category.assoc]

private theorem homotopyFamily_const (j : A ⟶ B) :
    homotopyFamily (fst _ _ ≫ j) g = A ◁ fst _ _ ≫ j ▷ K ≫ uncurry g := by
  have h := whiskerRight_homotopyFamily (fst A Δ[1] ≫ j) g (i := 𝟙 A) (j := j)
    (by rw [id_whiskerRight, Category.id_comp])
  rwa [id_whiskerRight, Category.id_comp] at h

private theorem lift_homotopyFamily (v : A _⦋0⦌) (k : K _⦋0⦌) :
    lift (SSet.const v) (lift (SSet.const k) (𝟙 _)) ≫ homotopyFamily H g =
      (lift (SSet.const v) (𝟙 _) ≫ H) ≫ lift (𝟙 B) (SSet.const k) ≫ uncurry g := by
  rw [homotopyFamily, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, lift_fst, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, lift_snd,
      Category.assoc, lift_fst, Category.comp_id]
  · rw [Category.assoc, lift_snd, lift_snd_assoc, lift_fst, Category.assoc, lift_snd,
      SSet.comp_const]

end Family

/-- A homotopy over `S` between two maps `A ⟶ B` gives a homotopy between the restrictions. -/
private theorem exists_homotopy_restriction {H : A ⊗ Δ[1] ⟶ B} (hb : H ≫ b = fst _ _ ≫ a)
    {c₀ c₁ : overMappingSpace (Over.mk b) (Over.mk p) ⟶ overMappingSpace (Over.mk a) (Over.mk p)}
    (h₀ : c₀ ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) =
      pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) ≫ (pre (ι₀ ≫ H)).app X)
    (h₁ : c₁ ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) =
      pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) ≫ (pre (ι₁ ≫ H)).app X) :
    ∃ η : SSet.Homotopy c₀ c₁,
      η.h ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) =
        curry (homotopyFamily H (pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b))) := by
  let g : overMappingSpace (Over.mk b) (Over.mk p) ⟶ (ihom B).obj X :=
    pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b)
  let U := homotopyFamily H g
  have hU : uncurry g ≫ p = fst _ _ ≫ b := by
    have h : g ≫ (ihom B).map p =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ functionSpaceDiagramPoint b :=
      pullback.condition.trans (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    rw [← uncurry_natural_right, h, uncurry_functionSpaceDiagramPoint]
  have w : curry U ≫ (ihom A).map p =
      stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint a := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry]
    dsimp only [U, homotopyFamily]
    rw [Category.assoc, hU,
      CartesianMonoidalCategory.lift_fst_assoc, Category.assoc, hb,
      CartesianMonoidalCategory.lift_fst_assoc, stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.isTerminalObj₀.from (_ ⊗ Δ[1])) (SSet.const (stdSimplex.obj₀Equiv.symm 0)),
      uncurry_functionSpaceDiagramPoint]
  let L : overMappingSpace (Over.mk b) (Over.mk p) ⊗ Δ[1] ⟶
    overMappingSpace (Over.mk a) (Over.mk p) := pullback.lift _ _ w
  have hL : L ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) = curry U :=
    pullback.lift_fst _ _ _
  refine ⟨.mk L (overMappingSpace_hom_ext ?_) (overMappingSpace_hom_ext ?_) (by
    ext _ ⟨⟨_, h⟩, _⟩
    exact h.elim), hL⟩
  · refine Eq.trans ?_ h₀.symm
    rw [Category.assoc, hL]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_pre_app]
    dsimp only [U, homotopyFamily]
    rw [← Category.assoc]
    rfl
  · refine Eq.trans ?_ h₁.symm
    rw [Category.assoc, hL]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_pre_app]
    dsimp only [U, homotopyFamily]
    rw [← Category.assoc]
    rfl

/-- Let `h` be a homotopy from the identity of `B` to a retraction onto `A`, which lies over `A`.
Then restriction to `A` is left adjoint to restriction along the retraction. -/
theorem exists_isUnit_restriction {i : A ⟶ B} [Mono i] (h : ReflectionHomotopy i)
    (hh : h.homotopy ≫ h.retraction = fst _ _ ≫ h.retraction) (hb : h.retraction ≫ a = b)
    [(overMappingSpace (Over.mk b) (Over.mk p)).Quasicategory]
    [(overMappingSpace (Over.mk a) (Over.mk p)).Quasicategory]
    {f : overMappingSpace (Over.mk b) (Over.mk p) ⟶ overMappingSpace (Over.mk a) (Over.mk p)}
    {g : overMappingSpace (Over.mk a) (Over.mk p) ⟶ overMappingSpace (Over.mk b) (Over.mk p)}
    (hf : f ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) =
      pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) ≫ (pre i).app X)
    (hg : g ≫ pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint b) =
      pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint a) ≫ (pre h.retraction).app X) :
    ∃ η : AdjunctionUnitTransformation f g, η.IsUnit ∧
      ∀ (F : (overMappingSpace (Over.mk b) (Over.mk p)) _⦋0⦌) (v : B _⦋0⦌),
        SSet.yonedaEquiv.symm (η.component F).edge ≫ overEvaluation b p v =
          h.unit v ≫ (overMappingSpaceVertexEquiv (Over.mk b) (Over.mk p) F).left := by
  have hpre {P Q R : SSet.{u}} (k : P ⟶ Q) (l : Q ⟶ R) :
      (pre l).app X ≫ (pre k).app X = (pre (k ≫ l)).app X :=
    (NatTrans.congr_app (pre_map k l) X).symm
  obtain ⟨η, hη⟩ := exists_homotopy_restriction (p := p) (a := b) (b := b) (H := h.homotopy)
    (c₀ := 𝟙 _) (c₁ := f ≫ g) (by rw [← hb, ← Category.assoc, hh, Category.assoc]) (by
      rw [h.ι₀_homotopy, pre_id, Category.id_comp]
      exact (Category.comp_id _).symm) (by
      rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, hpre, h.ι₁_homotopy])
  refine ⟨η, AdjunctionUnitTransformation.isUnit_of_strict η ?_ ?_ ?_, fun F v ↦ ?_⟩
  · refine overMappingSpace_hom_ext ?_
    rw [Category.assoc, hf, ← Category.assoc, hg, Category.assoc, hpre, h.comp_retraction, pre_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine overMappingSpace_hom_ext ?_
    rw [Category.assoc, Category.assoc, hf, ← Category.assoc, ← Category.assoc, hη]
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, uncurry_pre_app, uncurry_natural_left]
    exact (whiskerRight_homotopyFamily _ _ h.whiskerRight_homotopy).trans
      (whisker_exchange_assoc _ _ _)
  · refine overMappingSpace_hom_ext ?_
    rw [Category.assoc, hη, Category.assoc, hg]
    apply uncurry_injective
    refine (uncurry_natural_left _ _).trans ?_
    rw [uncurry_curry, uncurry_natural_left, uncurry_pre_app]
    refine (whiskerLeft_homotopyFamily _ _ _).trans ?_
    rw [hg, homotopyFamily_comp_pre, hh, homotopyFamily_const]
  · rw [AdjunctionUnitTransformation.component_yoneda, overMappingSpaceVertexEquiv_left_eq]
    rw [Category.assoc, ← Category.assoc η.h, hη, HigherToposTheory.comp_evalAtVertex,
      uncurry_curry]
    refine Eq.trans ?_ (lift_homotopyFamily _ _ v F)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.comp_const]) (by simp)

end HigherAlgebra.Quasicategory
