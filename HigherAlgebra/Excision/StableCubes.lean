module

public import HigherAlgebra.Excision.NExcisive
public import HigherAlgebra.Stable.StableQuasicategory
import HigherAlgebra.Stable.Cubes
import HigherAlgebra.Stable.FiniteLimits

/-!
# Cubes in stable quasicategories

In a stable quasicategory a cube on a finite set is Cartesian exactly when it is coCartesian
(`isCartesianCube_iff_isCocartesianCube`). To a cube `X` in `C` belongs the complementary cube in
`Cᵒᵖ`, with the value `X(Tᶜ)` at `T` (`complementaryCube`). If `C` is stable, then `X` is Cartesian,
or strongly coCartesian, exactly when the complementary cube is. For strongly coCartesian cubes the
reason is that pushout squares are pullback squares. As a consequence, a functor of stable
quasicategories is `n`-excisive exactly when its opposite is (`isNExcisive_op_iff`).
-/

public section

open CategoryTheory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.SimplicialSet HigherAlgebra.Stable
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {S : Type u} {C D : SSet.{u}}

/-! ### The complementary cube -/

/-- The map from the nerve of the subsets of `S` to its opposite that sends `T` to its
complement. -/
@[expose] def complementMap (S : Type u) : nerve (Set S) ⟶ (nerve (Set S)).op :=
  nerveMap (OrderIso.compl (Set S)).monotone.functor ≫ (orderDualNerveOpIso (Set S)).hom

/-- The value of `complementMap` at a subset is the complement. -/
theorem complementMap_app (T : Set S) :
    (complementMap S).app (op ⦋0⦌) (nerveVertex T) = SSet.opObjEquiv.symm (nerveVertex Tᶜ) :=
  (congrArg ((orderDualNerveOpIso (Set S)).hom.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans
    (orderDualNerveOpIso_hom_app (P := Set S) Tᶜ)

/-- The map `complementMap` is determined by its values at the subsets. -/
theorem eq_complementMap {δ : nerve (Set S) ⟶ (nerve (Set S)).op}
    (h : ∀ T : Set S, δ.app (op ⦋0⦌) (nerveVertex T) = SSet.opObjEquiv.symm (nerveVertex Tᶜ)) :
    δ = complementMap S := by
  rw [← cancel_mono (orderDualNerveOpIso (Set S)).inv]
  apply nerve_poset_hom_ext
  intro x
  obtain ⟨T, rfl⟩ := nerveVertex_surjective x
  exact congrArg ((orderDualNerveOpIso (Set S)).inv.app (op ⦋0⦌))
    ((h T).trans (complementMap_app T).symm)

instance isIso_complementMap (S : Type u) : IsIso (complementMap S) := by
  have : IsIso (nerveMap (OrderIso.compl (Set S)).monotone.functor) := by
    refine ⟨nerveMap (OrderIso.compl (Set S)).symm.monotone.functor, ?_, ?_⟩
    · exact nerve_poset_hom_ext fun x ↦
        ComposableArrows.ext₀ ((OrderIso.compl (Set S)).symm_apply_apply _)
    · exact nerve_poset_hom_ext fun x ↦
        ComposableArrows.ext₀ ((OrderIso.compl (Set S)).apply_symm_apply _)
  unfold complementMap
  infer_instance

/-- The cube in the opposite of `C` with the value `X(Tᶜ)` at `T`. -/
@[expose] def complementaryCube (X : nerve (Set S) ⟶ C) : nerve (Set S) ⟶ C.op :=
  complementMap S ≫ SSet.opFunctor.map X

/-- The complementary cube of `X ≫ F` is the image of the complementary cube of `X`. -/
theorem complementaryCube_comp (X : nerve (Set S) ⟶ C) (F : C ⟶ D) :
    complementaryCube (X ≫ F) = complementaryCube X ≫ SSet.opFunctor.map F := by
  rw [complementaryCube, complementaryCube, Functor.map_comp, Category.assoc]

/-- Every cube in the opposite of `C` is the complementary cube of a cube in `C`. -/
theorem complementaryCube_surjective :
    Function.Surjective (complementaryCube : (nerve (Set S) ⟶ C) → _) := fun Y ↦ by
  let Z : (nerve (Set S)).op ⟶ C.op := inv (complementMap S) ≫ Y
  have hZ : complementMap S ≫ Z = Y := IsIso.hom_inv_id_assoc _ _
  obtain ⟨X, hX⟩ := SSet.opEquivalence.functor.map_surjective Z
  exact ⟨X, (congrArg (complementMap S ≫ ·) hX).trans hZ⟩

variable [C.Quasicategory] [D.Quasicategory]

/-- The limit of `X` over the subsets with the property `R` is the colimit of the complementary cube
over the complements. -/
theorem isLimitOver_iff_isColimitOver_complementaryCube {R : Set S → Prop} {A : Set S}
    (hR : ∀ T, R T → A ≤ T) (X : nerve (Set S) ⟶ C) :
    IsLimitOver R A X ↔ IsColimitOver (fun T ↦ R Tᶜ) Aᶜ (complementaryCube X) := by
  have : C.op.Quasicategory := quasicategory_op
  have h := isColimitOver_comp_orderIso_iff (OrderIso.compl (Set S)) (R := fun T ↦ R Tᶜ)
    (a := Aᶜ) (fun T hT ↦ Set.subset_compl_comm.1 (hR _ hT)) (oppositeDiagram X)
  have e : OrderIso.compl (Set S) Aᶜ = OrderDual.toDual A :=
    congrArg OrderDual.toDual (compl_compl A)
  rw [e] at h
  rw [isLimitOver_iff_isColimitOver_oppositeDiagram hR, complementaryCube, complementMap,
    Category.assoc]
  refine Iff.trans (isColimitOver_congr (fun x ↦ ?_) _ _) h.symm
  exact iff_of_eq (congrArg R (compl_compl x.ofDual).symm)

/-! ### Cubes in stable quasicategories -/

/-- **Cubes in stable quasicategories.** A cube on a finite set is Cartesian exactly when it is
coCartesian. -/
theorem isCartesianCube_iff_isCocartesianCube (hC : IsStable C) [Finite S]
    (X : nerve (Set S) ⟶ C) : IsCartesianCube X ↔ IsCocartesianCube X := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  let g := nerveSetIso e.symm
  have h := isColimitConeAt_cube_iff hC n (g.inv ≫ X)
  rw [← isColimitConeAt_iso_comp_iff g (const_univ_comp_nerveSetIso_hom e.symm),
    ← isColimitConeAt_iso_comp_iff (SSet.opFunctor.mapIso g)
      (v := oppositeVertex (SSet.const (nerveVertex (∅ : Set S))))
      (by rw [← const_empty_comp_nerveSetIso_hom e.symm, oppositeVertex_comp]; rfl),
    Functor.mapIso_hom, ← Functor.map_comp, Iso.hom_inv_id_assoc] at h
  rw [isCartesianCube_iff_isColimitConeAt_opposite, isCocartesianCube_iff_isColimitConeAt, h]

/-- In a stable quasicategory a cube on a finite set is Cartesian exactly when the complementary
cube is. -/
theorem isCartesianCube_complementaryCube_iff (hC : IsStable C) [Finite S]
    (X : nerve (Set S) ⟶ C) : IsCartesianCube (complementaryCube X) ↔ IsCartesianCube X := by
  have : C.op.Quasicategory := quasicategory_op
  rw [isCartesianCube_iff_isCocartesianCube (isStable_op_iff.2 hC), IsCartesianCube,
    isLimitOver_iff_isColimitOver_complementaryCube (fun T _ ↦ Set.empty_subset T),
    Set.compl_empty]
  exact isColimitOver_congr (fun T ↦ Set.nonempty_compl.symm) _ _

omit [D.Quasicategory] in
/-- In a stable quasicategory the colimit over the subsets of `T` and `T'` is computed by the same
squares as the limit over the sets that contain `T` or `T'`. -/
private theorem isColimitOver_iff_isLimitOver (hC : IsStable C) (T T' : Set S)
    (X : nerve (Set S) ⟶ C) :
    IsColimitOver (fun x ↦ x ≤ T ∨ x ≤ T') (T ∪ T') X ↔
      IsLimitOver (fun x ↦ T ≤ x ∨ T' ≤ x) (T ∩ T') X := by
  obtain ⟨σ, h₀₀, h₁₀, h₀₁, h₁₁⟩ := exists_square_nerve (Set.inter_subset_left (s := T) (t := T'))
    Set.inter_subset_right Set.subset_union_left Set.subset_union_right
  rw [← isPushoutSquare_iff_isColimitOver h₀₀ h₁₀ h₀₁ h₁₁ Set.subset_union_left
      Set.subset_union_right isGLB_pair, hC.isPushoutSquare_iff_isPullbackSquare,
    isPullbackSquare_iff_isLimitOver h₀₀ h₁₀ h₀₁ h₁₁ Set.inter_subset_left
      Set.inter_subset_right isLUB_pair]

/-- In a stable quasicategory a cube on a finite set is strongly coCartesian exactly when the
complementary cube is. -/
theorem isStronglyCocartesianCube_complementaryCube_iff (hC : IsStable C) [Finite S]
    (X : nerve (Set S) ⟶ C) :
    IsStronglyCocartesianCube (complementaryCube X) ↔ IsStronglyCocartesianCube X := by
  have : C.op.Quasicategory := quasicategory_op
  have h (T T' : Set S) : IsColimitOver (fun x ↦ x ≤ T ∨ x ≤ T') (T ∪ T') X ↔
      IsColimitOver (fun x ↦ x ≤ Tᶜ ∨ x ≤ T'ᶜ) (Tᶜ ∪ T'ᶜ) (complementaryCube X) := by
    rw [isColimitOver_iff_isLimitOver hC, isLimitOver_iff_isColimitOver_complementaryCube
      fun _ hx ↦ hx.elim Set.inter_subset_left.trans Set.inter_subset_right.trans, Set.compl_inter]
    exact isColimitOver_congr
      (fun x ↦ or_congr Set.subset_compl_comm Set.subset_compl_comm) _ _
  rw [isStronglyCocartesianCube_iff_isColimitOver_union,
    isStronglyCocartesianCube_iff_isColimitOver_union]
  refine ⟨fun hX T T' ↦ (h T T').2 (hX _ _), fun hX T T' ↦ ?_⟩
  have := (h Tᶜ T'ᶜ).1 (hX _ _)
  rwa [compl_compl, compl_compl] at this

/-! ### The opposite of an `n`-excisive functor -/

/-- For stable quasicategories a functor is excisive for `S`-cubes exactly when its opposite is. -/
theorem isCubeExcisive_op_iff (hC : IsStable C) (hD : IsStable D) [Finite S] (F : C ⟶ D) :
    IsCubeExcisive S (SSet.opFunctor.map F) ↔ IsCubeExcisive S F := by
  rw [IsCubeExcisive, complementaryCube_surjective.forall]
  refine forall_congr' fun X ↦ ?_
  rw [isStronglyCocartesianCube_complementaryCube_iff hC, ← complementaryCube_comp,
    isCartesianCube_complementaryCube_iff hD]

/-- A functor of stable quasicategories is `n`-excisive exactly when its opposite is. -/
theorem isNExcisive_op_iff (hC : IsStable C) (hD : IsStable D) (n : ℕ) (F : C ⟶ D) :
    IsNExcisive n (SSet.opFunctor.map F) ↔ IsNExcisive n F :=
  isCubeExcisive_op_iff hC hD F

end HigherAlgebra.Excision
