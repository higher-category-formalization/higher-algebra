module

public import HigherAlgebra.Operad.Cartesian.SubsetFamilies
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategory.CocartesianReflection
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.ReflectionExtension
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma

/-!
# Extension of families from all elements to chosen subsets

Let `r : O ⟶ N(Fin∗)` be a map from a quasicategory with coCartesian lifts of inert maps, and let
`P` be its base change along the category of finite pointed sets with a chosen subset. The pairs
`(x, S)` where `S` contains all elements form a full simplicial subset of `P` that is isomorphic to
`O`. Every pair `(x, S)` has a reflection in this subset: a coCartesian edge over the inert map that
sends the elements outside `S` to the basepoint. Hence every family of functors `O ⟶ D` extends to
`P` in an essentially unique way such that the reflections go to equivalences.
-/

public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory Limits
  MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.FinitePointed.ChosenSubset hiding lift
open HigherAlgebra.Quasicategories (exists_comp_fullSubcategory_ι_eq)
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge fullSubcategory nerveEdge nerveVertex)
open HigherToposTheory.PointwiseKanExtension (OutsideVertex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {O D K L : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}

/-- The full simplicial subset of pairs `(x, S)` where `S` contains all elements. -/
private def allPairs (r : O ⟶ FinitePointed.nerve.{u}) :
    ObjectProperty (pullback r (nerveMap projection.{u})).HomotopyCategory := fun w ↦
  nerveImage allInputs.{u} (HomotopyCategory.mk
    ((pullback.snd r (nerveMap projection.{u})).app (op ⦋0⦌) (HomotopyCategory.objEquiv w)))

/-- Every object of the base change is given by a pair. -/
private theorem exists_eq_pullbackVertex (w : (pullback r (nerveMap projection.{u})) _⦋0⦌) :
    ∃ (x : O _⦋0⦌) (A : ChosenSubset.{u})
      (h : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (projection.obj A)),
        w = pullbackVertex x A h := by
  have hA := nerveEquiv.symm_apply_apply ((pullback.snd r (nerveMap projection.{u})).app _ w)
  have h : r.app (op ⦋0⦌) ((pullback.fst r (nerveMap projection.{u})).app _ w) =
      ComposableArrows.mk₀ (projection.obj
        (nerveEquiv ((pullback.snd r (nerveMap projection.{u})).app _ w))) := by
    refine (congrArg (fun f : pullback r (nerveMap projection.{u}) ⟶ _ ↦ f.app (op ⦋0⦌) w)
      pullback.condition).trans ?_
    exact (congrArg ((nerveMap projection.{u}).app (op ⦋0⦌)) hA.symm).trans
      (nerveMap_app_mk₀ projection _)
  refine ⟨_, _, h, SSet.yonedaEquiv.symm.injective ?_⟩
  rw [yonedaEquiv_symm_pullbackVertex, SSet.yonedaEquiv_symm_zero]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, SSet.const_comp]
  · rw [pullback.lift_snd, SSet.const_comp]
    exact congrArg SSet.const hA.symm

private theorem snd_pullbackVertex {x : O _⦋0⦌} {A : ChosenSubset.{u}}
    (h : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (projection.obj A)) :
    (pullback.snd r (nerveMap projection.{u})).app (op ⦋0⦌) (pullbackVertex x A h) =
      nerveVertex A := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, yonedaEquiv_symm_pullbackVertex, pullback.lift_snd,
    SSet.yonedaEquiv_symm_zero]

private theorem fst_pullbackVertex {x : O _⦋0⦌} {A : ChosenSubset.{u}}
    (h : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (projection.obj A)) :
    (pullback.fst r (nerveMap projection.{u})).app (op ⦋0⦌) (pullbackVertex x A h) = x := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, yonedaEquiv_symm_pullbackVertex, pullback.lift_fst,
    SSet.yonedaEquiv_symm_zero]

private theorem quasicategory_pullback [O.Quasicategory] :
    (pullback r (nerveMap projection.{u})).Quasicategory := by
  have : InnerFibration r :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 inferInstance
  exact (HigherToposTheory.innerFibration_nerve_iff_quasicategory
    (pullback.snd r (nerveMap projection.{u}))).1 inferInstance

/-- The object `x` with all elements belongs to the full simplicial subset. -/
private theorem allPairs_iff (x : O _⦋0⦌) (A : ChosenSubset.{u})
    (h : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (projection.obj A)) :
    allPairs r (HomotopyCategory.mk (pullbackVertex x A h)) ↔ ∃ N, A = allInputs.obj N := by
  change (∃ N, (pullback.snd r (nerveMap projection.{u})).app (op ⦋0⦌) (pullbackVertex x A h) =
    nerveVertex (allInputs.obj N)) ↔ _
  rw [snd_pullbackVertex h]
  exact exists_congr fun N ↦ nerveEquiv.symm.injective.eq_iff

private theorem exists_iso_allPairs :
    ∃ φ : O ≅ (fullSubcategory (pullback r (nerveMap projection.{u})) (allPairs r) : SSet.{u}),
      φ.hom ≫ (fullSubcategory _ (allPairs r)).ι = allInputsSection r := by
  let P := pullback r (nerveMap projection.{u})
  obtain ⟨φ, hφ⟩ := exists_comp_fullSubcategory_ι_eq (P := allPairs r) (allInputsSection r)
    fun X ↦ by
      obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective X
      change allPairs r (HomotopyCategory.mk ((allInputsSection r).app (op ⦋0⦌) x))
      obtain ⟨M, hM⟩ : ∃ M, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ M :=
        ⟨_, (nerveEquiv.symm_apply_apply _).symm⟩
      rw [allInputsSection_app hM]
      exact (allPairs_iff _ _ _).2 ⟨M, rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_nerve_iso_fullSubcategory allInputs.{u} allInputs_obj_injective
  obtain ⟨k, hk⟩ := exists_comp_fullSubcategory_ι_eq (P := nerveImage allInputs.{u})
    ((fullSubcategory P (allPairs r)).ι ≫ pullback.snd _ _) fun W ↦ by
      have h := (HigherToposTheory.mem_fullSubcategory_obj_zero (allPairs r) _).1
        (HomotopyCategory.objEquiv W).2
      exact h
  have h : (fullSubcategory P (allPairs r)).ι ≫ pullback.fst _ _ ≫ allInputsSection r =
      (fullSubcategory P (allPairs r)).ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, allInputsSection, pullback.lift_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, allInputsSection, pullback.lift_snd,
        pullback.condition_assoc, ← Category.assoc, ← hk,
        show k = (k ≫ ψ.inv) ≫ ψ.hom by simp, Category.assoc (k ≫ ψ.inv), hψ, Category.assoc,
        ← Category.assoc (nerveMap allInputs), nerveMap_allInputs_projection, Category.id_comp]
  refine ⟨⟨φ, (fullSubcategory P (allPairs r)).ι ≫ pullback.fst _ _, ?_, ?_⟩, hφ⟩
  · rw [← Category.assoc, hφ, allInputsSection, pullback.lift_fst]
  · rw [← cancel_mono (fullSubcategory P (allPairs r)).ι, Category.assoc, hφ, Category.assoc, h,
      Category.id_comp]

private theorem exists_reflection [O.Quasicategory] (hr : HasInertLifts r)
    (w : (pullback r (nerveMap projection.{u})) _⦋0⦌) :
    ∃ e' : (Δ[1] : SSet.{u}) ⟶ pullback r (nerveMap projection.{u}),
      IsLeftAnodyneFamily (allPairs r) w (fun _ : PUnit.{u + 1} ↦ e') ∧
        ∀ (x : O _⦋0⦌) (A : ChosenSubset.{u})
          (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (projection.obj A)),
            w = pullbackVertex x A hx →
          ∃ (y : O _⦋0⦌) (e : Edge x y) (N : FinitePointed.{u}) (g : A ⟶ allInputs.obj N)
            (h : EdgeOver r e (projection.map g)), IsInert g.1 ∧ IsInverseImageMap g ∧
              IsCocartesianEdge r (SSet.yonedaEquiv.symm e.edge) ∧
                e' = SSet.yonedaEquiv.symm (pullbackEdge e g h).edge := by
  have := quasicategory_pullback (r := r)
  obtain ⟨x, A, hx, rfl⟩ := exists_eq_pullbackVertex w
  obtain ⟨N, g, hg, hi⟩ := exists_isInverseImageMap_allInputs A
  obtain ⟨y, e, he⟩ := hr _ _ (projection.map g) hg x hx
  refine ⟨SSet.yonedaEquiv.symm (pullbackEdge e g he.1).edge, ?_, fun x' A' hx' h ↦ ?_⟩
  · refine IsLeftAnodyneFamily.of_comp_of_isCocartesianEdge
      (r := pullback.snd r (nerveMap projection.{u}))
      (snd_pullbackVertex hx) (T' := nerveImage allInputs.{u}) (fun _ ↦ Iff.rfl)
      ((pullbackEdge e g he.1).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
      (isCocartesianEdge_pullbackEdge he.1 he.2) ?_
    rw [yonedaEquiv_symm_pullbackEdge, pullback.lift_snd]
    exact hi.isLeftAnodyneFamily hg
  · obtain rfl : x = x' := (fst_pullbackVertex hx).symm.trans
      ((congrArg _ h).trans (fst_pullbackVertex hx'))
    obtain rfl : A = A' := nerveEquiv.symm.injective ((snd_pullbackVertex hx).symm.trans
      ((congrArg _ h).trans (snd_pullbackVertex hx')))
    exact ⟨y, e, N, g, he.1, hg, hi, he.2, rfl⟩

private theorem vertexAt_zero {B : SSet.{u}} (x : B _⦋0⦌) :
    HigherToposTheory.PointwiseKanExtension.vertexAt x 0 = HomotopyCategory.mk x := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext_zero_left _ _ rfl
  simp [HigherToposTheory.PointwiseKanExtension.vertexAt, h]

/-- **Extension from all elements to chosen subsets.** A family of functors on `O` extends to a
family of functors on the pairs `(x, S)` that inverts reflections, and the extension can be
prescribed on a part of the parameters. -/
theorem exists_extension_invertsReflections [O.Quasicategory] [D.Quasicategory]
    (hr : HasInertLifts r) (i : K ⟶ L) [Mono i] (a : pullback r (nerveMap projection.{u}) ⊗ K ⟶ D)
    (b : O ⊗ L ⟶ D) (h : allInputsSection r ▷ K ≫ a = O ◁ i ≫ b)
    (ha : ∀ k : K _⦋0⦌, InvertsReflections (lift (𝟙 _) (SSet.const k) ≫ a)) :
    ∃ c : pullback r (nerveMap projection.{u}) ⊗ L ⟶ D, _ ◁ i ≫ c = a ∧
      allInputsSection r ▷ L ≫ c = b ∧
        ∀ l : L _⦋0⦌, InvertsReflections (lift (𝟙 _) (SSet.const l) ≫ c) := by
  have := quasicategory_pullback (r := r)
  obtain ⟨φ, hφ⟩ := exists_iso_allPairs (r := r)
  choose e he he' using exists_reflection hr
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := exists_extension_of_reflections (fun w ↦ he w.1) φ i a b
    (by rw [hφ, h]) fun k w ↦ by
      obtain ⟨x, A, hx, hw⟩ := exists_eq_pullbackVertex w.1
      obtain ⟨y, e₁, N, g, h, hg, hi, hc, h'⟩ := he' w.1 x A hx hw
      rw [h']
      exact (isEquivalenceEdge_pullbackEdge_iff _ _ _ _).2 (ha k _ _ h hg hi hc)
  refine ⟨c, hc₁, by rw [← hφ, hc₂], fun l ↦ invertsReflections_of_exists fun x A hx ↦ ?_⟩
  by_cases hT : allPairs r (HomotopyCategory.mk (pullbackVertex x A hx))
  · obtain ⟨N, rfl⟩ := (allPairs_iff x A hx).1 hT
    have hid : EdgeOver r (Edge.id x) (projection.map (𝟙 (allInputs.obj N))) := EdgeOver.id hx
    refine ⟨x, Edge.id x, N, 𝟙 _, hid, fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩, fun i ↦
      ⟨fun _ ↦ ⟨i, Set.mem_univ _, rfl⟩, fun _ ↦ Set.mem_univ _⟩, ?_, ?_⟩
    · have : InnerFibration r :=
        (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 inferInstance
      have : IsIso (HomotopyCategory.homMk (Edge.id x)) := by
        rw [HomotopyCategory.homMk_id]
        infer_instance
      exact isCocartesianEdge_of_isIso_homMk r (Edge.id x)
    · rw [pullbackArrow_id _ hx hid]
      infer_instance
  · obtain ⟨y, e₁, N, g, h, hg, hi, hc, h'⟩ := he' _ x A hx rfl
    refine ⟨y, e₁, N, g, h, hg, hi, hc, (isEquivalenceEdge_pullbackEdge_iff _ _ _ _).1 ?_⟩
    rw [← h']
    exact hc₃ l ⟨_, by rwa [vertexAt_zero]⟩

end HigherAlgebra.Operad
