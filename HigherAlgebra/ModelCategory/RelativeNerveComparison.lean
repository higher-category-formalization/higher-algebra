module

public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import HigherToposTheory.Chapter3.MarkedDiagramExteriorProduct
import HigherToposTheory.Chapter3.SharpGeometricEquivalences
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
import HigherToposTheory.Chapter3.MarkedCartesianExcellentModel
import Mathlib.CategoryTheory.Functor.Currying

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open MorphismProperty Opposite
open SSet HigherToposTheory HigherToposTheory.MarkedCartesianExcellentModel
open scoped Simplicial MonoidalCategory

/-!
# Weak equivalences of marked nerves via pointwise weak comparisons

The interval has its nondegenerate edge marked. A natural transformation with weak
components therefore gives a cylinder in marked simplicial sets. We use localization
of the absolute Cartesian model structure to detect weak equivalences there.
-/

universe u v w z

namespace HigherAlgebra.ModelCategory
noncomputable section

variable {C D : Type u} [Category.{z} C] [Category.{z} D]

variable [CategoryWithWeakEquivalences C] [CategoryWithWeakEquivalences D]
  [(weakEquivalences C).ContainsIdentities] [(weakEquivalences D).ContainsIdentities]
  [(weakEquivalences D).IsStableUnderComposition]

/-- The nerve of a relative category, marking exactly the weak equivalences. -/
@[expose] public def relativeNerve (C : Type u) [Category.{z} C]
    [CategoryWithWeakEquivalences C] [(weakEquivalences C).ContainsIdentities] : MarkedSSet.{max u z} where
  obj := nerve C
  marked := {e | WeakEquivalence (ComposableArrows.hom (C := C) (n := 1) (yonedaEquiv e))}
  const_mem x := by
    let a : ComposableArrows C 0 := x
    change WeakEquivalence (a.map (𝟙 (0 : Fin 1)))
    rw [a.map_id]
    infer_instance

/-- The actual map of marked nerves induced by a weak-equivalence-preserving functor. -/
@[expose] public def relativeNerveMap (F : C ⥤ D)
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (F.map f)) :
    relativeNerve C ⟶ relativeNerve D where
  hom := nerveMap F
  map_mem {e} he := by
    let f := ComposableArrows.hom (C := C) (n := 1) (yonedaEquiv (X := nerve C) e)
    change WeakEquivalence (F.map f)
    exact hF f he

omit [(weakEquivalences C).ContainsIdentities] [(weakEquivalences D).ContainsIdentities] in
private theorem map_interval {F G : C ⥤ D} (α : F ⟶ G)
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (F.map f))
    (hG : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (G.map f))
    (hα : ∀ X, WeakEquivalence (α.app X))
    {X Y : C × Fin 2} (f : X ⟶ Y) (hf : WeakEquivalence f.1) :
    WeakEquivalence ((Functor.uncurry.obj (ComposableArrows.mk₁ α).flip).map f) := by
  obtain ⟨X, i⟩ := X
  obtain ⟨Y, j⟩ := Y
  rw [Functor.uncurry_obj_map]
  fin_cases i <;> fin_cases j
  · rw [show f.2 = 𝟙 (0 : Fin 2) from Subsingleton.elim _ _]
    change WeakEquivalence (F.map f.1 ≫ ((ComposableArrows.mk₁ α).flip.obj Y).map (𝟙 (0 : Fin 2)))
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact hF _ hf
  · change WeakEquivalence (F.map f.1 ≫ α.app Y)
    have := hF _ hf
    have := hα Y
    infer_instance
  · have h : (1 : Fin 2) ≤ 0 := leOfHom f.2
    exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) h)
  · rw [show f.2 = 𝟙 (1 : Fin 2) from Subsingleton.elim _ _]
    change WeakEquivalence (G.map f.1 ≫ ((ComposableArrows.mk₁ α).flip.obj Y).map (𝟙 (1 : Fin 2)))
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact hG _ hf

private theorem interval_projection (M : MarkedSSet.{u}) :
    MarkedSSet.absoluteCartesianEquivalences (fst M (MarkedSSet.sharp.obj Δ[1])) := by
  let A := MarkedSSet.sharp.obj (Δ[0] : SSet.{u})
  let t := MarkedSSet.isTerminalSharpPoint.{u}
  let e : M ⊗ A ≅ M :=
    { hom := fst _ _
      inv := lift (𝟙 M) (t.from M)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact t.hom_ext _ _
      inv_hom_id := lift_fst _ _ }
  let p := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})
  have hp := MarkedSSet.absoluteCartesianEquivalences_sharpMap_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences_stdSimplex p)
  have : IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  rw [← whiskerLeft_fst M (MarkedSSet.sharp.map p)]
  exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _
    (MarkedSSet.absoluteCartesianEquivalences_whiskerLeft M hp)
    (MarkedSSet.absoluteCartesianEquivalences.of_isIso e.hom)

-- Keep object and hom universes separate: the standard small-category cylinder
-- does not apply directly to a locally small category such as simplicial sets.
private def intervalPair (C : Type u) [Category.{z} C] : nerve C ⊗ Δ[1] ⟶ nerve (C × Fin 2) where
  app _ := ↾fun x ↦ x.1.prod' x.2.down.toOrderHom.monotone.functor
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private def path {F G : C ⥤ D} (α : F ⟶ G) : nerve C ⊗ Δ[1] ⟶ nerve D :=
  intervalPair C ≫ nerveMap (Functor.uncurry.obj (ComposableArrows.mk₁ α).flip)

omit [CategoryWithWeakEquivalences C] [CategoryWithWeakEquivalences D]
  [(weakEquivalences C).ContainsIdentities] [(weakEquivalences D).ContainsIdentities]
  [(weakEquivalences D).IsStableUnderComposition] in
private theorem endpoints {F G : C ⥤ D} (α : F ⟶ G) :
    ι₀ ≫ path α = nerveMap F ∧ ι₁ ≫ path α = nerveMap G := by
  let H := Functor.uncurry.obj (ComposableArrows.mk₁ α).flip
  let j := fun i : Fin 2 ↦ (𝟭 C).prod' ((Functor.const C).obj i)
  have hj (i : Fin 2) (K : C ⥤ D) (h : j i ⋙ H = K) :
      nerveMap (j i) ≫ nerveMap H = nerveMap K := by
    subst K
    rfl
  constructor
  · refine Eq.trans ?_ (hj 0 F ?_)
    · apply SSet.hom_ext
      rintro ⟨⟨n⟩⟩
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    refine CategoryTheory.Functor.ext (F := j 0 ⋙ H) (fun _ ↦ rfl) ?_
    intro X Y f
    change F.map f ≫ ((ComposableArrows.mk₁ α).flip.obj Y).map (𝟙 (0 : Fin 2)) = _
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    simp
  · refine Eq.trans ?_ (hj 1 G ?_)
    · apply SSet.hom_ext
      rintro ⟨⟨n⟩⟩
      apply ConcreteCategory.hom_ext
      intro x
      rfl
    refine CategoryTheory.Functor.ext (F := j 1 ⋙ H) (fun _ ↦ rfl) ?_
    intro X Y f
    change G.map f ≫ ((ComposableArrows.mk₁ α).flip.obj Y).map (𝟙 (1 : Fin 2)) = _
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    simp

private def cylinder {F G : C ⥤ D} (α : F ⟶ G)
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (F.map f))
    (hG : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (G.map f))
    (hα : ∀ X, WeakEquivalence (α.app X)) :
    relativeNerve C ⊗ MarkedSSet.sharp.obj Δ[1] ⟶ relativeNerve D where
  hom := path α
  map_mem {e} he := by
    have hw := ((MarkedSSet.mem_tensorObj_marked_iff _ _ _).mp he).1
    let d : ComposableArrows (C × Fin 2) 1 := yonedaEquiv (e ≫ intervalPair C)
    exact map_interval α hF hG hα d.hom hw

private theorem map_eq {T : Type v} [Category.{w} T] (H : MarkedSSet.{max u z} ⥤ T)
    (hH : MarkedSSet.absoluteCartesianEquivalences.IsInvertedBy H)
    {F G : C ⥤ D}
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (F.map f))
    (hG : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (G.map f))
    (α : F ⟶ G) (hα : ∀ X, WeakEquivalence (α.app X)) :
    H.map (relativeNerveMap F hF) = H.map (relativeNerveMap G hG) := by
  let M := relativeNerve C
  let I := MarkedSSet.sharp.obj (Δ[1] : SSet.{max u z})
  let l : M ⟶ M ⊗ I := ⟨ι₀, fun {e} he ↦ by
    apply (MarkedSSet.mem_tensorObj_marked_iff _ _ _).mpr
    refine ⟨?_, trivial⟩
    change (e ≫ ι₀) ≫ fst M.obj Δ[1] ∈ M.marked
    rwa [Category.assoc, ι₀_fst, Category.comp_id]⟩
  let r : M ⟶ M ⊗ I := ⟨ι₁, fun {e} he ↦ by
    apply (MarkedSSet.mem_tensorObj_marked_iff _ _ _).mpr
    refine ⟨?_, trivial⟩
    change (e ≫ ι₁) ≫ fst M.obj Δ[1] ∈ M.marked
    rwa [Category.assoc, ι₁_fst, Category.comp_id]⟩
  have hp := hH _ (interval_projection M)
  have hl : l ≫ fst M I = 𝟙 M := MarkedSSet.hom_ext (ι₀_fst _)
  have hr : r ≫ fst M I = 𝟙 M := MarkedSSet.hom_ext (ι₁_fst _)
  have h : H.map l = H.map r := by
    rw [← cancel_mono (H.map (fst M I)), ← H.map_comp, ← H.map_comp, hl, hr]
  let c := cylinder α hF hG hα
  have h₀ : l ≫ c = relativeNerveMap F hF := MarkedSSet.hom_ext (endpoints α).1
  have h₁ : r ≫ c = relativeNerveMap G hG := MarkedSSet.hom_ext (endpoints α).2
  rw [← h₀, ← h₁, H.map_comp, H.map_comp, h]

/-- A relative inverse up to pointwise weak zigzags induces an absolute Cartesian
equivalence of the marked nerves. The comparison functors need not be identities. -/
public theorem absoluteCartesianEquivalences_relativeNerveMap_of_inverse
    [(weakEquivalences C).IsStableUnderComposition]
    (F : C ⥤ D) (G : D ⥤ C)
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (F.map f))
    (hG : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (G.map f))
    (P : C ⥤ C) (Q : D ⥤ D)
    (hP : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (P.map f))
    (hQ : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (Q.map f))
    (p : P ⟶ 𝟭 C) (a : P ⟶ F ⋙ G) (b : G ⋙ F ⟶ Q) (q : 𝟭 D ⟶ Q)
    (hp : ∀ X, WeakEquivalence (p.app X)) (ha : ∀ X, WeakEquivalence (a.app X))
    (hb : ∀ Y, WeakEquivalence (b.app Y)) (hq : ∀ Y, WeakEquivalence (q.app Y)) :
    MarkedSSet.absoluteCartesianEquivalences (relativeNerveMap F hF) := by
  let : ModelCategory MarkedSSet.{max u z} := absoluteCartesianModelCategory.{max u z}
  let W := weakEquivalences MarkedSSet.{max u z}
  have h : MarkedSSet.absoluteCartesianEquivalences.IsInvertedBy W.Q := by
    rw [← absoluteCartesianModelCategory_weakEquivalences]
    exact Localization.inverts _ _
  rw [← absoluteCartesianModelCategory_weakEquivalences, ← weakEquivalence_iff,
    weakEquivalence_iff_localization_isIso]
  let f := relativeNerveMap F hF
  let g := relativeNerveMap G hG
  have h₁ : W.Q.map f ≫ W.Q.map g = 𝟙 _ := by
    rw [← Functor.map_comp, ← W.Q.map_id]
    exact (map_eq W.Q h hP (fun ⦃_ _⦄ _ hw ↦ hG _ (hF _ hw)) a ha).symm.trans
      (map_eq W.Q h hP (fun ⦃_ _⦄ _ hw ↦ hw) p hp)
  have h₂ : W.Q.map g ≫ W.Q.map f = 𝟙 _ := by
    rw [← Functor.map_comp, ← W.Q.map_id]
    exact (map_eq W.Q h (F := G ⋙ F) (fun ⦃_ _⦄ _ hw ↦ hF _ (hG _ hw)) hQ b hb).trans
      (map_eq W.Q h (fun ⦃_ _⦄ _ hw ↦ hw) hQ q hq).symm
  exact ⟨⟨W.Q.map g, h₁, h₂⟩⟩

end

end HigherAlgebra.ModelCategory
