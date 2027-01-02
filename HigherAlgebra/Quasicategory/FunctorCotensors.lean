module

public import HigherAlgebra.Quasicategory.FunctorRestriction
public import HigherToposTheory.Chapter3.CartesianExponentials
import HigherAlgebra.Quasicategory.FunctorSubcategories
import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter7.CoefficientSheafIntersection

/-!
# Functors to a cotensor

Let `E` be an ∞-category and `K` a simplicial set. The ∞-category `Fun(K, E)` is a cotensor of `E`.
Equivalences in `Fun(K, E)` can be checked at the vertices of `K`. The functors `A ⟶ Fun(K, E)` that
have a property `P` at each vertex of `K` form the ∞-category of maps from `K` to the full
subcategory of the functors `A ⟶ E` with the property `P`. So a map that restricts equivalently for
`E` does so for `Fun(K, E)` (`RestrictsEquivalently.cotensor`).
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.CoefficientSheafIntersection (functorSwapHom swapTensor
  functorSwapHom_comp_functorSwapHom functorSwapHom_comp_functorSwapHom_assoc
  functorSwapIso_hom_evalAtVertex uncurry_uncurry_comp_functorSwapHom)
open HigherToposTheory.ColimitPreservingBifunctors (sliceRight)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι
  restrictFunctors_ι_assoc)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- Swapping `A` and `K` intertwines `(pre f).app ((ihom K).obj E)` with
`(ihom K).map ((pre f).app E)`. -/
private theorem functorSwapHom_pre {A B : SSet.{u}} (f : A ⟶ B) (K E : SSet.{u}) :
    (pre f).app ((ihom K).obj E) ≫ functorSwapHom A K E =
      functorSwapHom B K E ≫ (ihom K).map ((pre f).app E) := by
  let Z := (ihom B).obj ((ihom K).obj E)
  have nat : swapTensor A K Z ≫ (K ◁ (f ▷ Z)) = (f ▷ (K ⊗ Z)) ≫ swapTensor B K Z := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [swapTensor]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [swapTensor]
  apply uncurry_injective
  apply uncurry_injective
  have h : uncurry ((pre f).app ((ihom K).obj E)) = f ▷ Z ≫ uncurry (𝟙 Z) := by
    rw [← uncurry_pre_app, Category.id_comp]
  rw [uncurry_uncurry_comp_functorSwapHom, h, uncurry_natural_left, uncurry_natural_right,
    uncurry_pre_app, ← Category.id_comp (functorSwapHom B K E),
    uncurry_uncurry_comp_functorSwapHom, ← Category.assoc, nat, Category.assoc]

/-- An edge in `(ihom K).obj E` is an equivalence iff its evaluation at every vertex of `K` is. -/
theorem isEquivalenceEdge_ihom_iff {K E : SSet.{u}} [E.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj E) :
    IsEquivalenceEdge e ↔ ∀ k : K _⦋0⦌, IsEquivalenceEdge (e ≫ evalAtVertex k E) := by
  rw [isEquivalenceEdge_iff_pointwise]
  refine forall_congr' fun k ↦ ?_
  change IsEquivalenceEdge (sliceRight (uncurry e) k) ↔ IsEquivalenceEdge (e ≫ evalAtVertex k E)
  rw [sliceRight, comp_evalAtVertex]

private theorem uncurry_app_zero' {K T Y : SSet.{u}} (G : T ⟶ (ihom K).obj Y) (k : K _⦋0⦌)
    (t : T _⦋0⦌) :
    (uncurry G).app (op ⦋0⦌) (k, t) = (G ≫ evalAtVertex k Y).app (op ⦋0⦌) t := by
  rw [comp_evalAtVertex]
  refine congrArg ((uncurry G).app (op ⦋0⦌)) (Prod.ext ?_ rfl)
  have hconst : (SSet.const k : T ⟶ K).app (op ⦋0⦌) t = k := by
    change K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op k = k
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from SimplexCategory.hom_zero_zero _]
    exact ConcreteCategory.congr_hom (K.map_id _) k
  exact hconst.symm

private theorem functionSpaceVertexEquiv_symm_comp_ihom_map {A T Y E : SSet.{u}}
    (G : T ⟶ (ihom A).obj Y) (f : Y ⟶ E) (t : T _⦋0⦌) :
    (functionSpaceVertexEquiv A E).symm ((G ≫ (ihom A).map f).app (op ⦋0⦌) t) =
      (functionSpaceVertexEquiv A Y).symm (G.app (op ⦋0⦌) t) ≫ f := by
  obtain ⟨g, hg⟩ := (functionSpaceVertexEquiv A Y).surjective (G.app (op ⦋0⦌) t)
  rw [← hg, Equiv.symm_apply_apply, Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_post, hg]
  rfl

private theorem functorSwapHom_evalAtVertex' (A K E : SSet.{u}) (k : K _⦋0⦌) :
    functorSwapHom A K E ≫ evalAtVertex k _ = (ihom A).map (evalAtVertex k E) :=
  functorSwapIso_hom_evalAtVertex A K E k

/-- Isomorphism
`functorSubcategory A ((ihom K).obj E) P_K ≅ (ihom K).obj (functorSubcategory A E P)`
whenever `P_K` is the pointwise condition for `P`. -/
private noncomputable def functorSubcategorySwapIso {A K E : SSet.{u}}
    {P : (A ⟶ E) → Prop} {P_K : (A ⟶ (ihom K).obj E) → Prop}
    (hP : ∀ F : A ⟶ (ihom K).obj E, P_K F ↔ ∀ k : K _⦋0⦌, P (F ≫ evalAtVertex k E)) :
    (functorSubcategory A ((ihom K).obj E) P_K : SSet.{u}) ≅
      (ihom K).obj (functorSubcategory A E P : SSet.{u}) := by
  let i := (functorSubcategory A ((ihom K).obj E) P_K).ι
  let j := (functorSubcategory A E P).ι
  let G := i ≫ functorSwapHom A K E
  have hG (k : K _⦋0⦌) : G ≫ evalAtVertex k _ = i ≫ (ihom A).map (evalAtVertex k E) := by
    rw [Category.assoc, functorSwapHom_evalAtVertex']
  let L := liftFunctors (R := P) (uncurry G) fun ⟨k, t⟩ ↦ by
    rw [uncurry_app_zero', hG, functionSpaceVertexEquiv_symm_comp_ihom_map]
    exact (hP _).1 (property_of_hom (𝟙 _) t) k
  have hφ : curry L ≫ (ihom K).map j = G := by
    rw [← curry_natural_right, liftFunctors_ι, curry_uncurry]
  let M := (ihom K).map j ≫ functorSwapHom K A E
  let ψ := liftFunctors (R := P_K) M fun t ↦ (hP _).2 fun k ↦ by
    have hM : M ≫ (ihom A).map (evalAtVertex k E) = evalAtVertex k _ ≫ j := by
      rw [Category.assoc, ← functorSwapHom_evalAtVertex',
        functorSwapHom_comp_functorSwapHom_assoc, ihom_map_comp_evalAtVertex]
    rw [← functionSpaceVertexEquiv_symm_comp_ihom_map, hM]
    exact property_of_hom (𝟙 _) ((evalAtVertex k _).app (op ⦋0⦌) t)
  refine ⟨curry L, ψ, ?_, ?_⟩
  · rw [← cancel_mono i, Category.assoc, liftFunctors_ι, Category.id_comp]
    dsimp only [M]
    rw [reassoc_of% hφ]
    dsimp only [G]
    rw [Category.assoc, functorSwapHom_comp_functorSwapHom, Category.comp_id]
  · rw [← cancel_mono ((ihom K).map j), Category.assoc, hφ, Category.id_comp]
    dsimp only [G]
    rw [liftFunctors_ι_assoc]
    dsimp only [M]
    rw [Category.assoc, functorSwapHom_comp_functorSwapHom, Category.comp_id]

private theorem functorSubcategorySwapIso_hom_comp {A K E : SSet.{u}}
    {P : (A ⟶ E) → Prop} {P_K : (A ⟶ (ihom K).obj E) → Prop}
    (hP : ∀ F : A ⟶ (ihom K).obj E, P_K F ↔ ∀ k : K _⦋0⦌, P (F ≫ evalAtVertex k E)) :
    (functorSubcategorySwapIso hP).hom ≫ (ihom K).map (functorSubcategory A E P).ι =
      (functorSubcategory A ((ihom K).obj E) P_K).ι ≫ functorSwapHom A K E := by
  dsimp only [functorSubcategorySwapIso]
  rw [← curry_natural_right, liftFunctors_ι, curry_uncurry]

/-- Arrow isomorphism identifying `restrictFunctors f` for `(ihom K).obj E` with `(ihom K).map`
applied to `restrictFunctors f` for `E`. -/
theorem nonempty_restrictFunctorsSwapArrowIso {A B K E : SSet.{u}} (f : A ⟶ B)
    {P : (B ⟶ E) → Prop} {P_K : (B ⟶ (ihom K).obj E) → Prop}
    {Q : (A ⟶ E) → Prop} {Q_K : (A ⟶ (ihom K).obj E) → Prop}
    (hP : ∀ F : B ⟶ (ihom K).obj E, P_K F ↔ ∀ k : K _⦋0⦌, P (F ≫ evalAtVertex k E))
    (hQ : ∀ F : A ⟶ (ihom K).obj E, Q_K F ↔ ∀ k : K _⦋0⦌, Q (F ≫ evalAtVertex k E))
    (h : ∀ F, P F → Q (f ≫ F)) (h_K : ∀ F, P_K F → Q_K (f ≫ F)) :
    Nonempty (Arrow.mk (restrictFunctors f h_K) ≅
      Arrow.mk ((ihom K).map (restrictFunctors f h))) :=
  ⟨Arrow.isoMk (functorSubcategorySwapIso hP) (functorSubcategorySwapIso hQ) (by
    change (functorSubcategorySwapIso hP).hom ≫ (ihom K).map (restrictFunctors f h) =
      restrictFunctors f h_K ≫ (functorSubcategorySwapIso hQ).hom
    rw [← cancel_mono ((ihom K).map (functorSubcategory A E Q).ι), Category.assoc, Category.assoc,
      ← Functor.map_comp, restrictFunctors_ι, Functor.map_comp,
      reassoc_of% (functorSubcategorySwapIso_hom_comp hP),
      functorSubcategorySwapIso_hom_comp hQ, restrictFunctors_ι_assoc, functorSwapHom_pre])⟩

/-- If `f` restricts equivalently, then it restricts equivalently to the functors to the cotensor
`Fun(K, E)` that have the given properties at each vertex of `K`. -/
theorem RestrictsEquivalently.cotensor {A B E : SSet.{u}} [E.Quasicategory] {f : A ⟶ B}
    {P : (B ⟶ E) → Prop} {Q : (A ⟶ E) → Prop} (hf : RestrictsEquivalently f P Q) (K : SSet.{u}) :
    RestrictsEquivalently f (fun F : B ⟶ (ihom K).obj E ↦ ∀ k : K _⦋0⦌, P (F ≫ evalAtVertex k E))
      fun F ↦ ∀ k : K _⦋0⦌, Q (F ≫ evalAtVertex k E) := by
  obtain ⟨h, hf⟩ := hf
  have : (functorSubcategory B E P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (functorSubcategory A E Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  exact ⟨fun F hF k ↦ by rw [Category.assoc]; exact h _ (hF k),
    (categoricalEquivalences.arrow_mk_iso_iff (nonempty_restrictFunctorsSwapArrowIso f
      (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) h _).some).2
        (PresheafToposCotensors.categoricalEquivalences_ihom_map hf)⟩

end HigherAlgebra.Quasicategory
