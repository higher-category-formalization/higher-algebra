module

public import HigherAlgebra.Localization.FiberwiseEquivalences
public import HigherAlgebra.Topology.LittleCubesWreathOvercategory.OpenCoverBorel
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter2.FibrationClasses
public import HigherToposTheory.Chapter3.MappingRightFibration
public import LeanFormalizations.Quasicategories.SimplicialDependentProduct
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import HigherAlgebra.SimplicialSet.FibrationBaseChange
import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Borel gluing and fiberwise weak equivalence recognition for right fibrations

This module provides reusable simplicial-homotopy lemmas for recognizing weak homotopy
equivalences on total spaces of right fibrations and their Borel diagonals from fiberwise weak
homotopy equivalences.
-/

@[expose] public section

open CategoryTheory HigherToposTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory.BisimplicialDiagonal
open HigherAlgebra.Localization HigherAlgebra.SimplicialSet
open LeanFormalizations.Quasicategories (rightFibrations rightHornInclusions leftFibrations
  kanComplex_standardPoint kanComplex_pullback_of_rightFibrations
  isIso_toKanHomotopyCategory_map_iff_of_kan vertexFiberMap)
open scoped Simplicial

universe u

namespace HigherAlgebra.Topology

noncomputable section

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.ContainsIdentities := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private local instance : simplicialGeometricWeakEquivalences.{u}.RespectsIso := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- A coproduct of right fibrations over `K` is a right fibration over `K`. -/
private theorem rightFibrations_sigmaDesc {K : SSet.{u}} {I : Type u} (X : I → SSet.{u})
    (p : ∀ i, X i ⟶ K) (hp : ∀ i, rightFibrations (p i)) :
    rightFibrations (Sigma.desc p) := by
  intro A B j hj
  induction hj with
  | @intro n k hk =>
  refine ⟨fun {f g} sq ↦ ?_⟩
  let constI : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj I
  let tag : (∐ X) ⟶ constI := Sigma.desc fun i ↦ { app := fun _ ↦ TypeCat.ofHom fun _ ↦ i }
  have htag_ι (i : I) (d : SimplexCategoryᵒᵖ) (x : (X i).obj d) :
      tag.app d ((Sigma.ι X i).app d x) = i := by
    change (Sigma.ι X i ≫ tag).app d x = i
    rw [Sigma.ι_comp_desc]; rfl
  let evalIso (d : SimplexCategoryᵒᵖ) : (∐ X).obj d ≅ Σ i : I, (X i).obj d :=
    (Limits.colimitObjIsoColimitCompEvaluation (Discrete.functor X) d) ≪≫
      (Limits.HasColimit.isoOfNatIso
        (Discrete.natIso (F := Discrete.functor X ⋙ (CategoryTheory.evaluation _ _).obj d)
          (G := Discrete.functor fun i ↦ (X i).obj d) fun _ ↦ Iso.refl _)) ≪≫
      (Types.coproductIso (fun i ↦ (X i).obj d))
  have evalIso_ι (i : I) (d : SimplexCategoryᵒᵖ) (x : (X i).obj d) :
      (evalIso d).hom ((Sigma.ι X i).app d x) = ⟨i, x⟩ := by
    have h : (Sigma.ι X i).app d ≫ (evalIso d).hom =
        TypeCat.ofHom (fun x : (X i).obj d ↦ (⟨i, x⟩ : Σ j : I, (X j).obj d)) := by
      dsimp only [evalIso, Sigma.ι]
      rw [Iso.trans_hom, ← Category.assoc, colimitObjIsoColimitCompEvaluation_ι_app_hom,
        Iso.trans_hom, ← Category.assoc, HasColimit.ι_isoOfNatIso_hom]
      simp only [Discrete.natIso_hom_app, Iso.refl_hom, Category.id_comp, Types.coproductIso]
      exact colimit.ι_desc _ _
    exact ConcreteCategory.congr_hom h x
  have hmem : ∀ (d : SimplexCategoryᵒᵖ) (z : (∐ X).obj d),
      ∃ i : I, ∃ x : (X i).obj d, (Sigma.ι X i).app d x = z := by
    intro d z
    let p' := (evalIso d).hom z
    refine ⟨p'.1, p'.2, (ConcreteCategory.bijective_of_isIso (evalIso d).hom).injective ?_⟩
    exact (evalIso_ι p'.1 d p'.2).trans rfl
  have hι_inj (i : I) (d : SimplexCategoryᵒᵖ) : Function.Injective ((Sigma.ι X i).app d) := by
    intro x₁ x₂ h
    have h' : (⟨i, x₁⟩ : Σ j : I, (X j).obj d) = ⟨i, x₂⟩ :=
      (evalIso_ι i d x₁).symm.trans ((congrArg (evalIso d).hom h).trans (evalIso_ι i d x₂))
    exact eq_of_heq (Sigma.ext_iff.mp h').2
  let mkVert (a : Fin (n + 2)) : (Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
    stdSimplex.obj₀Equiv.symm a
  have hk_mem : mkVert k ∈ (horn (n + 1) k : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
    change Set.range (SimplexCategory.Hom.toOrderHom (stdSimplex.objEquiv (mkVert k))) ∪ {k} ≠ Set.univ
    intro hEq
    have hne : ∃ c : Fin (n + 2), c ≠ k := by
      by_cases hk0 : k = 0
      · exact ⟨1, by rw [hk0]; exact Fin.zero_ne_one.symm⟩
      · exact ⟨0, Ne.symm hk0⟩
    obtain ⟨c, hc⟩ := hne
    have hmemc : c ∈ Set.range (SimplexCategory.Hom.toOrderHom (stdSimplex.objEquiv (mkVert k))) ∪ {k} :=
      hEq.symm ▸ Set.mem_univ c
    rcases hmemc with ⟨t, ht⟩ | hck
    · have : k = c := ht
      exact hc this.symm
    · exact hc hck
  let v₀ : (Λ[n + 1, k] : SSet.{u}) _⦋0⦌ := ⟨mkVert k, hk_mem⟩
  let i₀ : I := (f ≫ tag).app (op ⦋0⦌) v₀
  have htag_const : ∀ (d : SimplexCategoryᵒᵖ) (y : (Λ[n + 1, k] : SSet.{u}).obj d),
      (f ≫ tag).app d y = i₀ := by
    have hconst_map : ∀ {d₁ d₂ : SimplexCategoryᵒᵖ} (α : d₁ ⟶ d₂) (y : (Λ[n + 1, k] : SSet.{u}).obj d₁),
        (f ≫ tag).app d₂ ((Λ[n + 1, k] : SSet.{u}).map α y) = (f ≫ tag).app d₁ y := by
      intro d₁ d₂ α y
      exact ConcreteCategory.congr_hom ((f ≫ tag).naturality α) y
    intro d y
    let pt0 : ⦋0⦌ ⟶ d.unop := SimplexCategory.Hom.mk (OrderHom.const _ (0 : Fin (d.unop.len + 1)))
    have hy0 := hconst_map pt0.op y
    rw [← hy0]
    let v : (Λ[n + 1, k] : SSet.{u}) _⦋0⦌ := (Λ[n + 1, k] : SSet.{u}).map pt0.op y
    let a : Fin (n + 2) := stdSimplex.obj₀Equiv v.1
    have hv_eq : v.1 = mkVert a := (stdSimplex.obj₀Equiv.symm_apply_apply v.1).symm
    by_cases hak : a = k
    · have hveq : v = v₀ := Subtype.ext (hv_eq.trans (by rw [hak]))
      change (f ≫ tag).app (op ⦋0⦌) v = i₀
      rw [hveq]
    · have hthird : ∃ c : Fin (n + 2), c ≠ a ∧ c ≠ k := by
        have hnot : Set.range (SimplexCategory.Hom.toOrderHom (stdSimplex.objEquiv v.1)) ∪ {k} ≠ Set.univ := v.2
        have hex : ∃ c : Fin (n + 2),
            c ∉ Set.range (SimplexCategory.Hom.toOrderHom (stdSimplex.objEquiv v.1)) ∪ {k} := by
          by_contra h; push Not at h
          exact hnot (Set.eq_univ_of_forall h)
        obtain ⟨c, hc⟩ := hex
        rw [Set.mem_union, Set.mem_singleton_iff, not_or] at hc
        refine ⟨c, ?_, hc.2⟩
        intro hca
        apply hc.1
        refine ⟨0, ?_⟩
        rw [hv_eq]
        exact hca.symm
      obtain ⟨c, hca, hck⟩ := hthird
      let eHom : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
        SimplexCategory.Hom.mk
          ⟨fun t ↦ if t = 0 then min a k else max a k, fun t₁ t₂ h ↦ by
            fin_cases t₁ <;> fin_cases t₂
            · exact le_rfl
            · exact min_le_max
            · simp at h
            · exact le_rfl⟩
      have he_mem : stdSimplex.objEquiv.{u}.symm eHom ∈
          (horn (n + 1) k : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
        change Set.range (SimplexCategory.Hom.toOrderHom (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm eHom))) ∪ {k} ≠ Set.univ
        rw [Equiv.apply_symm_apply]
        intro hEq
        have hc_in : c ∈ Set.range (SimplexCategory.Hom.toOrderHom eHom) ∪ {k} :=
          hEq.symm ▸ Set.mem_univ c
        rcases hc_in with ⟨t, ht⟩ | hck'
        · fin_cases t
          · change min a k = c at ht
            rcases min_choice a k with hmin | hmin <;> rw [hmin] at ht
            · exact hca ht.symm
            · exact hck ht.symm
          · change max a k = c at ht
            rcases max_choice a k with hmax | hmax <;> rw [hmax] at ht
            · exact hca ht.symm
            · exact hck ht.symm
        · exact hck hck'
      let e : (Λ[n + 1, k] : SSet.{u}) _⦋1⦌ := ⟨stdSimplex.objEquiv.symm eHom, he_mem⟩
      have h0 := hconst_map (SimplexCategory.δ (1 : Fin 2)).op e
      have h1 := hconst_map (SimplexCategory.δ (0 : Fin 2)).op e
      have he0 : (Λ[n + 1, k] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op e =
          if a ≤ k then v else v₀ := by
        apply Subtype.ext
        apply stdSimplex.obj₀Equiv.injective
        split_ifs with hle
        · change min a k = a; exact min_eq_left hle
        · change min a k = k; exact min_eq_right (le_of_not_ge hle)
      have he1 : (Λ[n + 1, k] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op e =
          if a ≤ k then v₀ else v := by
        apply Subtype.ext
        apply stdSimplex.obj₀Equiv.injective
        split_ifs with hle
        · change max a k = k; exact max_eq_right hle
        · change max a k = a; exact max_eq_left (le_of_not_ge hle)
      change (f ≫ tag).app (op ⦋0⦌) v = i₀
      split_ifs at he0 he1
      · rw [← he0, h0, ← h1, he1]
      · rw [← he1, h1, ← h0, he0]
  have hfac : ∀ (d : SimplexCategoryᵒᵖ) (y : (Λ[n + 1, k] : SSet.{u}).obj d),
      ∃ x : (X i₀).obj d, (Sigma.ι X i₀).app d x = f.app d y := by
    intro d y
    obtain ⟨i, x, hix⟩ := hmem d (f.app d y)
    have hi : i = i₀ := by
      have h1 := htag_ι i d x
      rw [hix] at h1
      exact h1.symm.trans (htag_const d y)
    subst hi
    exact ⟨x, hix⟩
  let f₀ : (Λ[n + 1, k] : SSet.{u}) ⟶ X i₀ :=
    { app := fun d ↦ TypeCat.ofHom fun y ↦ (hfac d y).choose
      naturality := fun d₁ d₂ α ↦ by
        ext y
        apply hι_inj i₀ d₂
        have h1 : (Sigma.ι X i₀).app d₂ ((X i₀).map α (hfac d₁ y).choose) =
            (∐ X).map α ((Sigma.ι X i₀).app d₁ (hfac d₁ y).choose) :=
          ConcreteCategory.congr_hom ((Sigma.ι X i₀).naturality α) _
        change (Sigma.ι X i₀).app d₂ (hfac d₂ ((Λ[n + 1, k] : SSet.{u}).map α y)).choose =
          (Sigma.ι X i₀).app d₂ ((X i₀).map α (hfac d₁ y).choose)
        rw [h1, (hfac d₁ y).choose_spec, (hfac d₂ ((Λ[n + 1, k] : SSet.{u}).map α y)).choose_spec]
        exact ConcreteCategory.congr_hom (f.naturality α) y }
  have hf₀ : f₀ ≫ Sigma.ι X i₀ = f := by
    ext d y; exact (hfac d y).choose_spec
  have sq₀ : CommSq f₀ (horn (n + 1) k).ι (p i₀) g :=
    ⟨by rw [← Sigma.ι_comp_desc p i₀, ← Category.assoc, hf₀]; exact sq.w⟩
  have : HasLiftingProperty (horn (n + 1) k).ι (p i₀) :=
    hp i₀ _ (rightHornInclusions.intro k hk)
  exact ⟨⟨sq₀.lift ≫ Sigma.ι X i₀,
    by rw [← Category.assoc, sq₀.fac_left, hf₀],
    by rw [Category.assoc, Sigma.ι_comp_desc, sq₀.fac_right]⟩⟩

/-- For any quasicategory `K`, simplicial object `B : SimplexCategoryᵒᵖ ⥤ Over K` of right
fibrations, and right fibration `T : Over K`, if `j : diagonalOver B ⟶ T` induces weak homotopy
equivalences on all vertex fibers over `K`, then `j.left` is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_diagonalOver_of_fibers {K : SSet.{u}} [K.Quasicategory]
    (B : SimplexCategoryᵒᵖ ⥤ Over K) (hB : ∀ n, rightFibrations (B.obj n).hom)
    (T : Over K) (hT : rightFibrations T.hom)
    (j : diagonalOver B ⟶ T)
    (hfib : ∀ x : K _⦋0⦌, simplicialGeometricWeakEquivalences
      (vertexFiberMap (diagonalOver B).hom T.hom j.left (Over.w j) (SSet.const x))) :
    simplicialGeometricWeakEquivalences j.left := by
  have hEq : IsEquivalenceAfterInverting (∅ : Set ((Δ[1] : SSet.{u}) ⟶ K)) j :=
    isEquivalenceAfterInverting_of_fibers j hT
      (simplicialGeometricWeakEquivalences_fiberToUndercategory_diagonalOver B hB) hfib
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let toPt : K ⟶ (Δ[0] : SSet.{u}) := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hleft : leftFibrations (𝟙 (Δ[0] : SSet.{u})) := MorphismProperty.of_isIso _ _
  have hpb := hEq.of_isPullback (W := ∅) (D := (Δ[0] : SSet.{u})) (L := toPt)
    (fun _ h ↦ h.elim) hleft
    (X := (diagonalOver B).left) (Y := T.left)
    (x := 𝟙 _) (x' := (diagonalOver B).hom ≫ toPt)
    (y := 𝟙 _) (y' := T.hom ≫ toPt)
    (k := j.left)
    (IsPullback.of_horiz_isIso (CommSq.mk (by simp)))
    (IsPullback.of_horiz_isIso (CommSq.mk (by simp)))
    (by simp)
    (by rw [← Category.assoc, Over.w j])
  exact hpb

private theorem we_of_rightFibration_vertexFibers {K E₁ E₂ : SSet.{u}}
    {p₁ : E₁ ⟶ K} {p₂ : E₂ ⟶ K}
    (hp₁ : rightFibrations p₁) (hp₂ : rightFibrations p₂)
    (f : E₁ ⟶ E₂) (hf : f ≫ p₂ = p₁)
    (hfib : ∀ x : K _⦋0⦌, simplicialGeometricWeakEquivalences
      (vertexFiberMap p₁ p₂ f hf (SSet.const x))) :
    simplicialGeometricWeakEquivalences f := by
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  refine HigherToposTheory.GerbeCohomologyClassification.simplicialGeometricWeakEquivalences_of_rightFibration_fiberwise
    (S := K) (P := Over.mk p₁) (Q := Over.mk p₂) (Over.homMk f hf) hp₁ hp₂ fun v ↦ ?_
  let x : K _⦋0⦌ := SSet.yonedaEquiv v
  let cx : (Δ[0] : SSet.{u}) ⟶ K := SSet.const x
  have hv : v = cx := SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const x).symm
  rw [hv]
  change LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
    (vertexFiberMap p₁ p₂ f hf cx)
  have : (pullback p₁ cx).KanComplex := kanComplex_pullback_of_rightFibrations p₁ hp₁ cx
  have : (pullback p₂ cx).KanComplex := kanComplex_pullback_of_rightFibrations p₂ hp₂ cx
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (hfib x))

/-- The induced map on fibers over a vertex `x : B₁ _⦋0⦌` for a commutative square
`f ≫ p₂ = p₁ ≫ f₀`. -/
def fiberMapOfSquare {E₁ E₂ B₁ B₂ : SSet.{u}}
    {p₁ : E₁ ⟶ B₁} {p₂ : E₂ ⟶ B₂}
    (f : E₁ ⟶ E₂) (f₀ : B₁ ⟶ B₂) (hsq : f ≫ p₂ = p₁ ≫ f₀) (x : B₁ _⦋0⦌) :
    pullback p₁ (SSet.const (X := (Δ[0] : SSet.{u})) x) ⟶
      pullback p₂ (SSet.const (X := (Δ[0] : SSet.{u})) (f₀.app (op ⦋0⦌) x)) :=
  pullback.lift
    (pullback.fst p₁ (SSet.const (X := (Δ[0] : SSet.{u})) x) ≫ f)
    (pullback.snd p₁ (SSet.const (X := (Δ[0] : SSet.{u})) x))
    (by
      rw [Category.assoc, hsq, ← Category.assoc, pullback.condition, Category.assoc,
        SSet.const_comp x f₀])

/-- A map between right fibrations over weakly equivalent Kan complexes that induces weak homotopy
equivalences on all vertex fibers is a weak homotopy equivalence on total spaces. -/
theorem simplicialGeometricWeakEquivalences_of_rightFibration_over_kanEquiv
    {E₁ E₂ B₁ B₂ : SSet.{u}} [B₁.KanComplex] [B₂.KanComplex]
    {p₁ : E₁ ⟶ B₁} {p₂ : E₂ ⟶ B₂}
    (hp₁ : rightFibrations p₁) (hp₂ : rightFibrations p₂)
    (f : E₁ ⟶ E₂) (f₀ : B₁ ⟶ B₂) (hsq : f ≫ p₂ = p₁ ≫ f₀)
    (hf₀ : simplicialGeometricWeakEquivalences f₀)
    (hfib : ∀ x : B₁ _⦋0⦌,
      simplicialGeometricWeakEquivalences (fiberMapOfSquare f f₀ hsq x)) :
    simplicialGeometricWeakEquivalences f := by
  let P := pullback p₂ f₀
  let pb1 : P ⟶ E₂ := pullback.fst p₂ f₀
  let pb2 : P ⟶ B₁ := pullback.snd p₂ f₀
  let liftF : E₁ ⟶ P := pullback.lift f p₁ hsq
  have hpb2 : rightFibrations pb2 :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback p₂ f₀) hp₂
  have hpb1_we : simplicialGeometricWeakEquivalences pb1 := by
    have hcart : IsCartesianFibration p₂ :=
      ((isRightFibration_iff_rightFibrations p₂).2 hp₂).isCartesianFibration
    have he : SSet.categoricalEquivalences f₀ :=
      (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_kanComplex_and_isIso f₀).2
        ⟨inferInstance,
          (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f₀).1 hf₀⟩
    have hc := isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hcart
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f₀ he)
    exact simplicialGeometricWeakEquivalences_of_categoricalEquivalences hc.categoricalEquivalences
  have hlift_we : simplicialGeometricWeakEquivalences liftF := by
    refine we_of_rightFibration_vertexFibers hp₁ hpb2 liftF
      (pullback.lift_snd f p₁ hsq) fun x ↦ ?_
    let fx : B₂ _⦋0⦌ := f₀.app (op ⦋0⦌) x
    let cx : (Δ[0] : SSet.{u}) ⟶ B₁ := SSet.const x
    let cfx : (Δ[0] : SSet.{u}) ⟶ B₂ := SSet.const fx
    have hIso : IsPullback (pullback.fst pb2 cx ≫ pb1)
        (pullback.snd pb2 cx) p₂ cfx := by
      have h1 := IsPullback.of_hasPullback pb2 cx
      have h2 := IsPullback.of_hasPullback p₂ f₀
      have hcomp := h1.paste_horiz h2
      rw [SSet.const_comp] at hcomp
      exact hcomp
    let e : pullback pb2 cx ≅ pullback p₂ cfx := hIso.isoPullback
    have hcomp : vertexFiberMap p₁ pb2 liftF (pullback.lift_snd f p₁ hsq) cx ≫ e.hom =
        fiberMapOfSquare f f₀ hsq x := by
      apply pullback.hom_ext
      · dsimp [vertexFiberMap, fiberMapOfSquare]
        rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst_assoc,
          pullback.lift_fst, Category.assoc, pullback.lift_fst]
      · dsimp [vertexFiberMap, fiberMapOfSquare]
        rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd, pullback.lift_snd]
    exact simplicialGeometricWeakEquivalences.of_postcomp _ e.hom
      (simplicialGeometricWeakEquivalences.of_isIso e.hom) (hcomp.symm ▸ hfib x)
  have hfac : liftF ≫ pb1 = f := pullback.lift_fst f p₁ hsq
  rw [← hfac]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hlift_we hpb1_we

section PosetReplacementComparison

private def sigmaMapFunctorComparison.{u_p, v, w, v', w'}
    {C : Type v} [Category.{w} C] [HasCoproducts.{u_p} C]
    {D : Type v'} [Category.{w'} D] [HasCoproducts.{u_p} D]
    (G : C ⥤ D) {I : Type u_p} (F : I → C) :
    (∐ fun i ↦ G.obj (F i)) ⟶ G.obj (∐ F) :=
  Sigma.desc fun i ↦ G.map (Sigma.ι F i)

private theorem isIso_sigmaMapFunctorComparison.{u_p, v, w, v', w'}
    {C : Type v} [Category.{w} C] [HasCoproducts.{u_p} C]
    {D : Type v'} [Category.{w'} D] [HasCoproducts.{u_p} D]
    (G : C ⥤ D) [PreservesColimitsOfSize.{u_p, u_p} G]
    {I : Type u_p} (F : I → C) : IsIso (sigmaMapFunctorComparison G F) := by
  let H := Discrete.functor F
  let e : Discrete.functor (fun i ↦ G.obj (F i)) ≅ H ⋙ G :=
    Discrete.natIso fun _ ↦ Iso.refl _
  let iso := HasColimit.isoOfNatIso e ≪≫ (preservesColimitIso G H).symm
  have he : sigmaMapFunctorComparison G F = iso.hom := by
    apply Sigma.hom_ext
    intro i
    dsimp only [sigmaMapFunctorComparison, iso, Iso.trans_hom, Iso.symm_hom, Sigma.ι]
    rw [Sigma.ι_comp_desc, HasColimit.ι_isoOfNatIso_hom_assoc, ι_preservesColimitIso_inv,
      Discrete.natIso_hom_app, Iso.refl_hom, Category.id_comp]
  rw [he]
  infer_instance

/-- Passing a colimit-preserving functor through the strict poset replacement. -/
@[no_expose] def posetReplacementFunctorIso.{u_p, v, w, v', w'}
    {P : Type u_p} [PartialOrder P]
    {C : Type v} [Category.{w} C] [HasCoproducts.{u_p} C]
    {D : Type v'} [Category.{w'} D] [HasCoproducts.{u_p} D]
    (F : P ⥤ C) (G : C ⥤ D) [PreservesColimitsOfSize.{u_p, u_p} G] :
    posetReplacement (F ⋙ G) ≅ posetReplacement F ⋙ G :=
  NatIso.ofComponents (fun n ↦ by
    let h := sigmaMapFunctorComparison G (fun c : (nerve P).obj n ↦ F.obj (nerveObjZero c))
    exact @asIso D _ _ _ h
      (isIso_sigmaMapFunctorComparison G (fun c : (nerve P).obj n ↦ F.obj (nerveObjZero c)))) (by
      intro m n j
      apply Sigma.hom_ext
      intro c
      change _ ≫ (posetReplacement (F ⋙ G)).map j ≫ sigmaMapFunctorComparison G _ =
        _ ≫ sigmaMapFunctorComparison G _ ≫ G.map ((posetReplacement F).map j)
      erw [← Category.assoc, posetReplacement_ι_map (F ⋙ G) j c, Category.assoc]
      unfold sigmaMapFunctorComparison
      erw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Functor.comp_map, ← G.map_comp, ← G.map_comp]
      exact congrArg G.map (posetReplacement_ι_map F j c).symm)

/-- Action of `(posetReplacementFunctorIso F G).hom` on the coproduct summand indexed by `c`. -/
@[reassoc]
theorem posetReplacementFunctorIso_hom_ι.{u_p, v, w, v', w'}
    {P : Type u_p} [PartialOrder P]
    {C : Type v} [Category.{w} C] [HasCoproducts.{u_p} C]
    {D : Type v'} [Category.{w'} D] [HasCoproducts.{u_p} D]
    (F : P ⥤ C) (G : C ⥤ D) [PreservesColimitsOfSize.{u_p, u_p} G]
    {n : SimplexCategoryᵒᵖ} (c : (nerve P).obj n) :
    Sigma.ι (fun c' : (nerve P).obj n ↦ (F ⋙ G).obj (nerveObjZero c')) c ≫
      (posetReplacementFunctorIso F G).hom.app n =
      G.map (Sigma.ι (fun c' : (nerve P).obj n ↦ F.obj (nerveObjZero c')) c) := by
  change Sigma.ι _ c ≫ sigmaMapFunctorComparison G _ = _
  exact Sigma.ι_comp_desc _ c

end PosetReplacementComparison

section TotalPosetDescent

open LeanFormalizations.Quasicategories (simplicialSlicePullback_isLeftAdjoint)

/-- Functor extracting the strict vertex fiber over `t : Δ[0] ⟶ K`. -/
abbrev vertexFiberFunctor {K : SSet.{u}} (t : (Δ[0] : SSet.{u}) ⟶ K) :=
  Over.pullback t ⋙ Over.forget (Δ[0] : SSet.{u})

/-- On morphisms in `Over K`, `vertexFiberFunctor t` agrees with `vertexFiberMap`. -/
theorem vertexFiberFunctor_map_eq {K : SSet.{u}} (t : (Δ[0] : SSet.{u}) ⟶ K)
    {X Y : Over K} (f : X ⟶ Y) :
    (vertexFiberFunctor t).map f = vertexFiberMap X.hom Y.hom f.left (Over.w f) t := by
  apply pullback.hom_ext
  · unfold vertexFiberMap
    rw [pullback.lift_fst]
    exact (isPullback_overPullbackMap t f).w
  · unfold vertexFiberMap
    rw [pullback.lift_snd]
    exact Over.w ((Over.pullback t).map f)

/-- Induced augmentation on strict vertex fibers over `t : Δ[0] ⟶ K`. -/
def vertexFiberAug {K : SSet.{u}} {J : Type*} [Category J] {B : J ⥤ Over K} {Z : Over K}
    (a : B ⟶ (Functor.const J).obj Z) (t : (Δ[0] : SSet.{u}) ⟶ K) :
    B ⋙ vertexFiberFunctor t ⟶ (Functor.const J).obj (pullback Z.hom t) where
  app n := (vertexFiberFunctor t).map (a.app n)
  naturality m n f := by
    change (vertexFiberFunctor t).map (B.map f) ≫ (vertexFiberFunctor t).map (a.app n) =
      (vertexFiberFunctor t).map (a.app m) ≫ (𝟙 _)
    have h : B.map f ≫ a.app n = a.app m :=
      (a.naturality f).trans (Category.comp_id _)
    exact ((vertexFiberFunctor t).map_comp _ _ |>.symm).trans
      ((congrArg (vertexFiberFunctor t).map h).trans (Category.comp_id _).symm)

private def vertexDiagramProj {K : SSet.{u}} (B : SimplexCategoryᵒᵖ ⥤ Over K)
    (t : (Δ[0] : SSet.{u}) ⟶ K) : B ⋙ vertexFiberFunctor t ⟶ B ⋙ Over.forget K where
  app n := pullback.fst (B.obj n).hom t
  naturality _ _ f := (isPullback_overPullbackMap t (B.map f)).w

private theorem diagonalVertex_isPullback {K : SSet.{u}} (B : SimplexCategoryᵒᵖ ⥤ Over K)
    (t : (Δ[0] : SSet.{u}) ⟶ K) :
    IsPullback (diagonal.map (vertexDiagramProj B t)) (diagonalOver (B ⋙ Over.pullback t)).hom
      (diagonalOver B).hom t :=
  IsPullback.of_forall_isPullback_app fun n ↦ (IsPullback.of_hasPullback (B.obj n).hom t).app n

private def diagonalVertexIso {K : SSet.{u}} (B : SimplexCategoryᵒᵖ ⥤ Over K)
    (t : (Δ[0] : SSet.{u}) ⟶ K) :
    diagonal.obj (B ⋙ vertexFiberFunctor t) ≅ pullback (diagonalOver B).hom t :=
  (diagonalVertex_isPullback B t).isoPullback

/-- Augmentation `diagonalOver B ⟶ Z` in `Over K` induced by a bisimplicial augmentation over `K`. -/
def diagonalOverAug {K : SSet.{u}} {B : SimplexCategoryᵒᵖ ⥤ Over K} {Z : Over K}
    (a : B ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Z) : diagonalOver B ⟶ Z :=
  diagonalOverMap a ≫ (isoDiagonalOverConst Z).inv

/-- Underlying simplicial map of `diagonalOverAug a`. -/
theorem diagonalOverAug_left {K : SSet.{u}} {B : SimplexCategoryᵒᵖ ⥤ Over K} {Z : Over K}
    (a : B ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Z) :
    (diagonalOverAug a).left = diagonal.map (Functor.whiskerRight a (Over.forget K)) := by
  change diagonal.map (Functor.whiskerRight a (Over.forget K)) ≫ 𝟙 _ = _
  rw [Category.comp_id]

private theorem diagonalVertexIso_augmentation {K : SSet.{u}}
    {B : SimplexCategoryᵒᵖ ⥤ Over K} {Z : Over K}
    (a : B ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Z) (t : (Δ[0] : SSet.{u}) ⟶ K) :
    (diagonalVertexIso B t).hom ≫ vertexFiberMap (diagonalOver B).hom Z.hom (diagonalOverAug a).left
      (Over.w (diagonalOverAug a)) t =
    diagonal.map (vertexFiberAug a t) := by
  apply pullback.hom_ext
  · unfold vertexFiberMap
    erw [Category.assoc, pullback.lift_fst, ← Category.assoc, diagonalVertexIso,
      IsPullback.isoPullback_hom_fst, diagonalOverAug_left, ← diagonal.map_comp]
    let g := (Functor.const SimplexCategoryᵒᵖ).map (pullback.fst Z.hom t)
    have hg : diagonal.map g = pullback.fst Z.hom t := rfl
    erw [← hg, ← diagonal.map_comp]
    apply congrArg diagonal.map
    ext1 n
    exact ((isPullback_overPullbackMap t (a.app n)).w).symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem vertexReplacement_augmentation {K : SSet.{u}} {P : Type u} [PartialOrder P]
    (F : P ⥤ Over K) {Z : Over K}
    (a : F ⟶ (Functor.const P).obj Z) (t : (Δ[0] : SSet.{u}) ⟶ K)
    [PreservesColimitsOfSize.{u, u} (vertexFiberFunctor t)] :
    (posetReplacementFunctorIso F (vertexFiberFunctor t)).hom ≫
      vertexFiberAug (posetReplacementAug a) t =
    posetReplacementAug (vertexFiberAug a t) := by
  ext1 n
  apply Sigma.hom_ext
  intro c
  change _ ≫ ((posetReplacementFunctorIso F (vertexFiberFunctor t)).hom.app n ≫
    (vertexFiberFunctor t).map ((posetReplacementAug a).app n)) = _
  erw [← Category.assoc, posetReplacementFunctorIso_hom_ι F (vertexFiberFunctor t) c,
    ← Functor.map_comp, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
  rfl

private theorem rightFibrations_posetReplacement {K : SSet.{u}} {P : Type u} [PartialOrder P]
    (F : P ⥤ Over K)
    (h : ∀ p, rightFibrations (F.obj p).hom) (n : SimplexCategoryᵒᵖ) :
    rightFibrations ((posetReplacement F).obj n).hom := by
  let e := (posetReplacementFunctorIso F (Over.forget K)).app n
  have he : e.hom ≫ ((posetReplacement F).obj n).hom =
      Sigma.desc (fun c : (nerve P).obj n ↦ (F.obj (nerveObjZero c)).hom) := by
    apply Sigma.hom_ext
    intro c
    change _ ≫ (posetReplacementFunctorIso F (Over.forget K)).hom.app n ≫ _ = _
    erw [← Category.assoc, posetReplacementFunctorIso_hom_ι F (Over.forget K) c, Sigma.ι_comp_desc]
    exact Over.w (Sigma.ι (fun c : (nerve P).obj n ↦ F.obj (nerveObjZero c)) c)
  exact (rightFibrations.cancel_left_of_respectsIso e.hom _).1
    (he.symm ▸ rightFibrations_sigmaDesc _ _ (fun c ↦ h (nerveObjZero c)))

/-- Move the objectwise weak equivalence of a poset augmentation of right fibrations
to the total simplicial spaces, by the strict vertex fibers of their Borel diagonal. -/
theorem simplicialGeometricWeakEquivalences_totalPosetAug
    {K : SSet.{u}} [K.Quasicategory] {P : Type u} [PartialOrder P]
    (F : P ⥤ Over K) {Z : Over K} (a : F ⟶ (Functor.const P).obj Z)
    (hF : ∀ p, rightFibrations (F.obj p).hom) (hZ : rightFibrations Z.hom)
    (h : ∀ x : K _⦋0⦌, simplicialGeometricWeakEquivalences (diagonal.map
      (posetReplacementAug (vertexFiberAug a (SSet.const x))))) :
    simplicialGeometricWeakEquivalences (diagonalOverAug (posetReplacementAug a)).left := by
  apply simplicialGeometricWeakEquivalences_diagonalOver_of_fibers
    (posetReplacement F) (rightFibrations_posetReplacement F hF) Z hZ
  intro x
  let t : (Δ[0] : SSet.{u}) ⟶ K := SSet.const x
  have : (Over.pullback t).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint t
  let e := diagonal.map (posetReplacementFunctorIso F (vertexFiberFunctor t)).hom
  let i := (diagonalVertexIso (posetReplacement F) t).hom
  let m := vertexFiberMap (diagonalOver (posetReplacement F)).hom Z.hom
    (diagonalOverAug (posetReplacementAug a)).left (Over.w (diagonalOverAug (posetReplacementAug a))) t
  have hm : (e ≫ i) ≫ m = diagonal.map
      (posetReplacementAug (vertexFiberAug a t)) := by
    rw [Category.assoc, diagonalVertexIso_augmentation]
    exact (diagonal.map_comp _ _).symm.trans (congrArg diagonal.map (vertexReplacement_augmentation F a t))
  have hie : IsIso (e ≫ i) := by dsimp only [e, i]; infer_instance
  exact simplicialGeometricWeakEquivalences.of_precomp (e ≫ i) m
    (simplicialGeometricWeakEquivalences.of_isIso _) (hm.symm ▸ h x)

/-- Two-out-of-three comparison across augmented poset replacements: if `a` and `b` are
poset-Borel weak homotopy equivalences and `e : F ⟶ G` is a pointwise weak homotopy equivalence
commuting with `e₀ : A ⟶ B`, then `e₀` is a weak homotopy equivalence. -/
theorem we_postcomp_of_posetDiagonalComparison
    {P : Type u} [PartialOrder P] {F G : P ⥤ SSet.{u}} {A B : SSet.{u}}
    (e : F ⟶ G) (e₀ : A ⟶ B)
    (a : F ⟶ (Functor.const P).obj A) (b : G ⟶ (Functor.const P).obj B)
    (hcomm : ∀ p, a.app p ≫ e₀ = e.app p ≫ b.app p)
    (he : ∀ p, simplicialGeometricWeakEquivalences (e.app p))
    (ha : simplicialGeometricWeakEquivalences (diagonal.map (posetReplacementAug a)))
    (hb : simplicialGeometricWeakEquivalences (diagonal.map (posetReplacementAug b))) :
    simplicialGeometricWeakEquivalences e₀ := by
  have hcomm' (r : SimplexCategoryᵒᵖ) :
      (posetReplacementAug a).app r ≫ e₀ =
        (posetReplacementMap e).app r ≫ (posetReplacementAug b).app r := by
    apply Sigma.hom_ext
    intro c
    erw [Sigma.ι_comp_desc_assoc, Limits.Sigma.ι_map_assoc, Sigma.ι_comp_desc]
    exact hcomm (nerveObjZero c)
  have hsquare :
      diagonal.map (posetReplacementAug a) ≫ e₀ =
        diagonal.map (posetReplacementMap e) ≫ diagonal.map (posetReplacementAug b) := by
    apply NatTrans.ext
    funext r
    exact NatTrans.congr_app (hcomm' r) r
  have hcomp_we : simplicialGeometricWeakEquivalences
      (diagonal.map (posetReplacementAug a) ≫ e₀) := by
    rw [hsquare]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_posetDiagonalMap e he) hb
  exact simplicialGeometricWeakEquivalences.of_precomp
    (diagonal.map (posetReplacementAug a)) e₀ ha hcomp_we

end TotalPosetDescent

end

end HigherAlgebra.Topology
