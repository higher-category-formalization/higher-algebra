module

public import HigherAlgebra.Adjunction.UniversalArrowComposition
public import HigherAlgebra.Quasicategories.Collage
public import HigherAlgebra.Quasicategories.LiftMappingSpaces
import HigherAlgebra.Quasicategories.CollageRetraction
import HigherAlgebra.Quasicategories.MappingSpaceEquivalences
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Universal arrows from diagrams on a collage

Let `q : C ⟶ O` be a categorical fibration, and let `i : A ⟶ B` and `j : B ⟶ O` be maps. We consider
restriction along `i` from the lifts of `j` to the lifts of `i ≫ j`. An arrow `F ⟶ i ≫ F'` between
lifts is a diagram on the cylinder of `A`. Suppose that it extends to the cylinder of the collage of
`i` and the identity of `B`, such that the extension is constant on `B`. Then the arrow is
universal if the maps from the start of this extension to the diagram of a lift `F''` of `j` are
determined by their restriction to `A`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift lift_fst lift_fst_assoc)
open HigherAlgebra.Adjunction
open HigherToposTheory hiding rightMappingSpaceMap rightMappingSpace rightMappingSpace_kanComplex
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A B C O Y Y' : SSet.{u}} {q : C ⟶ O}

private theorem trivialKanFibrations_rightMappingSpaceMap {S T : SSet.{u}} (f : S ⟶ T)
    {x y : S _⦋0⦌} {x' y' : T _⦋0⦌} (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y')
    (h : trivialKanFibrations (rightMappingSpaceMapOfEq f hx hy)) :
    trivialKanFibrations (HigherToposTheory.rightMappingSpaceMap f x y) := by
  subst hx hy
  rwa [rightMappingSpaceMapOfEq_rfl] at h

/-- If restriction along `a` is a trivial Kan fibration on the space of maps from `h` to `k`, then
it is an equivalence between the mapping spaces of the simplicial sets of lifts. -/
private theorem hasSimplicialHomotopyInverse_sectionSpaceRestrictTo {g : Y ⟶ O} {g' : Y' ⟶ O}
    [(sectionSpace q g).Quasicategory] [(sectionSpace q g').Quasicategory] (a : Y' ⟶ Y)
    (ha : a ≫ g = g') {h k : Y ⟶ C} (hh : h ≫ q = g) (hk : k ≫ q = g) (w : h ≫ q = k ≫ q)
    (H : trivialKanFibrations (liftHomMap w a (Category.comp_id a))) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap (sectionSpaceRestrictTo q a ha)
      (sectionSpacePoint q g h hh) (sectionSpacePoint q g k hk)) := by
  subst hh
  have key : ∀ (g₀ : Y ⟶ O) (h₀ k₀ : Y ⟶ C) (e : g₀ = h ≫ q) (_ : h₀ = h) (_ : k₀ = k)
      (w₀ : h₀ ≫ q = g₀) (w₁ : k₀ ≫ q = g₀) (_ : (sectionSpace q g₀).Quasicategory)
      (_ : trivialKanFibrations (HigherToposTheory.rightMappingSpaceMap
        (sectionSpaceRestrictTo q a ((congrArg (a ≫ ·) e).trans ha)) (sectionSpacePoint q g₀ h₀ w₀)
        (sectionSpacePoint q g₀ k₀ w₁))),
      HasSimplicialHomotopyInverse (rightMappingSpaceMap (sectionSpaceRestrictTo q a ha)
        (sectionSpacePoint q (h ≫ q) h rfl) (sectionSpacePoint q (h ≫ q) k hk)) := by
    rintro _ _ _ rfl rfl rfl _ _ _ H₀
    exact Quasicategories.hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_geometric
      (HigherToposTheory.simplicialGeometricWeakEquivalences_of_trivialKanFibrations H₀)
  subst ha
  refine key (𝟙 Y ≫ h ≫ q) (𝟙 Y ≫ h) (𝟙 Y ≫ k) (Category.id_comp _) (Category.id_comp _)
    (Category.id_comp _) (Category.assoc _ _ _) (by rw [Category.assoc, w])
    (by rwa [Category.id_comp]) ?_
  exact trivialKanFibrations_rightMappingSpaceMap _ _ _ H

/-- Every vertex of the simplicial set of lifts is given by a lift. -/
theorem exists_sectionSpacePoint_eq {g : Y ⟶ O} (s : (sectionSpace q g) _⦋0⦌) :
    ∃ (h : Y ⟶ C) (hh : h ≫ q = g), sectionSpacePoint q g h hh = s := by
  let S := sectionSpaceHomEquiv q g Δ[0] (SSet.yonedaEquiv.symm s)
  let c : Y ⟶ Y ⊗ Δ[0] := lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  have hc : fst Y Δ[0] ≫ c = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
  refine ⟨c ≫ S.val, ?_, ?_⟩
  · rw [Category.assoc, S.2, lift_fst_assoc, Category.id_comp]
  · refine SSet.yonedaEquiv.symm.injective (sectionSpace_hom_ext ?_)
    rw [SSet.yonedaEquiv_symm_zero, sectionSpaceHomEquiv_const_sectionSpacePoint, reassoc_of% hc]

private theorem δ_yonedaEquiv {X : SSet.{u}} (E : Δ[1] ⟶ X) (k : Fin 2) :
    X.δ k (SSet.yonedaEquiv E) = SSet.yonedaEquiv (stdSimplex.δ k ≫ E) := by
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective E
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rfl

/-- The ends of a homotopy of lifts. -/
private theorem δ_sectionSpaceHomEquiv_symm {g : Y ⟶ O} {H : Y ⊗ Δ[1] ⟶ C}
    (hH : H ≫ q = fst Y Δ[1] ≫ g) {h : Y ⟶ C} (hh : h ≫ q = g) (k : Fin 2)
    (e : Y ◁ stdSimplex.δ k ≫ H = fst Y Δ[0] ≫ h) :
    (sectionSpace q g).δ k (SSet.yonedaEquiv ((sectionSpaceHomEquiv q g Δ[1]).symm ⟨H, hH⟩)) =
      sectionSpacePoint q g h hh := by
  rw [δ_yonedaEquiv]
  refine SSet.yonedaEquiv.symm.injective (sectionSpace_hom_ext ?_)
  rw [Equiv.symm_apply_apply, sectionSpaceHomEquiv_comp_parameter,
    Equiv.apply_symm_apply,
    SSet.yonedaEquiv_symm_zero, sectionSpaceHomEquiv_const_sectionSpacePoint]
  exact e

private theorem whiskerLeft_δ_one (Y : SSet.{u}) :
    Y ◁ stdSimplex.δ 1 = fst Y Δ[0] ≫ (ι₀ : Y ⟶ Y ⊗ Δ[1]) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [stdSimplex.δ_one_eq_const])

private theorem whiskerLeft_δ_zero (Y : SSet.{u}) :
    Y ◁ stdSimplex.δ 0 = fst Y Δ[0] ≫ (ι₁ : Y ⟶ Y ⊗ Δ[1]) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [stdSimplex.δ_zero_eq_const])

private theorem fst_injective {Y Z : SSet.{u}} {a b : Y ⟶ Z} (h : fst Y Δ[0] ≫ a = fst Y Δ[0] ≫ b) :
    a = b := by
  have h' := congrArg (lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·) h
  simpa only [lift_fst_assoc, Category.id_comp] using h'

private theorem whiskerLeft_sectionSpaceHomEquiv {g : Y ⟶ O} {x y : (sectionSpace q g) _⦋0⦌}
    (f : Edge x y) (k : Fin 2) {h : Y ⟶ C} (hh : h ≫ q = g)
    (e : (sectionSpace q g).δ k f.edge = sectionSpacePoint q g h hh) :
    Y ◁ stdSimplex.δ k ≫ (sectionSpaceHomEquiv q g Δ[1] (SSet.yonedaEquiv.symm f.edge)).val =
      fst Y Δ[0] ≫ h := by
  rw [← sectionSpaceHomEquiv_comp_parameter, stdSimplex.δ_comp_yonedaEquiv_symm, e,
    SSet.yonedaEquiv_symm_zero, sectionSpaceHomEquiv_const_sectionSpacePoint]

/-- The homotopy of an arrow between lifts starts at the lift of the source. -/
theorem ι₀_sectionSpaceHomEquiv {g : Y ⟶ O} {x y : (sectionSpace q g) _⦋0⦌} (f : Edge x y)
    {h : Y ⟶ C} (hh : h ≫ q = g) (hx : x = sectionSpacePoint q g h hh) :
    ι₀ ≫ (sectionSpaceHomEquiv q g Δ[1] (SSet.yonedaEquiv.symm f.edge)).val = h := by
  refine fst_injective ?_
  rw [← Category.assoc, ← whiskerLeft_δ_one]
  exact whiskerLeft_sectionSpaceHomEquiv f 1 hh (f.src_eq.trans hx)

/-- The homotopy of an arrow between lifts ends at the lift of the target. -/
theorem ι₁_sectionSpaceHomEquiv {g : Y ⟶ O} {x y : (sectionSpace q g) _⦋0⦌} (f : Edge x y)
    {h : Y ⟶ C} (hh : h ≫ q = g) (hy : y = sectionSpacePoint q g h hh) :
    ι₁ ≫ (sectionSpaceHomEquiv q g Δ[1] (SSet.yonedaEquiv.symm f.edge)).val = h := by
  refine fst_injective ?_
  rw [← Category.assoc, ← whiskerLeft_δ_zero]
  exact whiskerLeft_sectionSpaceHomEquiv f 0 hh (f.tgt_eq.trans hy)

private theorem isIso_homMk_of_edge_eq {X : SSet.{u}} [X.Quasicategory] {x y z : X _⦋0⦌}
    (e : Edge x y) (hz : e.edge = (Edge.id z).edge) : IsIso (homMk e) := by
  have hx : x = z := by rw [← e.src_eq, hz, (Edge.id z).src_eq]
  have hy : y = z := by rw [← e.tgt_eq, hz, (Edge.id z).tgt_eq]
  subst hx hy
  rw [show e = Edge.id _ from Edge.ext hz, SSet.HomotopyCategory.homMk_id]
  infer_instance

/-- Let `H` be a homotopy between diagrams on the collage of `i` and the identity of `B` that is
constant on `B` and that ends with the diagram of a lift `F'` of `j`. Its restriction to `A` is an
arrow `f` from a lift of `i ≫ j` to the restriction of `F'`. Suppose that maps from the start `h` of
`H` to the diagram of a lift `F''` are determined by their restriction to `A`. Then `f` is a
universal arrow with respect to `F''`. -/
theorem isUniversalArrowAt_sectionSpaceRestrictTo_of_collage [A.Quasicategory] [B.Quasicategory]
    [O.Quasicategory] (hq : categoricalFibrations q) {i : A ⟶ B} {j : B ⟶ O}
    [(sectionSpace q j).Quasicategory] [(sectionSpace q (i ≫ j)).Quasicategory]
    {F' F'' : B ⟶ C} (hF' : F' ≫ q = j) (hF'' : F'' ≫ q = j)
    {x : (sectionSpace q (i ≫ j)) _⦋0⦌}
    (f : Edge x ((sectionSpaceRestrictTo q i rfl).app (op ⦋0⦌) (sectionSpacePoint q j F' hF')))
    {h : collage i (𝟙 B) ⟶ C} {H : collage i (𝟙 B) ⊗ Δ[1] ⟶ C} (hH₀ : ι₀ ≫ H = h)
    (hH₁ : ι₁ ≫ H = collageToBase i (𝟙 B) ≫ F')
    (hH : H ≫ q = fst (collage i (𝟙 B)) Δ[1] ≫ collageToBase i (𝟙 B) ≫ j)
    (hB : collageInr i (𝟙 B) ▷ _ ≫ H = fst B Δ[1] ≫ F')
    (hA : collageInl i (𝟙 B) ▷ _ ≫ H =
      (sectionSpaceHomEquiv q (i ≫ j) Δ[1] (SSet.yonedaEquiv.symm f.edge)).val)
    (w : h ≫ q = (collageToBase i (𝟙 B) ≫ F'') ≫ q)
    (hu : trivialKanFibrations (liftHomMap w (collageInl i (𝟙 B)) (Category.comp_id _))) :
    IsUniversalArrowAt (sectionSpaceRestrictTo q i rfl) f (sectionSpacePoint q j F'' hF'') := by
  have := ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges _).1 hq).1
  let r := collageToBase i (𝟙 B)
  have := PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q (r ≫ j)
  let R := sectionSpaceRestrictTo q r (rfl : r ≫ j = _)
  let RA := sectionSpaceRestrictTo q (collageInl i (𝟙 B)) (g := r ≫ j) (g' := i ≫ j)
    (by rw [← Category.assoc, collageInl_toBase])
  let RB := sectionSpaceRestrictTo q (collageInr i (𝟙 B)) (g := r ≫ j) (g' := j)
    (by rw [← Category.assoc, collageInr_toBase, Category.id_comp])
  have hRA : R ≫ RA = sectionSpaceRestrictTo q i rfl :=
    (sectionSpaceRestrictTo_comp _ _ _ _ _).trans
      (sectionSpaceRestrictTo_congr _ (collageInl_toBase _ _) _ _)
  have hRB : R ≫ RB = 𝟙 _ :=
    (sectionSpaceRestrictTo_comp _ _ _ _ _).trans
      ((sectionSpaceRestrictTo_congr _ (collageInr_toBase _ _) _ (Category.id_comp _)).trans
        (sectionSpaceRestrictTo_id _ _ _))
  have hh : h ≫ q = r ≫ j := by
    rw [w, Category.assoc, hF'']
  have hR (G : B ⟶ C) (hG : G ≫ q = j) : R.app (op ⦋0⦌) (sectionSpacePoint q j G hG) =
      sectionSpacePoint q (r ≫ j) (r ≫ G) (by rw [Category.assoc, hG]) :=
    sectionSpaceRestrictTo_sectionSpacePoint _ _ _ _ rfl
  let E : Δ[1] ⟶ sectionSpace q (r ≫ j) := (sectionSpaceHomEquiv q (r ≫ j) Δ[1]).symm ⟨H, hH⟩
  have hE : (sectionSpaceHomEquiv q (r ≫ j) Δ[1] E).val = H :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  let v : Edge (sectionSpacePoint q (r ≫ j) h hh)
      (R.app (op ⦋0⦌) (sectionSpacePoint q j F' hF')) :=
    { edge := SSet.yonedaEquiv E
      src_eq := δ_sectionSpaceHomEquiv_symm hH hh 1 (by
        rw [whiskerLeft_δ_one, Category.assoc, hH₀])
      tgt_eq := (δ_sectionSpaceHomEquiv_symm hH _ 0 (by
        rw [whiskerLeft_δ_zero, Category.assoc, hH₁])).trans (hR F' hF').symm }
  have hv : SSet.yonedaEquiv.symm v.edge = E := Equiv.symm_apply_apply _ _
  have hfe : f.edge = (v.map RA).edge := by
    refine SSet.yonedaEquiv.symm.injective (sectionSpace_hom_ext ?_)
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hv, sectionSpaceHomEquiv_restrictTo, hE, hA]
  have hvB : (v.map RB).edge = (Edge.id (sectionSpacePoint q j F' hF')).edge := by
    refine SSet.yonedaEquiv.symm.injective (sectionSpace_hom_ext ?_)
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hv, sectionSpaceHomEquiv_restrictTo, hE, hB,
      yonedaEquiv_symm_id_edge, sectionSpaceHomEquiv_const_sectionSpacePoint]
  have hx : RA.app (op ⦋0⦌) (sectionSpacePoint q (r ≫ j) h hh) = x := by
    rw [← (v.map RA).src_eq, ← hfe, f.src_eq]
  subst hx
  have hid {X : SSet.{u}} [X.Quasicategory] (y : X _⦋0⦌) : IsIso (homMk (Edge.id y)) := by
    rw [SSet.HomotopyCategory.homMk_id]
    infer_instance
  have uA : IsUniversalArrowAt RA (Edge.id (RA.app (op ⦋0⦌) (sectionSpacePoint q (r ≫ j) h hh)))
      (R.app (op ⦋0⦌) (sectionSpacePoint q j F'' hF'')) := by
    refine (isUniversalArrowAt_iff_of_isIso (hid _)).2 ?_
    rw [hR F'' hF'']
    exact hasSimplicialHomotopyInverse_sectionSpaceRestrictTo _ _ _ _ w hu
  have uB : IsUniversalArrowAt RB (Edge.id (RB.app (op ⦋0⦌) (sectionSpacePoint q (r ≫ j) h hh)))
      (R.app (op ⦋0⦌) (sectionSpacePoint q j F'' hF'')) := by
    refine (isUniversalArrowAt_iff_of_isIso (hid _)).2 ?_
    rw [hR F'' hF'']
    exact hasSimplicialHomotopyInverse_sectionSpaceRestrictTo _ _ _ _ w
      (trivialKanFibrations_liftHomMap_collageInr hq F'' w _)
  have hv' : IsUniversalArrowAt R v (sectionSpacePoint q j F'' hF'') := by
    let t : Edge (RB.app (op ⦋0⦌) (sectionSpacePoint q (r ≫ j) h hh))
        ((𝟙 (sectionSpace q j) : sectionSpace q j ⟶ _).app (op ⦋0⦌)
          (sectionSpacePoint q j F' hF')) :=
      { edge := (v.map RB).edge
        src_eq := (v.map RB).src_eq
        tgt_eq := by rw [hvB]; exact (Edge.id _).tgt_eq }
    refine (isUniversalArrowAt_iff_of_compStruct hRB (t := t) rfl uB
      (Edge.CompStruct.idComp _)).1 ?_
    exact (isUniversalArrowAt_iff_of_isIso (g := 𝟙 _) (isIso_homMk_of_edge_eq t hvB)).2
      (Quasicategories.hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso _ _ _)
  exact (isUniversalArrowAt_iff_of_compStruct hRA hfe uA (Edge.CompStruct.idComp _)).2 hv'

end HigherAlgebra.Quasicategory
