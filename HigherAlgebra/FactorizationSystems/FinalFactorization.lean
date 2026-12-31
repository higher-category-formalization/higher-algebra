module

public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.FinalObjects
public import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter5.FactorizationLocalization
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality
-- The definition of the Book join isomorphism is needed for the shared form below.
import all HigherToposTheory.Chapter1.SimplicialJoin

-- The two edge/vertex conversions in IsOrthogonal have unexposed definitions.
-- Use their equations and the endpoint computations for the join of two points.
import all HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Final objects among left factorizations

Fix a factorization system (L, R) and a morphism a into q. Its factorizations
are triangles, modeled by the undercategory of a in the slice at q. Keep the
full subcategory on triangles whose first leg lies in L. Any such triangle
whose second leg is in R is final. Indeed, commuting the two slices identifies
the mapping spaces into it with the spaces in the orthogonality axiom.

For a coCartesian family over these factorizations, the fiber at this final
object detects weak contractibility. In the inert–active case of Higher Algebra
2.3.3.11 this replaces testing every inert first leg by testing active arrows.
The caller must verify the coCartesian lifting hypothesis on the restrictions.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal HasSimplicialHomotopyInverse
  isIso_toKanHomotopyCategory_map_iff_of_kan toKanHomotopyCategory
  categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
  rlp_monomorphisms_of_fibration_of_homotopyInverse)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.FactorizationSystems

noncomputable section

variable {C : SSet.{u}}

private abbrev point (x : C _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x

private def underLeg {d : (Δ[0] : SSet.{u}) ⟶ C} (b : (simplicialUndercategory d) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  (simplicialJoinStdIso 0 0).inv ≫ (simplicialUndercategoryVertexEquiv d b).val

private def overLeg {d : (Δ[0] : SSet.{u}) ⟶ C} (b : (simplicialOvercategory d) _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv d b).val

private theorem source_underLeg {d : (Δ[0] : SSet.{u}) ⟶ C}
    (b : (simplicialUndercategory d) _⦋0⦌) : point (edgeSource (underLeg b)) = d := by
  rw [point, ← HigherToposTheory.delta_one_comp_eq_const_edgeSource, underLeg,
    ← HigherToposTheory.simplicialJoinInl_joinStdIso00, Category.assoc, Iso.hom_inv_id_assoc]
  exact (simplicialUndercategoryVertexEquiv d b).property

private theorem point_surjective (d : (Δ[0] : SSet.{u}) ⟶ C) :
    ∃ x, d = point x :=
  ⟨SSet.yonedaEquiv d, by rw [point, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩

/-- Use orthogonality with both vertices specified as diagrams of shape Δ[0].
This handles the possible change of source in the definition of orthogonality. -/
private theorem contractible_of_orthogonal
    {d : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory d}
    (b x : (simplicialOvercategory y) _⦋0⦌)
    (h : IsOrthogonal (underLeg ((simplicialOvercategoryProjection y).app (op ⦋0⦌) b))
      (overLeg x ≫ simplicialUndercategoryProjection d)) :
    HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from (rightMappingSpace b x)) := by
  generalize he : underLeg ((simplicialOvercategoryProjection y).app (op ⦋0⦌) b) = e at h
  have hd : point (edgeSource e) = d := by rw [← he, source_underLeg]
  subst d
  obtain ⟨z, rfl⟩ := point_surjective y
  refine h z b x ?_ rfl
  apply (simplicialUndercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [edgeToUndercategoryVertex, Equiv.apply_symm_apply]
  change _ = (simplicialJoinStdIso 0 0).hom ≫ e
  exact ((simplicialJoinStdIso 0 0).hom_inv_id_assoc _).symm.trans
    (congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·) he)

/-- Orthogonality computes a mapping space after commuting slices.
Transport contractibility back along the isomorphism and full inclusion. -/
private theorem final_of_mapping_spaces {D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (e : C ≅ D) (P : ObjectProperty C.HomotopyCategory)
    (y : (fullSubcategory C P : SSet.{u}) _⦋0⦌)
    (h : ∀ x : (fullSubcategory C P : SSet.{u}) _⦋0⦌,
      HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from
        (rightMappingSpace (e.hom.app (op ⦋0⦌) x.val) (e.hom.app (op ⦋0⦌) y.val)))) :
    IsFinal (fullSubcategory C P : SSet.{u}) y := by
  have := fullSubcategory_quasicategory P
  apply (LeanFormalizations.Quasicategories.isFinal_iff_rlp_monomorphisms_rightMappingSpace y).2
  intro x
  let R := LeanFormalizations.Quasicategories.rightMappingSpace x y
  let p := terminal.from R
  have hR : R.KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have : HomotopicalAlgebra.Fibration p := (HomotopicalAlgebra.isFibrant_iff R).1 hR
  have hi : IsIso (toKanHomotopyCategory.map p) := by
    let a := e.hom.app (op ⦋0⦌) x.val
    let b := e.hom.app (op ⦋0⦌) y.val
    -- The full inclusion and the commuting-slices isomorphism act on the shared
    -- mapping spaces. The orthogonality axiom uses the Book mapping space.
    let i := LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory C P).ι x y
    let j := LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom x.val y.val
    let k := (rightMappingSpaceIso a b).inv
    let l := stdSimplex.isTerminalObj₀.from (rightMappingSpace a b)
    let m := stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
    have : IsIso i := isIso_rightMappingSpaceMap_fullSubcategory_ι P x y
    have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x.val y.val
    have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
    have := rightMappingSpace_kanComplex a b
    have := LeanFormalizations.Quasicategories.kanComplex_standardPoint.{u}
    have hj : IsIso (toKanHomotopyCategory.map j) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan j).2
        (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
          e.hom).1 (categoricalEquivalences.of_isIso _)).2 x.val y.val)
    have hl : IsIso (toKanHomotopyCategory.map l) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan l).2 (h x)
    rw [show p = i ≫ j ≫ k ≫ l ≫ m.hom from terminal.hom_ext _ _]
    erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    have hk : IsIso (toKanHomotopyCategory.map k) := inferInstance
    exact IsIso.comp_isIso' (inferInstanceAs (IsIso (toKanHomotopyCategory.map i)))
      (IsIso.comp_isIso' hj (IsIso.comp_isIso' hk
        (IsIso.comp_isIso' hl (inferInstanceAs (IsIso (toKanHomotopyCategory.map m.hom))))))
  have : (⊤_ SSet.{u}).KanComplex := by
    apply (HomotopicalAlgebra.isFibrant_iff _).2
    rw [show terminal.from (⊤_ SSet.{u}) = 𝟙 _ from terminal.hom_ext _ _]
    infer_instance
  obtain ⟨s, ⟨h₁⟩, ⟨h₂⟩⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan p).1 hi
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse p s h₁ h₂

variable (q : (Δ[0] : SSet.{u}) ⟶ C)
  (a : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q)

/-- A vertex of the undercategory of the arrow a in the slice at q
is a triangle. Its first leg is the map between the two sources. -/
def firstLeg (z : (simplicialUndercategory a) _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ C :=
  (simplicialJoinStdIso 0 0).inv ≫
    (simplicialUndercategoryVertexEquiv a z).val ≫ simplicialOvercategoryProjection q

/-- The second leg of the triangle, with target q. -/
def secondLeg (z : (simplicialUndercategory a) _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ C :=
  (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv q
    ((simplicialUndercategoryProjection a).app (op ⦋0⦌) z)).val

/-- The full subcategory of factorizations of a with first leg in L.
The second leg is unrestricted. -/
def leftFactorizations (L : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    (simplicialUndercategory a).Subcomplex :=
  fullSubcategory _ fun z ↦ firstLeg q a (HomotopyCategory.objEquiv z) ∈ L

private theorem firstLeg_eq (z : (simplicialUndercategory a) _⦋0⦌) :
    firstLeg q a z = underLeg
      ((simplicialOvercategoryProjection (overcategoryDiagramTranspose q a)).app (op ⦋0⦌)
        ((simplicialUndercategoryOvercategoryIso q a).hom.app (op ⦋0⦌) z)) := by
  rw [← NatTrans.comp_app_apply, simplicialUndercategoryOvercategoryIso_hom_projection,
    underLeg, simplicialUndercategoryVertexEquiv_postcomp]
  rfl

private theorem secondLeg_eq (z : (simplicialUndercategory a) _⦋0⦌) :
    secondLeg q a z =
      overLeg ((simplicialUndercategoryOvercategoryIso q a).hom.app (op ⦋0⦌) z) ≫
        simplicialUndercategoryProjection (a ≫ simplicialOvercategoryProjection q) := by
  rw [secondLeg, ← simplicialUndercategoryOvercategoryIso_hom_change q a, NatTrans.comp_app_apply,
    simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_change, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp, overLeg,
    simplicialOvercategoryVertexEquiv_apply_val, Category.assoc]

variable {L R : Set ((Δ[1] : SSet.{u}) ⟶ C)} [C.Quasicategory]

/-- A factorization by a left-class map followed by a right-class map is
final among all factorizations whose first leg belongs to the left class. -/
theorem isFinal_of_rightClass (h : IsFactorizationSystem L R)
    (z : (leftFactorizations q a L : SSet.{u}) _⦋0⦌) (hz : secondLeg q a z.val ∈ R) :
    IsFinal (leftFactorizations q a L : SSet.{u}) z := by
  have := quasicategory_simplicialOvercategory q
  have := quasicategory_simplicialUndercategory a
  have := quasicategory_simplicialUndercategory (a ≫ simplicialOvercategoryProjection q)
  have := quasicategory_simplicialOvercategory (overcategoryDiagramTranspose q a)
  refine final_of_mapping_spaces (simplicialUndercategoryOvercategoryIso q a)
    (fun w ↦ firstLeg q a (HomotopyCategory.objEquiv w) ∈ L) z (fun w ↦ ?_)
  have hw : firstLeg q a w.val ∈ L := (mem_fullSubcategory_obj_zero _ _).1 w.property
  rw [firstLeg_eq] at hw
  rw [secondLeg_eq] at hz
  exact contractible_of_orthogonal _ _ (h.orthogonal hw hz)

/-! ### Reading a factorization triangle as a point of the iterated slice -/

private theorem joinFace (i : Fin 2) :
    simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom
      (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (𝟙 (Δ[0] : SSet.{u}))) ≫
      (simplicialJoinStdIso 1 0).hom =
    (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc := by
  have h := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at h
  refine h.trans ?_
  congr 2
  ext j
  fin_cases i <;> fin_cases j <;> rfl

private theorem joinFirst :
    simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 1 0).hom =
      stdSimplex.δ (2 : Fin 3) := by
  rw [simplicialJoinStdIso_inl]
  congr 1
  ext i
  fin_cases i <;> rfl

omit [C.Quasicategory] in
private theorem exists_vertex_of_edge
    (b : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q) (hb : stdSimplex.δ 1 ≫ b = a) :
    ∃ z : (simplicialUndercategory a) _⦋0⦌,
      firstLeg q a z = b ≫ simplicialOvercategoryProjection q ∧
      (SSet.const ((simplicialUndercategoryProjection a).app (op ⦋0⦌) z) : (Δ[0] : SSet.{u}) ⟶ _) =
        stdSimplex.δ 0 ≫ b ∧
      secondLeg q a z = (simplicialJoinStdIso 0 0).inv ≫
        (simplicialOvercategoryHomEquiv q Δ[0] (stdSimplex.δ 0 ≫ b)).val := by
  let z := (simplicialUndercategoryVertexEquiv a).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ b,
      by rw [← Category.assoc, HigherToposTheory.simplicialJoinInl_joinStdIso00, hb]⟩
  have hz : (simplicialUndercategoryVertexEquiv a z).val =
      (simplicialJoinStdIso 0 0).hom ≫ b := by
    simp only [z, Equiv.apply_symm_apply]
  refine ⟨z, ?_, ?_⟩
  · rw [firstLeg, hz, Category.assoc, Iso.inv_hom_id_assoc]
  · have he : SSet.yonedaEquiv.symm z ≫ simplicialUndercategoryProjection a =
        stdSimplex.δ 0 ≫ b := by
      rw [simplicialUndercategoryProjection_homEquiv,
        ← simplicialUndercategoryVertexEquiv_apply_val, hz, ← Category.assoc,
        HigherToposTheory.simplicialJoinInr_joinStdIso00]
    constructor
    · rw [← SSet.const_comp, ← SSet.yonedaEquiv_symm_zero, he]
    · rw [secondLeg, simplicialOvercategoryVertexEquiv_apply_val,
        ← SSet.yonedaEquiv_symm_comp, he]

omit [C.Quasicategory] in
private theorem exists_vertex_of_triangle (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (hσ : stdSimplex.δ 1 ≫ σ = (simplicialJoinStdIso 0 0).inv ≫
      (simplicialOvercategoryHomEquiv q Δ[0] a).val) :
    ∃ z : (simplicialUndercategory a) _⦋0⦌,
      firstLeg q a z = stdSimplex.δ 2 ≫ σ ∧ secondLeg q a z = stdSimplex.δ 0 ≫ σ := by
  let m := (simplicialJoinStdIso 1 0).hom ≫ σ
  have hs : simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom
      (stdSimplex.δ (1 : Fin 2)) (𝟙 (Δ[0] : SSet.{u}))) ≫ m =
      (simplicialOvercategoryHomEquiv q Δ[0] a).val := by
    dsimp only [m]
    rw [← Category.assoc, joinFace, Category.assoc]
    change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ 1 ≫ σ = _
    rw [hσ, Iso.hom_inv_id_assoc]
  have hr : simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ m = q := by
    have he := (simplicialOvercategoryHomEquiv q Δ[0] a).property
    rw [← hs, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp] at he
    exact he
  let b := (simplicialOvercategoryHomEquiv q Δ[1]).symm ⟨m, hr⟩
  have hb : (simplicialOvercategoryHomEquiv q Δ[1] b).val = m := by
    simp only [b, Equiv.apply_symm_apply]
  have hba : stdSimplex.δ 1 ≫ b = a := by
    apply (simplicialOvercategoryHomEquiv q Δ[0]).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hb, hs]
  obtain ⟨z, h₁, _, h₂⟩ := exists_vertex_of_edge q a b hba
  refine ⟨z, ?_, ?_⟩
  · rw [h₁, simplicialOvercategoryProjection_homEquiv, hb]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) joinFirst)
  · rw [h₂, simplicialOvercategoryHomEquiv_naturality, hb]
    dsimp only [m]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), joinFace, Category.assoc,
      Iso.inv_hom_id_assoc]
    rfl

/-- A factorization with second leg in the right class exists and is final. -/
theorem exists_finalFactorization (h : IsFactorizationSystem L R) :
    ∃ z : (leftFactorizations q a L : SSet.{u}) _⦋0⦌,
      secondLeg q a z.val ∈ R ∧ IsFinal (leftFactorizations q a L : SSet.{u}) z := by
  obtain ⟨σ, hσ, hl, hr⟩ := h.exists_factorization
    ((simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryHomEquiv q Δ[0] a).val)
  obtain ⟨z, h₁, h₂⟩ := exists_vertex_of_triangle q a σ hσ
  have hz : z ∈ (leftFactorizations q a L).obj (op ⦋0⦌) :=
    (mem_fullSubcategory_obj_zero _ z).2 (show firstLeg q a z ∈ L by rw [h₁]; exact hl)
  have hr' : secondLeg q a z ∈ R := h₂.symm ▸ hr
  exact ⟨⟨z, hz⟩, hr', isFinal_of_rightClass q a h ⟨z, hz⟩ hr'⟩

/-- When the original arrow already belongs to the right class we may use its
identity factorization. The second leg is then the original point of the slice. -/
theorem exists_finalFactorization_of_rightClass (h : IsFactorizationSystem L R)
    (hr : (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryHomEquiv q Δ[0] a).val ∈ R) :
    ∃ z : (leftFactorizations q a L : SSet.{u}) _⦋0⦌,
      (SSet.const ((simplicialUndercategoryProjection a).app (op ⦋0⦌) z.val) :
        (Δ[0] : SSet.{u}) ⟶ _) = a ∧
      secondLeg q a z.val ∈ R ∧ IsFinal (leftFactorizations q a L : SSet.{u}) z := by
  obtain ⟨x, rfl⟩ := point_surjective a
  obtain ⟨z, h₁, hz, h₂⟩ := exists_vertex_of_edge q (point x) (SSet.const x) (SSet.comp_const _ _)
  rw [SSet.comp_const] at hz h₂
  have hl : firstLeg q (point x) z ∈ L := by
    rw [h₁, SSet.const_comp]
    exact h.left_of_isEquivalenceEdge (isEquivalenceEdge_const _)
  have hm : z ∈ (leftFactorizations q (point x) L).obj (op ⦋0⦌) :=
    (mem_fullSubcategory_obj_zero _ z).2 hl
  have hr' : secondLeg q (point x) z ∈ R := by rw [h₂]; exact hr
  exact ⟨⟨z, hm⟩, hz, hr', isFinal_of_rightClass q (point x) h ⟨z, hm⟩ hr'⟩

/-- A coCartesian family over the category of left factorizations has the
weak homotopy type of its fiber at any right-class factorization. -/
theorem cofinal_finalFactorizationFiber (h : IsFactorizationSystem L R)
    (z : (leftFactorizations q a L : SSet.{u}) _⦋0⦌) (hz : secondLeg q a z.val ∈ R)
    {E : SSet.{u}} {p : E ⟶ (leftFactorizations q a L : SSet.{u})}
    (hp : IsCocartesianFibration p) :
    HigherToposTheory.IsCofinal (pullback.fst p (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _)) := by
  have hf := isFinal_of_rightClass q a h z hz
  have hc : HigherToposTheory.IsCofinal (point z) := isCofinal_of_isRightAnodyne
    ((isRightAnodyne_iff_rightAnodyneExtensions _).2 hf.rightAnodyneExtensions_point)
  exact hc.of_isPullback_isCocartesianFibration (IsPullback.of_hasPullback p (point z)).flip hp

/-- Test weak contractibility on the fiber at the chosen factorization. -/
theorem weaklyContractible_iff_finalFactorizationFiber (h : IsFactorizationSystem L R)
    (z : (leftFactorizations q a L : SSet.{u}) _⦋0⦌) (hz : secondLeg q a z.val ∈ R)
    {E : SSet.{u}} {p : E ⟶ (leftFactorizations q a L : SSet.{u})}
    (hp : IsCocartesianFibration p) :
    IsWeaklyContractible E ↔
      IsWeaklyContractible (pullback p (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _)) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_isCofinal
      (cofinal_finalFactorizationFiber q a h z hz hp))).symm

/-- The projection recording the second leg as a vertex of the original slice. -/
abbrev secondLegProjection (L : Set ((Δ[1] : SSet.{u}) ⟶ C)) :
    (leftFactorizations q a L : SSet.{u}) ⟶ simplicialOvercategory q :=
  (leftFactorizations q a L).ι ≫ simplicialUndercategoryProjection a

private theorem compare_fiber {D : SSet.{u}} (F : D ⟶ simplicialOvercategory q)
    (h : IsFactorizationSystem L R)
    (hp : IsCocartesianFibration (pullback.snd F (secondLegProjection q a L)))
    (z : (leftFactorizations q a L : SSet.{u}) _⦋0⦌) (hz : secondLeg q a z.val ∈ R) :
    IsWeaklyContractible (pullback F (secondLegProjection q a L)) ↔
      IsWeaklyContractible (pullback F (point ((secondLegProjection q a L).app (op ⦋0⦌) z))) := by
  refine (weaklyContractible_iff_finalFactorizationFiber q a h z hz hp).trans ?_
  let e := pullbackLeftPullbackSndIso F (secondLegProjection q a L) (point z)
  have he := isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map e.hom).2
      (by infer_instance))
  simp only [point, SSet.const_comp] at he
  exact he

/-- Compare the full family of tests over left factorizations to tests on
the strict fibers over right-class arrows. Only the restrictions of F along
the second-leg projections are assumed to be coCartesian fibrations. -/
theorem weaklyContractible_iff_forall_rightClass {D : SSet.{u}} (F : D ⟶ simplicialOvercategory q)
    (h : IsFactorizationSystem L R)
    (hp : ∀ a : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q,
      IsCocartesianFibration (pullback.snd F (secondLegProjection q a L))) :
    (∀ a : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q,
      IsWeaklyContractible (pullback F (secondLegProjection q a L))) ↔
    ∀ x : (simplicialOvercategory q) _⦋0⦌,
      (simplicialJoinStdIso 0 0).inv ≫ (simplicialOvercategoryVertexEquiv q x).val ∈ R →
      IsWeaklyContractible (pullback F (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _)) := by
  constructor
  · intro ht x hx
    have hr : (simplicialJoinStdIso 0 0).inv ≫
        (simplicialOvercategoryHomEquiv q Δ[0] (point x)).val ∈ R := by
      rw [simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero] at hx
      exact hx
    obtain ⟨z, he, hz, _⟩ := exists_finalFactorization_of_rightClass q (point x) h hr
    have hf := (compare_fiber q (point x) F h (hp _) z hz).1 (ht _)
    change point ((secondLegProjection q (point x) L).app (op ⦋0⦌) z) = point x at he
    rw [he] at hf
    exact hf
  · intro ht α
    obtain ⟨z, hz, _⟩ := exists_finalFactorization q α h
    exact (compare_fiber q α F h (hp _) z hz).2 (ht _ hz)

omit [C.Quasicategory] in
/-- Restricting the second projection to factorizations with first leg in L
gives the same category as pulling back the second-leg projection. -/
def leftFactorizationsPullbackIso (L : Set ((Δ[1] : SSet.{u}) ⟶ C))
    {D : SSet.{u}} (F : D ⟶ simplicialOvercategory q) :
    (fullSubcategory (pullback F (simplicialUndercategoryProjection a)) (fun x ↦
      firstLeg q a ((pullback.snd F (simplicialUndercategoryProjection a)).app
        (op ⦋0⦌) (HomotopyCategory.objEquiv x)) ∈ L) : SSet.{u}) ≅
      pullback F (secondLegProjection q a L) := by
  let r := simplicialUndercategoryProjection a
  let s := pullback.snd F r
  have he : fullSubcategory (pullback F r) (fun x ↦
      firstLeg q a (s.app (op ⦋0⦌) (HomotopyCategory.objEquiv x)) ∈ L) =
      (leftFactorizations q a L).preimage s := by
    ext n x
    change _ ↔ s.app n x ∈ (leftFactorizations q a L).obj n
    simp only [leftFactorizations, mem_fullSubcategory_obj]
    refine forall_congr' fun v ↦ ?_
    change firstLeg q a (s.app (op ⦋0⦌) ((pullback F r).map v.op x)) ∈ L ↔
      firstLeg q a ((simplicialUndercategory a).map v.op (s.app n x)) ∈ L
    rw [NatTrans.naturality_apply]
  exact SSet.Subcomplex.eqToIso he ≪≫
    SSet.Subcomplex.preimageIsoPullback (leftFactorizations q a L) s ≪≫
    pullbackLeftPullbackSndIso F r (leftFactorizations q a L).ι

/-- The comparison in the form of HA 2.3.3.11. Use the shared standard
simplex identification for both legs, and the full subcategory of the
unrestricted pullback on the left. -/
theorem weaklyContractible_fullSubcategory_iff_forall_rightClass {D : SSet.{u}}
    (F : D ⟶ simplicialOvercategory q) (h : IsFactorizationSystem L R)
    (hp : ∀ x : (simplicialOvercategory q) _⦋0⦌,
      IsCocartesianFibration (pullback.snd F (secondLegProjection q (SSet.const x) L))) :
    (∀ x : (simplicialOvercategory q) _⦋0⦌,
      let α : (Δ[0] : SSet.{u}) ⟶ _ := SSet.const x
      let E := fullSubcategory (pullback F (simplicialUndercategoryProjection α)) (fun z ↦
        let v := (pullback.snd F (simplicialUndercategoryProjection α)).app
          (op ⦋0⦌) (HomotopyCategory.objEquiv z)
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
          (simplicialUndercategoryVertexEquiv α v).val ≫ simplicialOvercategoryProjection q ∈ L)
      IsWeaklyContractible (E : SSet.{u})) ↔
    ∀ x : (simplicialOvercategory q) _⦋0⦌,
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        (simplicialOvercategoryVertexEquiv q x).val ∈ R →
      IsWeaklyContractible (pullback F (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _)) := by
  have hp' : ∀ α : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q,
      IsCocartesianFibration (pullback.snd F (secondLegProjection q α L)) := by
    intro α
    obtain ⟨x, rfl⟩ := point_surjective α
    exact hp x
  refine Iff.trans ?_ (weaklyContractible_iff_forall_rightClass q F h hp')
  have he (x : (simplicialOvercategory q) _⦋0⦌) :=
    isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map
        (leftFactorizationsPullbackIso q (point x) L F).hom).2 (by infer_instance))
  constructor
  · intro ht α
    obtain ⟨x, rfl⟩ := point_surjective α
    exact (he x).1 (ht x)
  · exact fun ht x ↦ (he x).2 (ht (point x))

end

end HigherAlgebra.FactorizationSystems
