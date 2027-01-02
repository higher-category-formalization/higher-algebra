module

public import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import HigherAlgebra.Quasicategory.RelativeLimitFiber
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.KappaContinuity
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.OvercategoryOpposite

/-!
# Discrete limit and colimit cones from mapping-space products

This file characterizes discrete limit and colimit cones in a quasicategory by their action on
right mapping spaces:

* `isLimitDiagram_of_hasSimplicialHomotopyInverse_postcompose`: a discrete left cone is a limit
  diagram if postcomposition with its legs induces a homotopy equivalence from every mapping space
  to the product of mapping spaces.
* `isColimitDiagram_comp_iso`: postcomposition with an isomorphism preserves colimit diagrams.
* `exists_colimitDiagram_discrete_of_op_postcompose`: a discrete diagram admits a colimit right
  cone whenever there is a family of legs whose opposite postcomposition induces a homotopy
  equivalence on every mapping space.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (IsColimitDiagram IsLimitDiagram isCofinal_of_isIso opEdge
  oppositeLimitConeDiagram simplicialLeftCone simplicialLeftConeDiagram
  simplicialLeftConeOpIso_inv_diagram simplicialLeftConePoint simplicialRightCone
  simplicialRightConeDiagram simplicialRightConeFunctor)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_of_iso_square kanComplex_pi rightMappingSpacePostcompose
  rightMappingSpace_kanComplex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- The nerve of the discrete category on `PUnit.{u + 1}` is terminal in `SSet.{u}`. -/
private noncomputable def isTerminal_nerve_punit :
    IsTerminal (nerve (Discrete PUnit.{u + 1})) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦
      { app := fun n ↦ TypeCat.ofHom fun _ ↦
          (Functor.const (Fin (n.unop.len + 1))).obj (Discrete.mk PUnit.unit)
        naturality := fun _ _ _ ↦ by ext s })
    (fun _ _ ↦ by ext n s)

/-- Postcomposition with a family of edges in a quasicategory `X` forms a limit cone over a
discrete diagram as soon as the induced map from each mapping space to the product of mapping
spaces has a simplicial homotopy inverse. -/
theorem isLimitDiagram_of_hasSimplicialHomotopyInverse_postcompose
    {X : SSet.{u}} [X.Quasicategory] {J : Type u}
    {c : simplicialLeftCone (nerve (Discrete J)) ⟶ X}
    {x : X _⦋0⦌} {y : J → X _⦋0⦌} {e : ∀ j, Edge x (y j)}
    (hc : simplicialLeftConePoint.app (nerve (Discrete J)) ≫ c = SSet.const x)
    (he : ∀ j, discreteConeLeg j ≫ c = SSet.yonedaEquiv.symm (e j).edge)
    (h : ∀ z : X _⦋0⦌, HasSimplicialHomotopyInverse
      (Pi.lift fun j ↦ rightMappingSpacePostcompose z (e j))) :
    IsLimitDiagram c := by
  let t : X ⟶ nerve (Discrete PUnit.{u + 1}) := isTerminal_nerve_punit.from X
  have hpt (a : X _⦋0⦌) : t.app (op ⦋0⦌) a = ComposableArrows.mk₀ (Discrete.mk PUnit.unit) :=
    ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  have hedge {a b : X _⦋0⦌} (d : Edge a b) : EdgeOver t d (𝟙 (Discrete.mk PUnit.unit)) :=
    ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
  rw [← isRelativeLimitDiagram_iff_isLimitDiagram_of_isTerminal isTerminal_nerve_punit t c]
  refine (isRelativeLimitDiagram_iff_isMappingSpaceProduct hc he (fun j ↦ hedge (e j)) (hpt x)).2
    fun z M f _ ↦ ?_
  obtain rfl : M = Discrete.mk PUnit.unit := rfl
  obtain rfl : f = 𝟙 (Discrete.mk PUnit.unit) := Subsingleton.elim _ _
  rw [isMappingSpaceProduct_iff (fun j ↦ hedge (e j))]
  have hiso (a b : X _⦋0⦌) :
      IsIso (mappingSpaceOver t a b (𝟙 (Discrete.mk PUnit.unit))).ι := by
    refine ⟨Subcomplex.lift (𝟙 _)
      (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun _ ↦ hedge _), ?_, ?_⟩
    · apply (cancel_mono (mappingSpaceOver t a b _).ι).1
      rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id, Category.id_comp]
    · rw [Subcomplex.lift_ι]
  have hfac : (Pi.lift fun j ↦ mappingSpaceOverPostcompose (p := t)
        (f := 𝟙 (Discrete.mk PUnit.unit)) z (e j) (hedge (e j)) rfl) ≫
      Limits.Pi.map (fun j ↦ (mappingSpaceOver t z (y j) _).ι) =
      (mappingSpaceOver t z x _).ι ≫ Pi.lift fun j ↦ rightMappingSpacePostcompose z (e j) := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc, mappingSpaceOverPostcompose_ι,
      Category.assoc, Limits.Pi.lift_comp_π]
  have : IsIso (mappingSpaceOver t z x (𝟙 (Discrete.mk PUnit.unit))).ι := hiso z x
  have : IsIso (Limits.Pi.map fun j ↦
      (mappingSpaceOver t z (y j) (𝟙 (Discrete.mk PUnit.unit) ≫ 𝟙 _)).ι) :=
    Limits.Pi.map_isIso _
  have := rightMappingSpace_kanComplex z x
  have := kanComplex_pi _ fun j ↦ rightMappingSpace_kanComplex z (y j)
  have : (∏ᶜ fun j ↦ (mappingSpaceOver t z (y j)
      (𝟙 (Discrete.mk PUnit.unit) ≫ 𝟙 _ : Discrete.mk PUnit.unit ⟶ _) : SSet.{u})).KanComplex :=
    kanComplex_pi _ fun _ ↦ inferInstance
  exact hasSimplicialHomotopyInverse_of_iso_square _ _
    (inv (mappingSpaceOver t z x (𝟙 (Discrete.mk PUnit.unit))).ι)
    (inv (Limits.Pi.map fun j ↦
      (mappingSpaceOver t z (y j) (𝟙 (Discrete.mk PUnit.unit) ≫ 𝟙 _)).ι))
    (by
      rw [← cancel_epi (mappingSpaceOver t z x (𝟙 (Discrete.mk PUnit.unit))).ι,
        IsIso.hom_inv_id_assoc,
        ← cancel_mono (Limits.Pi.map fun j ↦
          (mappingSpaceOver t z (y j) (𝟙 (Discrete.mk PUnit.unit) ≫ 𝟙 _)).ι),
        Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact hfac.symm)
    (h z)

/-- Postcomposition with an isomorphism preserves colimit diagrams. -/
theorem isColimitDiagram_comp_iso {K X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (e : X ≅ Y) (c : simplicialRightCone K ⟶ X) (h : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ e.hom) :=
  (HigherToposTheory.isColimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso e.hom) c).2 h

/-- Reindexing isomorphism `N(Discrete I) ≅ (N(Discrete J)).op` induced by `e : I ≃ J`. -/
private noncomputable def discreteNerveOpIso {I J : Type u} (e : I ≃ J) :
    nerve (Discrete I) ≅ (nerve (Discrete J)).op :=
  let F : Discrete I ⥤ (Discrete J)ᵒᵖ := Discrete.functor fun i ↦ op (Discrete.mk (e i))
  let G : (Discrete J)ᵒᵖ ⥤ Discrete I :=
    { obj := fun j ↦ Discrete.mk (e.symm j.unop.as)
      map := fun {j₁ j₂} f ↦ eqToHom (by
        have h := Discrete.eq_of_hom f.unop
        exact congrArg (fun x ↦ Discrete.mk (e.symm x)) h.symm) }
  let iso : nerve (Discrete I) ≅ nerve (Discrete J)ᵒᵖ :=
    { hom := nerveMap F
      inv := nerveMap G
      hom_inv_id := by
        ext n s k
        change e.symm (e (s.obj k).as) = (s.obj k).as
        exact e.symm_apply_apply _
      inv_hom_id := by
        ext n s k
        cases h : s.obj k with
        | op j' =>
          cases j' with
          | mk x =>
            change op (Discrete.mk (e (e.symm (unop (s.obj k)).as))) = _
            rw [h]
            simp [h.symm] }
  iso ≪≫ HigherToposTheory.nerveOpIso (Discrete J)

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of `discreteNerveOpIso` with discrete vertices. -/
private theorem discreteVertex_comp_discreteNerveOpIso {I J : Type u} (e : I ≃ J) (i : I) :
    discreteVertex i ≫ (discreteNerveOpIso e).hom =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (discreteVertex (e i)) := by
  apply SSet.yonedaEquiv.injective
  have h1 : SSet.yonedaEquiv (discreteVertex i ≫ (discreteNerveOpIso e).hom) =
      opObjEquiv.symm (ComposableArrows.mk₀ (Discrete.mk (e i))) := by
    rw [SSet.yonedaEquiv_comp]
    dsimp only [discreteVertex]
    rw [SSet.yonedaEquiv_const]
    apply opObjEquiv.injective
    refine ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases k
    exact HigherToposTheory.nerveOpIso_hom_app_obj (Discrete J) _ 0
  have h2 : SSet.yonedaEquiv
      ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (discreteVertex (e i))) =
      opObjEquiv.symm (ComposableArrows.mk₀ (Discrete.mk (e i))) := by
    rw [LeanFormalizations.Quasicategories.yonedaEquiv_map_op]
    dsimp only [discreteVertex]
    rw [SSet.yonedaEquiv_const]
  exact h1.trans h2.symm

set_option backward.isDefEq.respectTransparency false in
/-- A discrete diagram `d : N(Discrete I) ⟶ X` in a quasicategory extends to a colimit right cone
whenever, after reindexing along `e : I ≃ J`, there is an object `P` and legs `f j` whose
opposite postcomposition induces a homotopy equivalence on every mapping space in `X.op`. -/
theorem exists_colimitDiagram_discrete_of_op_postcompose
    {X : SSet.{u}} [X.Quasicategory] {I J : Type u} (e : I ≃ J)
    (d : nerve (Discrete I) ⟶ X) (P : X _⦋0⦌)
    (f : ∀ j : J, Edge (SSet.yonedaEquiv (discreteVertex (e.symm j) ≫ d)) P)
    (hf : letI : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
      ∀ x : X _⦋0⦌, HasSimplicialHomotopyInverse
        (Pi.lift fun j : J ↦ rightMappingSpacePostcompose (opObjEquiv.symm x) (opEdge (f j)))) :
    ∃ c : simplicialRightCone (nerve (Discrete I)) ⟶ X,
      simplicialRightConeDiagram.app (nerve (Discrete I)) ≫ c = d ∧ IsColimitDiagram c := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : X.op.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨cOp, ⟨hcOp_pt, hcOp_leg⟩, -⟩ := existsUnique_discreteCone (X := X.op)
    (opObjEquiv.symm P) (fun j ↦ SSet.yonedaEquiv.symm (opEdge (f j)).edge)
    fun j ↦ (opEdge (f j)).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hcOp_lim : IsLimitDiagram cOp :=
    isLimitDiagram_of_hasSimplicialHomotopyInverse_postcompose hcOp_pt hcOp_leg fun z ↦ by
      obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective z
      exact hf x
  have hcOp_colim : IsColimitDiagram (oppositeLimitConeDiagram cOp) :=
    (HigherToposTheory.isLimitDiagram_iff_isColimitDiagram_opposite cOp).1 hcOp_lim
  let reidx : nerve (Discrete I) ≅ (nerve (Discrete J)).op := discreteNerveOpIso e
  let η : X.op.op ≅ X := opFunctorCompOpFunctorIso.app X
  let c : simplicialRightCone (nerve (Discrete I)) ⟶ X :=
    simplicialRightConeFunctor.map reidx.hom ≫ oppositeLimitConeDiagram cOp ≫ η.hom
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨H⟩ := nonempty_isColimit_discreteVertex I
    refine Cofan.IsColimit.hom_ext H _ _ fun i ↦ ?_
    have hdiag : simplicialRightConeDiagram.app (nerve (Discrete I)) ≫
        simplicialRightConeFunctor.map reidx.hom =
        reidx.hom ≫ simplicialRightConeDiagram.app (nerve (Discrete J)).op :=
      (simplicialRightConeDiagram.naturality reidx.hom).symm
    have hleg_val : discreteVertex (e i) ≫
        simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫ cOp =
        SSet.const (opObjEquiv.symm (SSet.yonedaEquiv (discreteVertex (e.symm (e i)) ≫ d))) := by
      rw [← Category.assoc, ← δ_zero_discreteConeLeg, Category.assoc, hcOp_leg,
        (opEdge (f (e i))).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    have hstep1 :
        discreteVertex i ≫ simplicialRightConeDiagram.app (nerve (Discrete I)) ≫ c =
          (discreteVertex i ≫ reidx.hom) ≫
            (simplicialRightConeDiagram.app (nerve (Discrete J)).op ≫
              oppositeLimitConeDiagram cOp) ≫ η.hom := by
      dsimp only [c]
      rw [reassoc_of% hdiag, Category.assoc, Category.assoc]
    have hstep2 :
        simplicialRightConeDiagram.app (nerve (Discrete J)).op ≫
            oppositeLimitConeDiagram cOp =
          opFunctor.map (simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫ cOp) := by
      rw [oppositeLimitConeDiagram, Functor.map_comp, ← Category.assoc]
      exact congrArg (· ≫ opFunctor.map cOp)
        (simplicialLeftConeOpIso_inv_diagram (nerve (Discrete J)))
    calc
      discreteVertex i ≫ simplicialRightConeDiagram.app (nerve (Discrete I)) ≫ c
        = (discreteVertex i ≫ reidx.hom) ≫
            (simplicialRightConeDiagram.app (nerve (Discrete J)).op ≫
              oppositeLimitConeDiagram cOp) ≫ η.hom := hstep1
      _ = (stdSimplex.opIso ⦋0⦌).inv ≫
            opFunctor.map (discreteVertex (e i) ≫
              simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫ cOp) ≫ η.hom := by
            rw [discreteVertex_comp_discreteNerveOpIso, hstep2, Category.assoc,
              ← Functor.map_comp_assoc]
      _ = (stdSimplex.opIso ⦋0⦌).inv ≫
            opFunctor.map (SSet.const (opObjEquiv.symm
              (SSet.yonedaEquiv (discreteVertex (e.symm (e i)) ≫ d)))) ≫ η.hom := by
            rw [hleg_val]
      _ = SSet.const (SSet.yonedaEquiv (discreteVertex (e.symm (e i)) ≫ d)) := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_const, ← Category.assoc, SSet.yonedaEquiv_comp,
              LeanFormalizations.Quasicategories.yonedaEquiv_map_op, SSet.yonedaEquiv_const]
            rfl
      _ = discreteVertex i ≫ d := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_const, e.symm_apply_apply]
  · exact ((isCofinal_of_isIso reidx.hom).isColimitDiagram_reindex_iff
      (oppositeLimitConeDiagram cOp ≫ η.hom)).2
      (isColimitDiagram_comp_iso η (oppositeLimitConeDiagram cOp) hcOp_colim)

end HigherAlgebra.Quasicategory
