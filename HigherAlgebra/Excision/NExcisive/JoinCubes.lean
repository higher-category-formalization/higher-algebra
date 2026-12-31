module

public import HigherAlgebra.Excision.NExcisive.FunctorCubes
public import HigherAlgebra.Quasicategories.PrecompositionFamilies
public import HigherToposTheory.Chapter4.FiniteColimits
public import LeanFormalizations.Quasicategories.FinalObjects
import HigherAlgebra.Limits.PosetKanArrows
import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

/-!
# The cube of joins with finite sets

Let `C` have finite colimits and a final object, and let `S` be a finite set. There is a cube `J` of
endofunctors of `C` which is the identity at the empty set, sends every set with one element to a
final object, and is strongly cocartesian (`exists_isJoinCube`). The object `J_T(X)` is the
join of `X` with the discrete set `T`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.LocalEquivalences (functionSpaceVertexEquiv_symm_app)
open HigherToposTheory.UniversalToposSheafMorphisms (isEquivalenceEdge_const
  IsEquivalenceEdge.comp_functor)
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {S : Type u} {A C : SSet.{u}}

/-- A cube of endofunctors of `C` is a join cube if it is the identity at the empty set, if its
values at the sets with one element are final, and if it is strongly cocartesian at every object of
`C`. -/
structure IsJoinCube (J : nerve (Set S) ⟶ (ihom C).obj C) : Prop where
  empty : J.app (op ⦋0⦌) (nerveVertex ∅) = functionSpaceVertexEquiv C C (𝟙 C)
  singleton (s : S) (c : C _⦋0⦌) :
    IsFinal C ((J ≫ evalAtVertex c C).app (op ⦋0⦌) (nerveVertex {s}))
  isStronglyCocartesianCube (c : C _⦋0⦌) : IsStronglyCocartesianCube (J ≫ evalAtVertex c C)

open Classical in
/-- The map from the cube to the interval that is `0` exactly on the empty set. -/
private theorem exists_nonemptyCoordinate (S : Type u) : ∃ f : nerve (Set S) ⟶ (Δ[1] : SSet.{u}),
    f.app (op ⦋0⦌) (nerveVertex ∅) = stdSimplex.obj₀Equiv.symm 0 ∧
      ∀ T : Set S, T.Nonempty → f.app (op ⦋0⦌) (nerveVertex T) = stdSimplex.obj₀Equiv.symm 1 := by
  let f : nerve (Set S) ⟶ (Δ[1] : SSet.{u}) :=
    nerveMap (Monotone.functor
      (f := fun T : Set S ↦ (⟨if T.Nonempty then 1 else 0⟩ : ULift.{u} (Fin 2))) fun T T' h ↦ by
        by_cases hT : T.Nonempty
        · simp [hT, hT.mono h]
        · simp [hT]) ≫ (stdSimplex.isoNerve 1).inv
  have hf (T : Set S) : f.app (op ⦋0⦌) (nerveVertex T) =
      stdSimplex.obj₀Equiv.symm (if T.Nonempty then 1 else 0) := by
    apply ((stdSimplex.isoNerve 1).app (op ⦋0⦌)).toEquiv.injective
    exact (ConcreteCategory.congr_hom
      (((stdSimplex.isoNerve.{u} 1).app (op ⦋0⦌)).inv_hom_id) _).trans (ComposableArrows.ext₀ rfl)
  exact ⟨f, (hf ∅).trans (by simp), fun T hT ↦ (hf T).trans (by simp [hT])⟩

/-- An arrow between final objects is an equivalence. -/
private theorem isEquivalenceEdge_of_isFinal [C.Quasicategory] {x y : C _⦋0⦌}
    {f : (Δ[1] : SSet.{u}) ⟶ C} (h : IsArrow f x y) (hx : IsFinal C x) (hy : IsFinal C y) :
    IsEquivalenceEdge f := by
  obtain ⟨e, rfl⟩ := h.exists_edge
  obtain ⟨tx⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
  obtain ⟨ty⟩ := ((SimplicialMap.isHFinal_iff_isFinal y).2 hy).isTerminal_homotopyCategory
  rw [isEquivalenceEdge_edge_iff]
  exact ⟨tx.from _, tx.hom_ext _ _, ty.hom_ext _ _⟩

/-- An arrow from `x` to a final object. -/
private theorem exists_isArrow_isFinal [C.Quasicategory] (x : C _⦋0⦌) {t : C _⦋0⦌}
    (ht : IsFinal C t) : ∃ f : (Δ[1] : SSet.{u}) ⟶ C, IsArrow f x t := by
  obtain ⟨h⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  obtain ⟨e, -⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (h.from (.mk x))
  exact ⟨_, isArrow_edge e⟩

/-- A quasicategory with finite colimits and a final object has join cubes. -/
theorem exists_isJoinCube [Finite S] [C.Quasicategory] (hC : AdmitsFiniteColimits C)
    {t : C _⦋0⦌} (ht : IsFinal C t) : ∃ J : nerve (Set S) ⟶ (ihom C).obj C, IsJoinCube J := by
  obtain ⟨n, h₀, h₁⟩ := exists_nonemptyCoordinate S
  have hfin (c : C _⦋0⦌) : (evalAtVertex c C).app (op ⦋0⦌)
      (functionSpaceVertexEquiv C C (SSet.const t)) = t := by
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    simp
  obtain ⟨f, hf⟩ := exists_isArrow_isFinal (functionSpaceVertexEquiv C C (𝟙 C))
    (t := functionSpaceVertexEquiv C C (SSet.const t))
    (SliceClassification.isFinal_functor_of_pointwise fun c ↦ (hfin c).symm ▸ ht)
  have hCC : AdmitsFiniteColimits ((ihom C).obj C) := fun K _ p ↦
    exists_colimitDiagram_functorSimplicialSet p fun _ ↦ hC K _
  obtain ⟨J, hJ, hJ'⟩ := exists_isPointwiseLeftKan_of_finite
    (Q := fun T : Set S ↦ T.encard ≤ 1) hCC (n ≫ f)
  have hval (T : Set S) (hT : T.encard ≤ 1) : J.app (op ⦋0⦌) (nerveVertex T) =
      f.app (op ⦋0⦌) (n.app (op ⦋0⦌) (nerveVertex T)) :=
    congrArg (fun g ↦ g.app (op ⦋0⦌) (nerveVertex ⟨T, hT⟩)) hJ
  refine ⟨J, ?_, fun s c ↦ ?_, fun c ↦ ?_⟩
  · rw [hval _ (by simp), h₀, hf.1]
  · change IsFinal C ((evalAtVertex c C).app _ (J.app _ _))
    rw [hval _ (by simp), h₁ _ (Set.singleton_nonempty s), hf.2, hfin]
    exact ht
  · exact ((isPointwiseLeftKan_iff_isStronglyCocartesianCube J).1 hJ').comp_evalAtVertex hC c

private theorem composableArrows_ext {n : ℕ} {F G : ComposableArrows (Set S) n}
    (h : ∀ i, F.obj i = G.obj i) : F = G :=
  ComposableArrows.ext h fun _ _ ↦ Subsingleton.elim _ _

private theorem subsetInclusion_empty :
    subsetInclusion (fun T : Set S ↦ T = ∅) = SSet.const (nerveVertex ∅) := by
  apply SSet.hom_ext
  intro n
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine composableArrows_ext fun i ↦ ?_
  exact (x.obj i).2

/-- The family of the maps `U ↦ T ∪ U` of the cube, for varying `T`. -/
@[expose] noncomputable def unionFamily (S : Type u) :
    nerve (Set S) ⟶ (ihom (nerve (Set S))).obj (nerve (Set S)) :=
  curry
    { app _ := TypeCat.ofHom fun x ↦ Monotone.functor (f := fun i ↦ x.1.obj i ∪ x.2.obj i)
        fun _ _ h ↦ Set.union_subset_union (leOfHom (x.1.map (homOfLE h)))
          (leOfHom (x.2.map (homOfLE h))) }

/-- The value of `unionFamily` at `T` in the first variable is the map `U ↦ T ∪ U`. -/
theorem unionFamily_comp_evalAtVertex (T : Set S) :
    unionFamily S ≫ evalAtVertex (nerveVertex T) _ = nerveMap (unionMap T).monotone.functor := by
  rw [comp_evalAtVertex, unionFamily, uncurry_curry]
  rfl

/-- The value of `unionFamily` at `T` is the map `U ↦ T ∪ U`. -/
theorem unionFamily_app (T : Set S) :
    (functionSpaceVertexEquiv _ _).symm ((unionFamily S).app (op ⦋0⦌) (nerveVertex T)) =
      nerveMap (unionMap T).monotone.functor := by
  rw [functionSpaceVertexEquiv_symm_app, unionFamily, uncurry_curry]
  apply SSet.hom_ext
  intro n
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine composableArrows_ext fun i ↦ ?_
  exact Set.union_comm _ _

/-- The union with the empty set does not change the cube. -/
theorem nerveMap_unionMap_empty :
    nerveMap (unionMap (∅ : Set S)).monotone.functor = 𝟙 (nerve (Set S)) := by
  apply SSet.hom_ext
  intro n
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine composableArrows_ext fun i ↦ ?_
  exact Set.empty_union _

variable [C.Quasicategory] {J : nerve (Set S) ⟶ (ihom C).obj C}

/-- An arrow `f` between cubes of cubes whose values are maps `R_{T ∪ U} ⟶ J_U(R_T)`, and which is
the identity for `U = ∅`. -/
structure IsUnionArrow (J : nerve (Set S) ⟶ (ihom C).obj C) (R : nerve (Set S) ⟶ (ihom A).obj C)
    (f : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj ((ihom (nerve (Set S))).obj
      ((ihom A).obj C))) : Prop where
  isArrow : IsArrow f (functionSpaceVertexEquiv _ _ (unionFamily S ≫ (ihom _).map R))
    (functionSpaceVertexEquiv _ _ (J ≫ precompFamily R C))
  empty : f ≫ evalAtVertex (nerveVertex ∅) _ = SSet.const (functionSpaceVertexEquiv _ _ R)

/-- Let `R` be a strongly cocartesian cube of functors `A ⟶ C` and let `J` be a join cube. Then
there is an arrow with values `R_{T ∪ U} ⟶ J_U(R_T)` which is the identity for `U = ∅`. -/
theorem IsJoinCube.exists_isUnionArrow [Finite S] (hJ : IsJoinCube J)
    {R : nerve (Set S) ⟶ (ihom A).obj C}
    (hR : ∀ a, IsStronglyCocartesianCube (R ≫ evalAtVertex a C)) :
    ∃ f, IsUnionArrow J R f := by
  have h₁ : IsStronglyCocartesianCube (unionFamily S ≫ (ihom _).map R) := by
    refine .of_evalAtVertex fun T ↦ .of_evalAtVertex fun a ↦ ?_
    obtain ⟨T, rfl⟩ := nerveVertex_surjective T
    have h := (hR a).union T
    rwa [← unionFamily_comp_evalAtVertex, Category.assoc, ← Category.assoc (evalAtVertex _ _),
      ← ihom_map_comp_evalAtVertex, Category.assoc, ← Category.assoc] at h
  have h₂ (s : S) : IsFinal _ ((J ≫ precompFamily R C).app (op ⦋0⦌) (nerveVertex {s})) := by
    refine SliceClassification.isFinal_functor_of_pointwise fun T ↦
      SliceClassification.isFinal_functor_of_pointwise fun a ↦ ?_
    have h := hJ.singleton s ((R ≫ evalAtVertex a C).app _ T)
    rwa [← precompFamily_evalAtVertex_evalAtVertex, ← Category.assoc] at h
  have h₀ : (J ≫ precompFamily R C).app (op ⦋0⦌) (nerveVertex ∅) =
      functionSpaceVertexEquiv _ _ R := by
    change (precompFamily R C).app _ (J.app _ _) = _
    rw [hJ.empty, precompFamily_app, CategoryTheory.Functor.map_id, Category.comp_id]
  have h₀' : (unionFamily S ≫ (ihom _).map R).app (op ⦋0⦌) (nerveVertex ∅) =
      functionSpaceVertexEquiv _ _ R := by
    refine (functionSpaceVertexEquiv _ _).symm.injective ?_
    rw [Equiv.symm_apply_apply, functionSpaceVertexEquiv_symm_app, uncurry_natural_right,
      ← Category.assoc, ← functionSpaceVertexEquiv_symm_app, unionFamily_app,
      nerveMap_unionMap_empty, Category.id_comp]
  have hfinal (T : Set S) (hT : T.encard ≤ 1) (hT' : ¬ T = ∅) :
      IsFinal _ ((J ≫ precompFamily R C).app (op ⦋0⦌) (nerveVertex T)) := by
    obtain rfl | ⟨s, rfl⟩ := Set.encard_le_one_iff_eq.1 hT
    · exact absurd rfl hT'
    · exact h₂ s
  obtain ⟨f, hf, hf'⟩ := exists_isArrow_of_isFinal (Q := fun T : Set S ↦ T.encard ≤ 1)
    (R := fun T : Set S ↦ T = ∅) (G := J ≫ precompFamily R C)
    (fun T h ↦ by simp [h]) (fun T T' h _ h' ↦ Set.eq_empty_of_subset h h')
    ((isPointwiseLeftKan_iff_isStronglyCocartesianCube _).2 h₁) hfinal
    (f₀ := SSet.const (functionSpaceVertexEquiv _ _ (SSet.const (functionSpaceVertexEquiv _ _ R))))
    (by
      rw [subsetInclusion_empty, SSet.const_comp, SSet.const_comp, h₀, h₀']
      exact isArrow_const _)
  refine ⟨f, hf, ?_⟩
  have h := SliceClassification.pre_evaluation
    (Z := (ihom (nerve (Set S))).obj ((ihom A).obj C))
    (subsetInclusion fun T : Set S ↦ T = ∅) (nerveVertex ⟨∅, rfl⟩)
  refine (congrArg (f ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  rw [hf', SSet.const_comp, evalAtVertex_app_functionSpaceVertexEquiv]
  congr 1

/-- For `R = J` the values at `T = ∅` are equivalences `J_U ⟶ J_U`. -/
theorem IsJoinCube.isEquivalenceEdge_unionArrow (hJ : IsJoinCube J)
    {f : (Δ[1] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj ((ihom (nerve (Set S))).obj
      ((ihom C).obj C))} (hf : IsUnionArrow J J f) :
    IsEquivalenceEdge (f ≫ (ihom _).map (evalAtVertex (nerveVertex ∅) _)) := by
  have h₁ : (unionFamily S ≫ (ihom _).map J) ≫ evalAtVertex (nerveVertex ∅) _ = J := by
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc,
      unionFamily_comp_evalAtVertex, nerveMap_unionMap_empty, Category.id_comp]
  have h₂ : (J ≫ precompFamily J C) ≫ evalAtVertex (nerveVertex ∅) _ = J := by
    rw [Category.assoc, precompFamily_evalAtVertex, hJ.empty, Equiv.symm_apply_apply, pre_id]
    exact Category.comp_id _
  have hKan := (isPointwiseLeftKan_iff_isStronglyCocartesianCube J).2
    (.of_evalAtVertex hJ.isStronglyCocartesianCube)
  have hs (s : S) : IsFinal ((ihom C).obj C) (J.app (op ⦋0⦌) (nerveVertex {s})) :=
    SliceClassification.isFinal_functor_of_pointwise fun c ↦ hJ.singleton s c
  have h := hf.isArrow.map ((ihom _).map (evalAtVertex (nerveVertex ∅) _))
  rw [functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_post, h₁, h₂] at h
  refine isEquivalenceEdge_of_isPointwiseLeftKan (Q := fun T : Set S ↦ T.encard ≤ 1) hKan hKan h
    fun T hT ↦ ?_
  obtain rfl | ⟨s, rfl⟩ := Set.encard_le_one_iff_eq.1 hT
  · rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, hf.empty, SSet.const_comp]
    exact isEquivalenceEdge_const _
  · have h' := h.map (evalAtVertex (nerveVertex {s}) _)
    rw [evalAtVertex_app_functionSpaceVertexEquiv] at h'
    exact isEquivalenceEdge_of_isFinal h' (hs s) (hs s)

end HigherAlgebra.Excision
