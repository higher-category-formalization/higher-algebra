module

public import HigherAlgebra.Limits.PosetConePoints
public import HigherAlgebra.SimplicialSet.SubsetCube
public import Mathlib.Data.Set.Card
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Cartesian and strongly coCartesian cubes

An `S`-cube in `C` is a diagram on the nerve of the partially ordered set of subsets of `S`. It is
Cartesian if its value at the empty set is the limit of the other values (`IsCartesianCube`), and
coCartesian if its value at `S` is the colimit of the other values (`IsCocartesianCube`). It is
strongly coCartesian if its value at every subset `T` is the colimit of the values at the subsets of
`T` with at most one element (`IsStronglyCocartesianCube`).

Let `j` be an injective map from `S'` to `S` and let `A` be a subset of `S` that does not meet the
image of `j`. The `S'`-cube `T ↦ X(A ∪ j(T))` is a face of `X`. The faces of a strongly coCartesian
cube are strongly coCartesian (`IsStronglyCocartesianCube.face`), and a cube is Cartesian if all its
faces for one `j` are (`IsCartesianCube.of_faces`). Both proofs change the index set of a limit or
colimit in two steps.

A cube is strongly coCartesian exactly when the squares on `T ∩ T'`, `T`, `T'` and `T ∪ T'` are
pushout squares (`isStronglyCocartesianCube_tfae`). For the converse we remove the elements of a
finite set one by one. Finally we describe the cubes for sets with one and with two elements as
edges and squares.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.SimplicialSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {S S' : Type u} {C : SSet.{u}}

/-! ### Definitions -/

/-- A cube is Cartesian if its value at the empty set is the limit of the values at the nonempty
subsets. -/
@[expose] def IsCartesianCube (X : nerve (Set S) ⟶ C) : Prop :=
  IsLimitOver (fun T : Set S ↦ T.Nonempty) ∅ X

/-- A cube is coCartesian if its value at the whole set is the colimit of the values at the proper
subsets. -/
@[expose] def IsCocartesianCube (X : nerve (Set S) ⟶ C) : Prop :=
  IsColimitOver (fun T : Set S ↦ T ≠ Set.univ) Set.univ X

/-- A cube is strongly coCartesian if its value at every subset `T` is the colimit of the values at
the subsets of `T` with at most one element. -/
@[expose] def IsStronglyCocartesianCube (X : nerve (Set S) ⟶ C) : Prop :=
  ∀ T : Set S, IsColimitOver (fun T' : Set S ↦ T' ⊆ T ∧ T'.encard ≤ 1) T X

/-- The subsets `A ∪ j(T)` of `S`, for the subsets `T` of `S'`. -/
@[expose] def cubeFace (j : S' → S) (A : Set S) : Set S' →o Set S :=
  ⟨fun T ↦ A ∪ j '' T, fun _ _ h ↦ Set.union_subset_union_right A (Set.image_mono h)⟩

/-- A cube on a finite set is Cartesian exactly when its opposite is a colimit cone at the empty
set. -/
theorem isCartesianCube_iff_isColimitConeAt_opposite [Finite S] (X : nerve (Set S) ⟶ C) :
    IsCartesianCube X ↔ IsColimitConeAt (oppositeVertex (SSet.const (nerveVertex (∅ : Set S))))
      (SSet.opFunctor.map X) :=
  isLimitOver_iff_isColimitConeAt_opposite (isLeftConePoint_empty S)
    (fun _ ↦ Set.nonempty_iff_ne_empty) (fun x _ ↦ Set.empty_subset x) X

/-- A cube on a finite set is coCartesian exactly when it is a colimit cone at the whole set. -/
theorem isCocartesianCube_iff_isColimitConeAt [Finite S] (X : nerve (Set S) ⟶ C) :
    IsCocartesianCube X ↔ IsColimitConeAt (SSet.const (nerveVertex (Set.univ : Set S))) X :=
  isColimitOver_iff_isColimitConeAt (isRightConePoint_univ S) (fun _ ↦ Iff.rfl)
    (fun x _ ↦ Set.subset_univ x) X

/-- The cone with the empty set as cone point on the nonempty subsets of a finite set is the whole
cube. -/
theorem isIso_leftCone_empty [Finite S]
    {c : simplicialJoin (Δ[0] : SSet.{u}) (nerve {T : Set S // T.Nonempty}) ⟶ nerve (Set S)}
    (hl : simplicialJoinInl _ _ ≫ c = SSet.const (nerveVertex ∅))
    (hr : simplicialJoinInr _ _ ≫ c = subsetInclusion fun T : Set S ↦ T.Nonempty) : IsIso c :=
  isIso_leftCone (isLeftConePoint_empty S) (fun _ ↦ Set.nonempty_iff_ne_empty) hl hr

variable [C.Quasicategory]

/-- A cube is strongly coCartesian exactly when it is a pointwise left Kan extension of its
restriction to the subsets with at most one element. -/
theorem isPointwiseLeftKan_iff_isStronglyCocartesianCube (X : nerve (Set S) ⟶ C) :
    FullInclusionKanExtension.IsPointwiseLeftKan
        (fun x ↦ (nerveEquiv (SSet.HomotopyCategory.objEquiv x) : Set S).encard ≤ 1) X ↔
      IsStronglyCocartesianCube X :=
  isPointwiseLeftKan_iff_isColimitOver (fun T : Set S ↦ T.encard ≤ 1) X

/-! ### Faces -/

section Faces

variable {j : S' → S} {A : Set S}

private theorem preimage_cubeFace (hj : Function.Injective j) (hA : Disjoint A (Set.range j))
    (T : Set S') : j ⁻¹' cubeFace j A T = T := by
  change j ⁻¹' (A ∪ j '' T) = T
  rw [Set.preimage_union, Set.preimage_image_eq _ hj, Set.preimage_eq_empty hA, Set.empty_union]

/-- The faces of a strongly coCartesian cube are strongly coCartesian. -/
theorem IsStronglyCocartesianCube.face {X : nerve (Set S) ⟶ C} (h : IsStronglyCocartesianCube X)
    (hj : Function.Injective j) (hA : Disjoint A (Set.range j)) :
    IsStronglyCocartesianCube (nerveMap (cubeFace j A).monotone.functor ≫ X) := by
  intro T
  have hle {b : Set S} (hb : b ⊆ cubeFace j A T) : b ⊆ cubeFace j A (j ⁻¹' b) := fun x hx ↦ by
    rcases hb hx with h | ⟨y, -, rfl⟩
    · exact .inl h
    · exact .inr ⟨y, hx, rfl⟩
  have hpre {b : Set S} {T : Set S'} (hb : b ⊆ cubeFace j A T) : j ⁻¹' b ⊆ T :=
    (Set.preimage_mono hb).trans (preimage_cubeFace hj hA T).le
  refine (isColimitOver_comp_iff (cubeFace j A)
    (R' := fun b ↦ b ⊆ cubeFace j A T ∧ (j ⁻¹' b).encard ≤ 1) (fun _ hx ↦ hx.1) (fun _ hb ↦ hb.1)
    (fun x hx ↦ ⟨(cubeFace j A).monotone hx.1, by rw [preimage_cubeFace hj hA]; exact hx.2⟩)
    (fun b hb ↦ ?_) X).2 ?_
  · exact ⟨⟨_, ⟨hpre hb.1, hb.2⟩, hle hb.1⟩, .inr fun x hx y hy ↦
      ⟨_, ⟨⟨hpre hb.1, hb.2⟩, hle hb.1⟩, hpre hx.2, hpre hy.2⟩⟩
  · refine (isColimitOver_iff_of_forall
      (R₀ := fun b ↦ b ⊆ cubeFace j A T ∧ b.encard ≤ 1) (fun _ hb ↦ hb.1)
      (fun b hb ↦ ⟨hb.1, Set.encard_le_one_iff_subsingleton.2
        ((Set.encard_le_one_iff_subsingleton.1 hb.2).preimage hj)⟩) X fun b hb ↦ ?_).2 (h _)
    exact (isColimitOver_congr (fun x ↦ ⟨fun hx ↦ ⟨hx.1, hx.1.trans hb.1, hx.2⟩,
      fun hx ↦ ⟨hx.1, hx.2.2⟩⟩) b X).1 (h b)

private theorem isCartesianCube_face_iff (hj : Function.Injective j)
    (hA : Disjoint A (Set.range j)) (X : nerve (Set S) ⟶ C) :
    IsCartesianCube (nerveMap (cubeFace j A).monotone.functor ≫ X) ↔
      IsLimitOver (fun b ↦ A ≤ b ∧ (j ⁻¹' b).Nonempty) A X := by
  have e : cubeFace j A ∅ = A := by
    change A ∪ j '' ∅ = A
    simp
  have h := isLimitOver_comp_iff (cubeFace j A) (R := fun T : Set S' ↦ T.Nonempty)
    (R' := fun b ↦ A ≤ b ∧ (j ⁻¹' b).Nonempty) (a := ∅) (fun x _ ↦ Set.empty_subset x)
    (fun b hb ↦ e.le.trans hb.1)
    (fun x hx ↦ ⟨Set.subset_union_left, by rwa [preimage_cubeFace hj hA]⟩) (fun b hb ↦ ?_) X
  · rwa [e] at h
  · have hm : cubeFace j A (j ⁻¹' b) ≤ b := Set.union_subset hb.1 (Set.image_preimage_subset _ _)
    have hle {T : Set S'} (hT : cubeFace j A T ≤ b) : T ≤ j ⁻¹' b := fun x hx ↦
      hT (.inr ⟨x, hx, rfl⟩)
    exact ⟨⟨_, hb.2, hm⟩, .inl fun x hx y hy ↦ ⟨_, ⟨hb.2, hm⟩, hle hx.2, hle hy.2⟩⟩

/-- If all faces of a cube for the injective map `j` are Cartesian, then the cube is Cartesian. -/
theorem IsCartesianCube.of_faces {X : nerve (Set S) ⟶ C} (hj : Function.Injective j)
    (h : ∀ A : Set S, Disjoint A (Set.range j) →
      IsCartesianCube (nerveMap (cubeFace j A).monotone.functor ≫ X)) : IsCartesianCube X := by
  refine (isLimitOver_iff_of_forall (R₀ := fun b : Set S ↦ (j ⁻¹' b).Nonempty)
    (fun x _ ↦ Set.empty_subset x) (fun b ⟨x, hx⟩ ↦ ⟨j x, hx⟩) X fun b _ ↦ ?_).2 ?_
  · by_cases hb : (j ⁻¹' b).Nonempty
    · exact isLimitOver_of_mem (fun _ hx ↦ hx.1) ⟨le_rfl, hb⟩ X
    · have hd : Disjoint b (Set.range j) :=
        Set.disjoint_left.2 fun x hx ⟨y, hy⟩ ↦ hb ⟨y, by rwa [Set.mem_preimage, hy]⟩
      exact (isCartesianCube_face_iff hj hd X).1 (h b hd)
  · exact (isLimitOver_congr (fun x ↦ and_iff_right (Set.empty_subset x)) _ X).1
      ((isCartesianCube_face_iff hj (Set.empty_disjoint _) X).1 (h _ (Set.empty_disjoint _)))

end Faces

/-! ### Strongly coCartesian cubes and pushout squares -/

private theorem le_or_le_of_encard_le_one {T T' x : Set S} (hx : x ≤ T ∪ T') (h : x.encard ≤ 1) :
    x ≤ T ∨ x ≤ T' := by
  rcases (Set.encard_le_one_iff_subsingleton.1 h).eq_empty_or_singleton with rfl | ⟨s, rfl⟩
  · exact .inl (Set.empty_subset _)
  · exact (hx rfl).imp Set.singleton_subset_iff.2 Set.singleton_subset_iff.2

private theorem isColimitOver_union_iff {X : nerve (Set S) ⟶ C} {T T' : Set S}
    (h : ∀ b, b ≤ T ∨ b ≤ T' → IsColimitOver (fun x : Set S ↦ x ⊆ b ∧ x.encard ≤ 1) b X) :
    IsColimitOver (fun x ↦ x ≤ T ∨ x ≤ T') (T ∪ T') X ↔
      IsColimitOver (fun x : Set S ↦ x ⊆ T ∪ T' ∧ x.encard ≤ 1) (T ∪ T') X := by
  have hle (b : Set S) (hb : b ≤ T ∨ b ≤ T') : b ≤ T ∪ T' :=
    hb.elim (·.trans Set.subset_union_left) (·.trans Set.subset_union_right)
  refine isColimitOver_iff_of_forall hle (fun x hx ↦ le_or_le_of_encard_le_one hx.1 hx.2) X
    fun b hb ↦ (isColimitOver_congr (fun x ↦ ?_) b X).1 (h b hb)
  exact ⟨fun hx ↦ ⟨hx.1, hx.1.trans (hle b hb), hx.2⟩, fun hx ↦ ⟨hx.1, hx.2.2⟩⟩

/-- In a strongly coCartesian cube the value at `T ∪ T'` is the colimit over the subsets of `T` and
the subsets of `T'`. -/
theorem IsStronglyCocartesianCube.isColimitOver_union {X : nerve (Set S) ⟶ C}
    (h : IsStronglyCocartesianCube X) (T T' : Set S) :
    IsColimitOver (fun x ↦ x ≤ T ∨ x ≤ T') (T ∪ T') X :=
  (isColimitOver_union_iff fun b _ ↦ h b).2 (h _)

/-- A cube on a finite set is strongly coCartesian if its value at `T ∪ {s}` is the colimit over
the subsets of `T` and of `{s}`, for all `T` and all `s` outside `T`. -/
theorem IsStronglyCocartesianCube.of_isColimitOver_union [Finite S] {X : nerve (Set S) ⟶ C}
    (h : ∀ (T : Set S) (s : S), s ∉ T → IsColimitOver (fun x ↦ x ≤ T ∨ x ≤ {s}) (T ∪ {s}) X) :
    IsStronglyCocartesianCube X := by
  intro T
  induction T using WellFounded.induction (wellFounded_lt (α := Set S)) with | _ T ih
  by_cases hT : T.encard ≤ 1
  · exact isColimitOver_of_mem (fun _ hx ↦ hx.1) ⟨subset_rfl, hT⟩ X
  obtain ⟨s, hs⟩ : T.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    exact hT (by simp)
  have k := h (T \ {s}) s (by simp)
  rw [isColimitOver_union_iff, show T \ {s} ∪ {s} = T by simp [hs]] at k
  · exact k
  · rintro b (hb | hb)
    · exact ih b (lt_of_le_of_lt hb ⟨Set.sdiff_subset, fun h ↦ (h hs).2 rfl⟩)
    · exact isColimitOver_of_mem (fun _ hx ↦ hx.1)
        ⟨subset_rfl, (Set.encard_le_encard hb).trans (Set.encard_singleton s).le⟩ X

/-- A cube on a finite set is strongly coCartesian exactly when the value at every union `T ∪ T'` is
the colimit over the subsets of `T` and the subsets of `T'`. -/
theorem isStronglyCocartesianCube_iff_isColimitOver_union [Finite S] (X : nerve (Set S) ⟶ C) :
    IsStronglyCocartesianCube X ↔
      ∀ T T' : Set S, IsColimitOver (fun x ↦ x ≤ T ∨ x ≤ T') (T ∪ T') X :=
  ⟨fun h ↦ h.isColimitOver_union, fun h ↦ .of_isColimitOver_union fun T s _ ↦ h T {s}⟩

/-- **Strongly coCartesian cubes and pushout squares.** For a cube on a finite set it is equivalent
that it is strongly coCartesian, that the square on `T ∩ T'`, `T`, `T'` and `T ∪ T'` is a pushout
square for all `T` and `T'`, and that this holds if `T'` is a set `{s}` with `s` outside `T`. -/
theorem isStronglyCocartesianCube_tfae [Finite S] (X : nerve (Set S) ⟶ C) :
    [IsStronglyCocartesianCube X, ∀ T T' : Set S, IsPushoutAt X (T ∩ T') T T' (T ∪ T'),
      ∀ (T : Set S) (s : S), s ∉ T → IsPushoutAt X ∅ T {s} (T ∪ {s})].TFAE := by
  have h (T T' : Set S) := isPushoutAt_iff_isColimitOver (U := T ∩ T') Set.subset_union_left
    Set.subset_union_right (isGLB_pair (a := T) (b := T')) X
  tfae_have 1 → 2 := fun hX T T' ↦ (h T T').2 (hX.isColimitOver_union T T')
  tfae_have 2 → 3 := fun hX T s hs ↦ by
    have := hX T {s}
    rwa [Set.inter_singleton_eq_empty.2 hs] at this
  tfae_have 3 → 1 := fun hX ↦ .of_isColimitOver_union fun T s hs ↦ by
    have := hX T s hs
    rwa [← Set.inter_singleton_eq_empty.2 hs, h] at this
  tfae_finish

/-! ### Cubes for sets with one element -/

open LeanFormalizations.Quasicategories (leftCylinderEndpoint stdSimplex_hom_ext_on_vertices)

/-- For a set with at most one element every cube is strongly coCartesian. -/
theorem isStronglyCocartesianCube_of_subsingleton [Subsingleton S] (X : nerve (Set S) ⟶ C) :
    IsStronglyCocartesianCube X := fun _ ↦
  isColimitOver_of_mem (fun _ hx ↦ hx.1)
    ⟨subset_rfl, Set.encard_le_one_iff_subsingleton.2 Set.subsingleton_of_subsingleton⟩ X

omit [C.Quasicategory] in
/-- For a set with the only element `s` every cube is an edge. -/
theorem exists_subsetCoordinate_comp_eq [Subsingleton S] (s : S) (X : nerve (Set S) ⟶ C) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ C, subsetCoordinate s ≫ f = X := by
  refine ⟨subsetMap (fun _ ↦ 𝟙 _) ≫ X, ?_⟩
  rw [← Category.assoc, show subsetCoordinate s ≫ subsetMap (fun _ ↦ 𝟙 _) = 𝟙 _ from
    hom_ext_subsetCoordinate fun t ↦ by
      rw [Category.assoc, subsetMap_comp_subsetCoordinate, Category.comp_id, Category.id_comp,
        Subsingleton.elim t s], Category.id_comp]

/-- For a set with the only element `s` the cube of an edge is Cartesian exactly when the edge is an
equivalence. -/
theorem isCartesianCube_subsetCoordinate_comp_iff [Subsingleton S] (s : S)
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsCartesianCube (subsetCoordinate s ≫ f) ↔ IsEquivalenceEdge f := by
  obtain ⟨σ, h₀₀, h₁₀, h₀₁, h₁₁⟩ := exists_square_nerve (U := (∅ : Set S)) (V := Set.univ)
    (V' := Set.univ) (T := Set.univ) (Set.empty_subset _) (Set.empty_subset _) le_rfl le_rfl
  have h₀ : leftCylinderEndpoint 0 Δ[1] ≫ σ ≫ subsetCoordinate s = 𝟙 _ := by
    apply stdSimplex_hom_ext_on_vertices
    intro x
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i
    · exact (congrArg ((subsetCoordinate s).app (op ⦋0⦌)) h₀₀).trans
        (subsetCoordinate_app_of_notMem (Set.notMem_empty s))
    · exact (congrArg ((subsetCoordinate s).app (op ⦋0⦌)) h₀₁).trans
        (subsetCoordinate_app_of_mem (Set.mem_univ s))
  have h₁ : leftCylinderEndpoint 1 Δ[1] ≫ σ = SSet.const (nerveVertex Set.univ) := by
    apply nerve_poset_hom_ext
    intro x
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i
    exacts [h₁₀, h₁₁]
  have h := isPullbackSquare_iff_isLimitOver h₀₀ h₁₀ h₀₁ h₁₁ (Set.empty_subset _)
    (Set.empty_subset _) (by simp) (subsetCoordinate s ≫ f)
  rw [isPullbackSquare_iff_isEquivalenceEdge_leftCylinderEndpoint_zero] at h
  · refine Iff.trans (isLimitOver_congr (fun x ↦ ?_) _ _) (h.symm.trans ?_)
    · rw [or_self]
      exact ⟨fun ⟨a, ha⟩ b _ ↦ by rwa [Subsingleton.elim b a], fun h ↦ ⟨s, h trivial⟩⟩
    · rw [← Category.assoc, ← Category.assoc, Category.assoc _ σ, h₀, Category.id_comp]
  · rw [← Category.assoc, h₁, SSet.const_comp]
    exact isEquivalenceEdge_const _

/-! ### Cubes for sets with two elements -/

section Pair

variable {a b : S}

/-- The two coordinates of the cube for a set with two elements. -/
@[expose] noncomputable def pairCoordinates (a b : S) :
    nerve (Set S) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (subsetCoordinate a) (subsetCoordinate b)

omit [C.Quasicategory] in
private theorem comp_pairCoordinates (hab : a ≠ b) {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve (Set S)}
    (h₀₀ : σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = nerveVertex ∅)
    (h₁₀ : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = nerveVertex {a})
    (h₀₁ : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = nerveVertex {b})
    (h₁₁ : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = nerveVertex Set.univ) :
    σ ≫ pairCoordinates a b = 𝟙 _ := by
  have key (s : S) (q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1])
      (h : ∀ i j, (subsetCoordinate s).app (op ⦋0⦌) (σ.app (op ⦋0⦌) (squareShapeVertex i j)) =
        q.app (op ⦋0⦌) (squareShapeVertex i j)) : σ ≫ subsetCoordinate s = q := by
    apply stdSimplex_hom_ext_on_vertices
    rintro ⟨x, y⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective y
    exact h i j
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, pairCoordinates, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    refine key a _ fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact (congrArg _ h₀₀).trans (subsetCoordinate_app_of_notMem (by simp))
    · exact (congrArg _ h₀₁).trans (subsetCoordinate_app_of_notMem (by simp [hab]))
    · exact (congrArg _ h₁₀).trans (subsetCoordinate_app_of_mem (by simp))
    · exact (congrArg _ h₁₁).trans (subsetCoordinate_app_of_mem (by simp))
  · rw [Category.assoc, pairCoordinates, CartesianMonoidalCategory.lift_snd, Category.id_comp]
    refine key b _ fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact (congrArg _ h₀₀).trans (subsetCoordinate_app_of_notMem (by simp))
    · exact (congrArg _ h₀₁).trans (subsetCoordinate_app_of_mem (by simp))
    · exact (congrArg _ h₁₀).trans (subsetCoordinate_app_of_notMem (by simp [hab.symm]))
    · exact (congrArg _ h₁₁).trans (subsetCoordinate_app_of_mem (by simp))

private theorem exists_pair_square (a b : S) : ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve (Set S),
    σ.app (op ⦋0⦌) (squareShapeVertex 0 0) = nerveVertex ∅ ∧
    σ.app (op ⦋0⦌) (squareShapeVertex 1 0) = nerveVertex {a} ∧
    σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = nerveVertex {b} ∧
    σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = nerveVertex Set.univ :=
  exists_square_nerve (Set.empty_subset _) (Set.empty_subset _) (Set.subset_univ _)
    (Set.subset_univ _)

omit [C.Quasicategory] in
/-- For a set with the two elements `a` and `b` every cube is a square. -/
theorem exists_pairCoordinates_comp_eq (hab : a ≠ b) (h : ∀ x, x = a ∨ x = b)
    (X : nerve (Set S) ⟶ C) :
    ∃ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, pairCoordinates a b ≫ τ = X := by
  obtain ⟨σ, h₀₀, h₁₀, h₀₁, h₁₁⟩ := exists_pair_square a b
  have hσ := comp_pairCoordinates hab h₀₀ h₁₀ h₀₁ h₁₁
  refine ⟨σ ≫ X, ?_⟩
  rw [← Category.assoc, show pairCoordinates a b ≫ σ = 𝟙 _ from ?_, Category.id_comp]
  refine hom_ext_subsetCoordinate fun s ↦ ?_
  have h₁ : pairCoordinates a b ≫ CartesianMonoidalCategory.fst _ _ = subsetCoordinate a :=
    CartesianMonoidalCategory.lift_fst _ _
  have h₂ : pairCoordinates a b ≫ CartesianMonoidalCategory.snd _ _ = subsetCoordinate b :=
    CartesianMonoidalCategory.lift_snd _ _
  rw [Category.id_comp]
  rcases h s with rfl | rfl
  · rw [← h₁, ← Category.assoc, Category.assoc _ σ, hσ, Category.comp_id]
  · rw [← h₂, ← Category.assoc, Category.assoc _ σ, hσ, Category.comp_id]

/-- For a set with the two elements `a` and `b` the cube of a square is Cartesian exactly when the
square is a pullback square. -/
theorem isCartesianCube_pairCoordinates_comp_iff (hab : a ≠ b) (h : ∀ x, x = a ∨ x = b)
    (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsCartesianCube (pairCoordinates a b ≫ τ) ↔ IsPullbackSquare τ := by
  obtain ⟨σ, h₀₀, h₁₀, h₀₁, h₁₁⟩ := exists_pair_square a b
  have k := isPullbackSquare_iff_isLimitOver h₀₀ h₁₀ h₀₁ h₁₁ (Set.empty_subset _)
    (Set.empty_subset _) ⟨by rintro _ (rfl | rfl) <;> exact Set.subset_univ _, fun x hx y _ ↦ ?_⟩
      (pairCoordinates a b ≫ τ)
  · rw [← Category.assoc, comp_pairCoordinates hab h₀₀ h₁₀ h₀₁ h₁₁, Category.id_comp] at k
    refine (isLimitOver_congr (fun x ↦ ?_) _ _).trans k.symm
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, ?_⟩
    · rcases h y with rfl | rfl
      · exact .inl (Set.singleton_subset_iff.2 hy)
      · exact .inr (Set.singleton_subset_iff.2 hy)
    · rintro (h | h)
      exacts [⟨a, h rfl⟩, ⟨b, h rfl⟩]
  · rcases h y with rfl | rfl
    exacts [hx (.inl rfl) rfl, hx (.inr rfl) rfl]

/-- For a set with the two elements `a` and `b` the cube of a square is strongly coCartesian exactly
when the square is a pushout square. -/
theorem isStronglyCocartesianCube_pairCoordinates_comp_iff (hab : a ≠ b)
    (h : ∀ x, x = a ∨ x = b) (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsStronglyCocartesianCube (pairCoordinates a b ≫ τ) ↔ IsPushoutSquare τ := by
  obtain ⟨σ, h₀₀, h₁₀, h₀₁, h₁₁⟩ := exists_pair_square a b
  have hu : ({a} : Set S) ∪ {b} = Set.univ := by
    ext x
    simpa [or_comm] using h x
  have k := isPushoutSquare_iff_isColimitOver h₀₀ h₁₀ h₀₁ h₁₁ (Set.subset_univ _)
    (Set.subset_univ _) (Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_singleton.2 hab) ▸
      isGLB_pair (a := ({a} : Set S)) (b := {b})) (pairCoordinates a b ≫ τ)
  rw [← Category.assoc, comp_pairCoordinates hab h₀₀ h₁₀ h₀₁ h₁₁, Category.id_comp, ← hu] at k
  have hs (T : Set S) (hT : T ≤ {a} ∨ T ≤ {b}) : T.encard ≤ 1 :=
    hT.elim (fun h ↦ (Set.encard_le_encard h).trans (Set.encard_singleton _).le)
      fun h ↦ (Set.encard_le_encard h).trans (Set.encard_singleton _).le
  refine ⟨fun hX ↦ k.2 (hX.isColimitOver_union _ _), fun hτ T ↦ ?_⟩
  by_cases hT : T.encard ≤ 1
  · exact isColimitOver_of_mem (fun _ hx ↦ hx.1) ⟨subset_rfl, hT⟩ _
  have hTu : T = {a} ∪ {b} := by
    rw [hu]
    by_contra hne
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem T).1 hne
    refine hT (hs T ?_)
    rcases h x with rfl | rfl
    · exact .inr fun y hy ↦ (h y).resolve_left fun e ↦ hx (e ▸ hy)
    · exact .inl fun y hy ↦ (h y).resolve_right fun e ↦ hx (e ▸ hy)
  subst hTu
  refine (isColimitOver_congr (fun x ↦ ⟨fun hx ↦ ⟨?_, hs x hx⟩,
    fun hx ↦ le_or_le_of_encard_le_one hx.1 hx.2⟩) _ _).1 (k.1 hτ)
  exact hx.elim (·.trans Set.subset_union_left) (·.trans Set.subset_union_right)

end Pair

end HigherAlgebra.Excision
