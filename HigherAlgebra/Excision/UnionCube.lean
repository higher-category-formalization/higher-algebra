module

public import HigherAlgebra.Excision.Cubes
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter1.FinitePosetAttachment
import HigherToposTheory.Chapter6.PresheafToposCotensors

/-!
# Cubes obtained by adjoining a fixed subset

In the proof of HA Lemma 6.1.1.26, the cube at a fixed subset `U` has values
`I ↦ X (I ∪ U)`. It is strongly coCartesian if `X` is. In the other variable,
when the fixed subset is nonempty, the resulting cube is Cartesian even after
applying an arbitrary functor. Both assertions also work for infinite index sets.

For finite `S`, if the target admits finite limits, we use the union bifunctor
to construct a Cartesian cube with values `lim (U ≠ ∅) F(X(I ∪ U))`. This is
the intermediate cube in the proof, before constructing the factorization.

We change indices directly in the poset of subsets. The least solution of
`b ⊆ I ∪ U` is `b \ U`. If `U ⊆ b`, the greatest solution of `I ∪ U ⊆ b` is `b`.
-/

public section

open CategoryTheory HigherToposTheory
open HigherAlgebra.Limits

universe u

namespace HigherAlgebra.Excision

variable {S : Type u} {C D : SSet.{u}}

/-- Adjoin `U` to the variable subset. -/
@[expose] def unionIndex (U : Set S) : Set S →o Set S :=
  ⟨fun I ↦ I ∪ U, fun _ _ h ↦ Set.union_subset_union h subset_rfl⟩

/-- The cube with value `X (I ∪ U)` at `I`. -/
@[expose] def unionCube (X : nerve (Set S) ⟶ C) (U : Set S) : nerve (Set S) ⟶ C :=
  nerveMap (unionIndex U).monotone.functor ≫ X

/-- Adjoining the empty set leaves the original cube unchanged. -/
theorem unionCube_empty (X : nerve (Set S) ⟶ C) : unionCube X ∅ = X := by
  have e : nerveMap (unionIndex (∅ : Set S)).monotone.functor = 𝟙 (nerve (Set S)) :=
    nerve_poset_hom_ext fun x ↦ ComposableArrows.ext₀ (Set.union_empty (x.obj 0))
  rw [unionCube, e, Category.id_comp]

/-- Adjoining a fixed subset commutes with postcomposition. -/
theorem unionCube_comp (X : nerve (Set S) ⟶ C) (U : Set S) (F : C ⟶ D) :
    unionCube X U ≫ F = unionCube (X ≫ F) U :=
  Category.assoc _ _ _

open MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open scoped Simplicial

/-- Union of subsets in both variables. -/
@[expose] def unionFunctor (S : Type u) : (Set S × Set S) ⥤ Set S where
  obj p := p.1 ∪ p.2
  map f := homOfLE (Set.union_subset_union (leOfHom f.1) (leOfHom f.2))

/-- The family of all shifts as a diagram in the functor quasicategory. -/
noncomputable def unionFamily (X : nerve (Set S) ⟶ C) :
    nerve (Set S) ⟶ (ihom (nerve (Set S))).obj C :=
  curry (nerveProdComparison (Set S) (Set S) ≫ nerveMap (unionFunctor S) ≫ X)

/-- At a fixed parameter the family evaluates to the corresponding cube. -/
theorem unionFamily_vertex (X : nerve (Set S) ⟶ C) (U : Set S) :
    (unionFamily X).app (op ⦋0⦌) (nerveVertex U) =
      functionSpaceVertexEquiv _ C (unionCube X U) := by
  unfold unionFamily
  rw [PresheafToposCotensors.curry_app_vertex, ← Category.assoc, ← Category.assoc]
  unfold unionCube
  congr 2
  apply nerve_poset_hom_ext
  intro x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app]
  exact ComposableArrows.ext₀ rfl

/-- Evaluating at `I` gives the whole diagram indexed by the other variable. -/
theorem unionFamily_comp_evalAtVertex (X : nerve (Set S) ⟶ C) (I : Set S) :
    unionFamily X ≫ evalAtVertex (nerveVertex I) C = unionCube X I := by
  rw [comp_evalAtVertex, unionFamily, uncurry_curry, ← Category.assoc, ← Category.assoc]
  unfold unionCube
  congr 1
  apply nerve_poset_hom_ext
  intro x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app]
  exact ComposableArrows.ext₀ (Set.union_comm I (x.obj 0))

variable [C.Quasicategory]

/-- Change the index of a colimit over a lower set by deleting the coordinates in `U`. -/
theorem isColimitOver_unionCube_iff (X : nerve (Set S) ⟶ C) (U : Set S)
    {R : Set S → Prop} {A : Set S} (hR : ∀ I, R I → I ⊆ A)
    (lower : ∀ ⦃I J⦄, I ⊆ J → R J → R I) :
    IsColimitOver R A (unionCube X U) ↔
      IsColimitOver (fun b ↦ R (b \ U)) (A ∪ U) X := by
  have adj (b I : Set S) : b \ U ⊆ I ↔ b ⊆ unionIndex U I := by
    change b \ U ⊆ I ↔ b ⊆ I ∪ U
    rw [Set.sdiff_subset_iff, Set.union_comm]
  refine isColimitOver_comp_iff (unionIndex U) hR (fun b hb ↦ (adj b A).1 (hR _ hb))
    (fun I hI ↦ lower ((adj _ _).2 le_rfl) hI) (fun b hb ↦ ?_) X
  have least : b ⊆ unionIndex U (b \ U) := (adj _ _).1 le_rfl
  exact ⟨⟨_, hb, least⟩, .inr fun I hI J hJ ↦
    ⟨_, ⟨hb, least⟩, (adj b I).2 hI.2, (adj b J).2 hJ.2⟩⟩

/-- The cubes `X_I` in HA 6.1.1.26 are strongly coCartesian. -/
theorem IsStronglyCocartesianCube.union_right {X : nerve (Set S) ⟶ C}
    (hX : IsStronglyCocartesianCube X) (U : Set S) :
    IsStronglyCocartesianCube (unionCube X U) := by
  intro A
  refine (isColimitOver_unionCube_iff X U (R := fun I ↦ I ⊆ A ∧ I.encard ≤ 1)
    (fun _ h ↦ h.1) (fun _ _ h h' ↦ ⟨h.trans h'.1, (Set.encard_le_encard h).trans h'.2⟩)).2 ?_
  have inside (b : Set S) : b \ U ⊆ A ↔ b ⊆ A ∪ U := by
    rw [Set.sdiff_subset_iff, Set.union_comm]
  refine (isColimitOver_iff_of_forall (R₀ := fun b ↦ b ⊆ A ∪ U ∧ b.encard ≤ 1)
    (fun b hb ↦ (inside b).1 hb.1)
    (fun b hb ↦ ⟨(inside b).2 hb.1, (Set.encard_le_encard Set.sdiff_subset).trans hb.2⟩)
    X (fun b hb ↦ ?_)).2 (hX _)
  exact (isColimitOver_congr (fun I ↦ ⟨fun h ↦ ⟨h.1, h.1.trans ((inside b).1 hb.1), h.2⟩,
    fun h ↦ ⟨h.1, h.2.2⟩⟩) b X).1 (hX b)

/-- The nonempty shifts used in HA 6.1.1.26 are Cartesian for every diagram.
For `U ⊆ b` the nonempty `I` with `I ∪ U ⊆ b` have greatest element `b`. -/
theorem isCartesianCube_unionCube (X : nerve (Set S) ⟶ C) {U : Set S} (hU : U.Nonempty) :
    IsCartesianCube (unionCube X U) := by
  have hle (b : Set S) (hb : U ⊆ b) : unionIndex U ∅ ≤ b :=
    Set.union_subset (Set.empty_subset _) hb
  refine (isLimitOver_comp_iff (unionIndex U) (R := fun I ↦ I.Nonempty)
    (R' := fun b ↦ U ⊆ b) (fun I _ ↦ Set.empty_subset I) hle
    (fun _ _ ↦ Set.subset_union_right) (fun b hb ↦ ?_) X).2
      (isLimitOver_of_mem hle Set.subset_union_right X)
  have greatest : unionIndex U b ≤ b := Set.union_subset subset_rfl hb
  exact ⟨⟨b, hU.mono hb, greatest⟩, .inl fun I hI J hJ ↦
    ⟨b, ⟨hU.mono hb, greatest⟩, Set.subset_union_left.trans hI.2,
      Set.subset_union_left.trans hJ.2⟩⟩

/-- Dually a nonempty shift is coCartesian. Deleting `U` always gives a proper subset. -/
theorem isCocartesianCube_unionCube (X : nerve (Set S) ⟶ C) {U : Set S} (hU : U.Nonempty) :
    IsCocartesianCube (unionCube X U) := by
  have lower : ∀ ⦃I J : Set S⦄, I ⊆ J → J ≠ Set.univ → I ≠ Set.univ := by
    intro I J h hJ e
    rw [e] at h
    exact hJ (Set.univ_subset_iff.mp h)
  have proper : (Set.univ : Set S) \ U ≠ Set.univ := by
    intro h
    obtain ⟨s, hs⟩ := hU
    have hmem : s ∈ (Set.univ : Set S) \ U := by
      rw [h]
      exact Set.mem_univ s
    exact hmem.2 hs
  refine (isColimitOver_unionCube_iff X U (A := Set.univ) (R := fun I ↦ I ≠ Set.univ)
    (fun I _ ↦ Set.subset_univ I) lower).2 ?_
  rw [Set.univ_union]
  exact isColimitOver_of_mem (R := fun b : Set S ↦ b \ U ≠ Set.univ)
    (fun I _ ↦ Set.subset_univ I) proper X

/-- A pointwise limit of Cartesian cubes is Cartesian. Only the individual
pointwise limits in the given cone are needed. -/
theorem IsCartesianCube.of_pointwiseLimit {K : SSet.{u}}
    (q : simplicialLeftCone K ⟶ (ihom (nerve (Set S))).obj C)
    (hq : ∀ x : (nerve (Set S)) _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex x C))
    (h : ∀ k : K _⦋0⦌, IsCartesianCube ((functionSpaceVertexEquiv _ C).symm
      (q.app (op ⦋0⦌) (leftConeBaseVertex k)))) :
    IsCartesianCube ((functionSpaceVertexEquiv _ C).symm
      (q.app (op ⦋0⦌) (simplicialLeftConeVertex K))) := by
  have hR (I : Set S) (_ : I.Nonempty) : (∅ : Set S) ≤ I := Set.empty_subset I
  obtain ⟨c, ⟨hl, hr⟩, -⟩ := existsUnique_leftCone (R := fun I : Set S ↦ I.Nonempty) hR
  refine ⟨c, hl, hr, isLimitDiagram_comp_of_pointwise c q (fun _ ↦ hq _) (fun k ↦ ?_)⟩
  exact (isLimitOver_iff_of_cone hR hl hr _).1 (h k)

omit [C.Quasicategory] in
/-- The intermediate cube in HA 6.1.1.26 is Cartesian whenever the indicated
pointwise limit is supplied. No preservation of limits by `F` is needed. -/
theorem isCartesianCube_of_unionCube_limit [D.Quasicategory]
    (X : nerve (Set S) ⟶ C) (F : C ⟶ D)
    (q : simplicialLeftCone (nerve {U : Set S // U.Nonempty}) ⟶ (ihom (nerve (Set S))).obj D)
    (hq : ∀ x : (nerve (Set S)) _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex x D))
    (h : simplicialJoinInr _ _ ≫ q =
      subsetInclusion (fun U : Set S ↦ U.Nonempty) ≫ unionFamily (X ≫ F)) :
    IsCartesianCube ((functionSpaceVertexEquiv _ D).symm
      (q.app (op ⦋0⦌) (simplicialLeftConeVertex _))) := by
  refine IsCartesianCube.of_pointwiseLimit q hq fun k ↦ ?_
  obtain ⟨U, rfl⟩ := nerveVertex_surjective k
  have step : q.app (op ⦋0⦌) (leftConeBaseVertex (nerveVertex U)) =
      (unionFamily (X ≫ F)).app (op ⦋0⦌) (nerveVertex U.val) := by
    change ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌)) (nerveVertex U) = _
    rw [h]
    rfl
  rw [step, unionFamily_vertex, Equiv.symm_apply_apply]
  exact isCartesianCube_unionCube _ U.property

open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits
  admitsFiniteLimits_iff_exists_isLimitDiagram)

omit [C.Quasicategory] in
/-- Construct the Cartesian intermediate cube of HA 6.1.1.26 from finite limits
in the target. Its cone is limiting both in the functor category
and at every vertex. -/
theorem exists_cartesian_unionCube_limit [Finite S] [D.Quasicategory]
    (X : nerve (Set S) ⟶ C) (F : C ⟶ D)
    (hD : AdmitsFiniteLimits D) :
    ∃ q : simplicialLeftCone (nerve {U : Set S // U.Nonempty}) ⟶ (ihom (nerve (Set S))).obj D,
      simplicialLeftConeDiagram.app _ ≫ q =
        subsetInclusion (fun U : Set S ↦ U.Nonempty) ≫ unionFamily (X ≫ F) ∧
      IsLimitDiagram q ∧
      (∀ x : (nerve (Set S)) _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex x D)) ∧
      IsCartesianCube ((functionSpaceVertexEquiv _ D).symm
        (q.app (op ⦋0⦌) (simplicialLeftConeVertex _))) := by
  have : (nerve {U : Set S // U.Nonempty}).Finite := FinitePosetAttachment.nerveFin
  obtain ⟨q, hb, hl, hp⟩ := exists_pointwiseLimitDiagram
    (subsetInclusion (fun U : Set S ↦ U.Nonempty) ≫ unionFamily (X ≫ F))
    (fun _ ↦ (admitsFiniteLimits_iff_exists_isLimitDiagram D).1 hD
      (nerve {U : Set S // U.Nonempty}) _)
  exact ⟨q, hb, hl, hp, isCartesianCube_of_unionCube_limit X F q hp hb⟩

end HigherAlgebra.Excision
