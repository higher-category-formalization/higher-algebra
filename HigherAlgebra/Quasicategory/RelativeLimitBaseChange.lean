module

public import HigherToposTheory.Chapter2.RelativeOvercategories
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherAlgebra.Quasicategory.RelativeLimit
import LeanFormalizations.Quasicategories.NerveJoin

/-!
# Detecting relative limits after base change

Let `p : X ⟶ Y` be an inner fibration of simplicial sets. We show that a cone in `X` is a limit
relative to `p` as soon as this holds after base change to the simplices of the overcategories of
`Y`, that is, to maps `Δ[n] ⋆ K ⟶ Y` where `K` is the shape of the cone. If the diagram is indexed
by the nerve of a partially ordered set, then `Δ[n] ⋆ K` is also the nerve of a partially ordered
set. Hence it is enough to consider base changes to such nerves
(`isRelativeLimitDiagram_iff_forall_nerve`).

A partially ordered set is given here as a category with at most one morphism between two objects
in which isomorphic objects are equal.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (simplicialLeftCone simplicialOvercategory
  simplicialOvercategoryChange simplicialOvercategoryHomEquiv simplicialOvercategoryHomEquiv_change
  simplicialOvercategoryHomEquiv_naturality simplicialOvercategoryHomEquiv_postcomp
  relativeSimplicialOvercategory simplicialOvercategoryRelativeComparison_homEquiv
  simplicialOvercategoryHomEquiv_restrict simplicialOvercategoryRelativeComparison
  simplicialOvercategoryRelativeComparison_fst simplicialOvercategoryRelativeComparison_snd
  trivialKanFibrations)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory (simplicialJoinBifunctor simplicialJoin simplicialJoinInr
  simplicialJoinInr_naturality)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategory

variable {I K X Y Z : SSet.{u}}

/-- Let `d : K ⟶ X` be a diagram, `k : I ⟶ K` and `p : X ⟶ Y`. The comparison map from cones over
`d` to cones over `k ≫ d` relative to `p` is a trivial fibration if this holds for every lift of `d`
to the pullback of `p` along a map from the join of a simplex and `K`. -/
theorem trivialKanFibrations_relativeComparison_of_forall_stdSimplex (k : I ⟶ K) (d : K ⟶ X)
    (p : X ⟶ Y)
    (H : ∀ (n : ℕ) (σ : simplicialJoin (Δ[n] : SSet.{u}) K ⟶ Y) (d' : K ⟶ pullback p σ),
      d' ≫ pullback.fst p σ = d → d' ≫ pullback.snd p σ = simplicialJoinInr _ _ →
        trivialKanFibrations (simplicialOvercategoryRelativeComparison k d' (pullback.snd p σ))) :
    trivialKanFibrations (simplicialOvercategoryRelativeComparison k d p) := by
  rintro _ _ _ @⟨n⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let j := (boundary.{u} n).ι
  have hid (A B : SSet.{u}) : simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 B) = 𝟙 _ :=
    simplicialJoinBifunctor.map_id (A, B)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = simplicialOvercategoryHomEquiv _ _ (g ≫ pullback.snd _ _) := ⟨_, rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f₁, f₁ = simplicialOvercategoryHomEquiv _ _ f := ⟨_, rfl⟩
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = simplicialOvercategoryHomEquiv _ _ (g ≫ pullback.fst _ _) :=
    ⟨_, rfl⟩
  have h₁ : simplicialJoinBifunctor.map (𝟙 _ ×ₘ k) ≫ f₁.val =
      simplicialJoinBifunctor.map (j ×ₘ 𝟙 I) ≫ g₁.val := by
    rw [hf₁, hg₁, ← simplicialOvercategoryHomEquiv_naturality, ← sq.w_assoc,
      simplicialOvercategoryRelativeComparison_fst, simplicialOvercategoryHomEquiv_restrict]
  have h₂ : f₁.val ≫ p = simplicialJoinBifunctor.map (j ×ₘ 𝟙 K) ≫ σ.val := by
    rw [hf₁, hσ, ← simplicialOvercategoryHomEquiv_naturality, ← sq.w_assoc,
      simplicialOvercategoryRelativeComparison_snd, simplicialOvercategoryHomEquiv_postcomp]
  have h₃ : g₁.val ≫ p = simplicialJoinBifunctor.map (𝟙 _ ×ₘ k) ≫ σ.val := by
    have h := simplicialOvercategoryHomEquiv_change (k ≫ d) (𝟙 I) p (r := k ≫ d ≫ p) (by simp)
      (g ≫ pullback.fst _ _)
    rw [(Category.assoc g _ _).trans ((congrArg (g ≫ ·) pullback.condition).trans
      (Category.assoc g _ _).symm), simplicialOvercategoryHomEquiv_restrict, hid,
      Category.id_comp, ← hg₁, ← hσ] at h
    exact h.symm
  -- the diagram and the lifting problem over the pullback of `p` along `σ`
  obtain ⟨d', hd, hd'⟩ : ∃ d' : K ⟶ pullback p σ.val, d' ≫ pullback.fst p σ.val = d ∧
      d' ≫ pullback.snd p σ.val = simplicialJoinInr _ _ :=
    ⟨pullback.lift d (simplicialJoinInr _ _) σ.property.symm, pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
  have := H n σ.val d' hd hd' _ ⟨n⟩
  let f' : (∂Δ[n] : SSet.{u}) ⟶ simplicialOvercategory d' :=
    (simplicialOvercategoryHomEquiv d' _).symm ⟨pullback.lift f₁.val _ h₂, by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, f₁.property, hd]
      · rw [Category.assoc, pullback.lift_snd, simplicialJoinInr_naturality, Category.id_comp, hd']⟩
  let g₁' : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory (k ≫ d') :=
    (simplicialOvercategoryHomEquiv (k ≫ d') _).symm ⟨pullback.lift g₁.val _ h₃, by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, g₁.property, Category.assoc, hd]
      · rw [Category.assoc, pullback.lift_snd, simplicialJoinInr_naturality, Category.assoc, hd']⟩
  let g₂' : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory (d' ≫ pullback.snd p σ.val) :=
    (simplicialOvercategoryHomEquiv _ _).symm ⟨𝟙 _, (Category.comp_id _).trans hd'.symm⟩
  have hf' := congrArg Subtype.val ((simplicialOvercategoryHomEquiv d' _).apply_symm_apply
    ⟨pullback.lift f₁.val _ h₂, _⟩ : simplicialOvercategoryHomEquiv d' _ f' = _)
  have hg₁' := congrArg Subtype.val ((simplicialOvercategoryHomEquiv (k ≫ d') _).apply_symm_apply
    ⟨pullback.lift g₁.val _ h₃, _⟩ : simplicialOvercategoryHomEquiv _ _ g₁' = _)
  have hg₂' := congrArg Subtype.val ((simplicialOvercategoryHomEquiv _ _).apply_symm_apply
    ⟨𝟙 _, _⟩ : simplicialOvercategoryHomEquiv (d' ≫ pullback.snd p σ.val) _ g₂' = _)
  dsimp only at hf' hg₁' hg₂'
  have ext' {A T W : SSet.{u}} {t : T ⟶ W} {a b : A ⟶ simplicialOvercategory t}
      (h : (simplicialOvercategoryHomEquiv t A a).val =
        (simplicialOvercategoryHomEquiv t A b).val) : a = b :=
    (simplicialOvercategoryHomEquiv t A).injective (Subtype.ext h)
  obtain ⟨g', hg'₁, hg'₂⟩ : ∃ g' : (Δ[n] : SSet.{u}) ⟶
      relativeSimplicialOvercategory k d' (pullback.snd p σ.val),
        g' ≫ pullback.fst _ _ = g₁' ∧ g' ≫ pullback.snd _ _ = g₂' :=
    ⟨pullback.lift g₁' g₂' (ext' (by
      rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_change, hg₁',
        hg₂', pullback.lift_snd, hid, Category.id_comp, Category.comp_id])),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have sq' : CommSq f' j (simplicialOvercategoryRelativeComparison k d' (pullback.snd p σ.val))
      g' := ⟨by
    apply pullback.hom_ext
    · refine ext' ?_
      rw [Category.assoc f', Category.assoc j, hg'₁,
        (simplicialOvercategoryRelativeComparison_homEquiv k d' _ f').1,
        simplicialOvercategoryHomEquiv_naturality, hf', hg₁']
      apply pullback.hom_ext
      · simpa only [Category.assoc, pullback.lift_fst] using h₁
      · simp only [Category.assoc, pullback.lift_snd, ← Functor.map_comp, prod_comp,
          Category.id_comp, Category.comp_id]
    · refine ext' ?_
      rw [Category.assoc f', Category.assoc j, hg'₂,
        (simplicialOvercategoryRelativeComparison_homEquiv k d' _ f').2,
        simplicialOvercategoryHomEquiv_naturality, hf', hg₂', pullback.lift_snd, Category.comp_id]⟩
  obtain ⟨l, hl₁, hl₂⟩ : ∃ l, j ≫ l = f' ∧ l ≫ _ = g' := ⟨_, sq'.fac_left, sq'.fac_right⟩
  have h₄ := (simplicialOvercategoryRelativeComparison_homEquiv k d' (pullback.snd p σ.val) l).1
  have h₅ := (simplicialOvercategoryRelativeComparison_homEquiv k d' (pullback.snd p σ.val) l).2
  rw [reassoc_of% hl₂, hg'₁, hg₁'] at h₄
  rw [reassoc_of% hl₂, hg'₂, hg₂'] at h₅
  let m := l ≫ simplicialOvercategoryChange d' (𝟙 _) (pullback.fst p σ.val)
    ((Category.id_comp _).trans hd)
  have hm : (simplicialOvercategoryHomEquiv d _ m).val =
      (simplicialOvercategoryHomEquiv d' _ l).val ≫ pullback.fst p σ.val := by
    rw [simplicialOvercategoryHomEquiv_change, hid, Category.id_comp]
  refine CommSq.HasLift.mk' ⟨m, ?_, ?_⟩
  · refine ext' ?_
    rw [simplicialOvercategoryHomEquiv_naturality, hm, ← Category.assoc,
      ← simplicialOvercategoryHomEquiv_naturality, hl₁, hf', pullback.lift_fst, hf₁]
  · apply pullback.hom_ext
    · refine ext' ?_
      rw [Category.assoc m, (simplicialOvercategoryRelativeComparison_homEquiv k d p m).1, hm,
        ← Category.assoc, ← h₄, pullback.lift_fst, hg₁]
    · refine ext' ?_
      rw [Category.assoc m, (simplicialOvercategoryRelativeComparison_homEquiv k d p m).2, hm,
        Category.assoc, pullback.condition, ← Category.assoc, ← h₅, Category.id_comp, hσ]

private theorem isThin_join (C D : Type u) [SmallCategory C] [SmallCategory D] [Quiver.IsThin C]
    [Quiver.IsThin D] : Quiver.IsThin (Join C D) := by
  rintro (_ | _) (_ | _)
  · exact ⟨fun _ _ ↦ ULift.down_injective (Subsingleton.elim _ _)⟩
  · exact ⟨fun _ _ ↦ Subsingleton.elim (α := PUnit) _ _⟩
  · exact ⟨fun f ↦ (Join.false_of_right_to_left f).elim⟩
  · exact ⟨fun _ _ ↦ ULift.down_injective (Subsingleton.elim _ _)⟩

private theorem skeletal_join {C D : Type u} [SmallCategory C] [SmallCategory D]
    (hC : Skeletal C) (hD : Skeletal D) : Skeletal (Join C D) := by
  rintro (_ | _) (_ | _) ⟨i⟩
  · exact congrArg Join.left (hC ⟨(Join.inclLeftFullyFaithful C D).preimageIso i⟩)
  · exact (Join.false_of_right_to_left i.inv).elim
  · exact (Join.false_of_right_to_left i.hom).elim
  · exact congrArg Join.right (hD ⟨(Join.inclRightFullyFaithful C D).preimageIso i⟩)

/-- The join of a simplex and the left cone over the nerve of a partially ordered set is the nerve
of a partially ordered set. -/
private theorem exists_iso_nerve (n : ℕ) (D : Type u) [SmallCategory D] [Quiver.IsThin D]
    (hD : Skeletal D) :
    ∃ (C : Type u) (_ : SmallCategory C), Quiver.IsThin C ∧ Skeletal C ∧
      Nonempty (simplicialJoin (Δ[n] : SSet.{u}) (simplicialLeftCone (nerve D)) ≅ nerve C) := by
  have h (m : ℕ) (E : Type u) [SmallCategory E] [Quiver.IsThin E] (hE : Skeletal E) {T : SSet.{u}}
      (e : T ≅ nerve E) : ∃ (C : Type u) (_ : SmallCategory C), Quiver.IsThin C ∧ Skeletal C ∧
        Nonempty (simplicialJoin (Δ[m] : SSet.{u}) T ≅ nerve C) :=
    ⟨Join (ULift.{u} (Fin (m + 1))) E, inferInstance, isThin_join _ _,
      skeletal_join (fun _ _ h ↦ le_antisymm h.some.hom.le h.some.inv.le) hE,
      ⟨simplicialJoinBifunctor.mapIso (Iso.prod (stdSimplex.isoNerve m) e) ≪≫
        (LeanFormalizations.Quasicategories.nerveJoinIso _ _).symm⟩⟩
  obtain ⟨C, _, _, hC, ⟨e⟩⟩ := h 0 D hD (Iso.refl _)
  exact h n C hC e

/-- Base change along isomorphic simplicial sets over `Y`. -/
private theorem isRelativeLimitDiagram_pullback_snd_of_iso (p : X ⟶ Y) [InnerFibration p]
    (c : simplicialLeftCone I ⟶ X) {T T' : SSet.{u}} (σ : T ⟶ Y)
    (c' : simplicialLeftCone I ⟶ pullback p σ) (hc : c' ≫ pullback.fst p σ = c) (e : T ≅ T')
    (h : ∀ (b : T' ⟶ Y) (c' : simplicialLeftCone I ⟶ pullback p b), c' ≫ pullback.fst p b = c →
      IsRelativeLimitDiagram (pullback.snd p b) c') :
    IsRelativeLimitDiagram (pullback.snd p σ) c' := by
  have w : pullback.fst p σ ≫ p = (pullback.snd p σ ≫ e.hom) ≫ e.inv ≫ σ := by
    rw [Category.assoc, e.hom_inv_id_assoc, pullback.condition]
  have hg : pullback.lift _ _ w ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have sq : IsPullback (pullback.lift _ _ w) (pullback.snd p σ) (pullback.snd p (e.inv ≫ σ))
      e.hom := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback p (e.inv ≫ σ))
    rw [hg, e.hom_inv_id_assoc]
    exact IsPullback.of_hasPullback p σ
  exact isRelativeLimitDiagram_of_isPullback sq (h _ _ (by rw [Category.assoc, hg, hc]))

/-- Let `p : X ⟶ Y` be an inner fibration and `D` a partially ordered set. A cone in `X` over the
nerve of `D` is a limit relative to `p` if and only if this holds after every base change along a
map from the nerve of a partially ordered set to `Y` and for every lift of the cone to the base
change. -/
theorem isRelativeLimitDiagram_iff_forall_nerve {D : Type u} [SmallCategory D] [Quiver.IsThin D]
    (hD : Skeletal D) (p : X ⟶ Y) [InnerFibration p] (c : simplicialLeftCone (nerve D) ⟶ X) :
    IsRelativeLimitDiagram p c ↔ ∀ (C : Type u) [SmallCategory C] [Quiver.IsThin C],
      Skeletal C → ∀ (b : nerve C ⟶ Y) (c' : simplicialLeftCone (nerve D) ⟶ pullback p b),
        c' ≫ pullback.fst p b = c → IsRelativeLimitDiagram (pullback.snd p b) c' := by
  refine ⟨fun h C _ _ _ b c' hc ↦
    isRelativeLimitDiagram_of_isPullback (IsPullback.of_hasPullback p b) (hc.symm ▸ h), fun h ↦ ?_⟩
  rw [isRelativeLimitDiagram_iff]
  refine trivialKanFibrations_relativeComparison_of_forall_stdSimplex _ _ _ fun n σ c' hc _ ↦ ?_
  refine (isRelativeLimitDiagram_iff (pullback.snd p σ) c').1 ?_
  obtain ⟨C, _, _, hC, ⟨e⟩⟩ := exists_iso_nerve n D hD
  exact isRelativeLimitDiagram_pullback_snd_of_iso p c σ c' hc e (h C hC)

end HigherAlgebra.Quasicategory
