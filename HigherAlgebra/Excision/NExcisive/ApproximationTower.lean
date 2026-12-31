module

public import HigherAlgebra.Excision.Differentiable
public import HigherAlgebra.Excision.NExcisive.ApproximationStep
public import HigherAlgebra.Localization.SequentialComposites
import HigherAlgebra.Excision.NExcisive.CartesianReplacement
import HigherAlgebra.Limits.CommutingColimits
import HigherAlgebra.Limits.InterleavedSequences
import HigherToposTheory.Chapter1.FinitePosetAttachment
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.SequentialDiagramComparison
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

/-!
# The tower of excisive approximations

We repeat the approximation step and get a sequence of functors `F_0 ⟶ F_1 ⟶ ⋯` that starts at a
given functor `F_0 : C ⟶ D`. An approximation tower is such a sequence together with its pointwise
colimit (`IsApproximationTower`). We prove two facts about it.

* A functor that sends strongly cocartesian cubes to Cartesian cubes inverts the arrow from `F_0` to
  the colimit, because it inverts every step
  (`IsApproximationTower.isEquivalenceEdge_representedEdge`).
* If `D` is differentiable, then the colimit sends strongly cocartesian cubes to Cartesian cubes
  (`IsApproximationTower.isCubeExcisive`). For a strongly cocartesian cube `X`, every arrow
  `F_n(X) ⟶ F_{n+1}(X)` factors through a Cartesian cube. So the sequence `F_n(X)` has the same
  colimit as a sequence of Cartesian cubes, and this colimit is Cartesian because sequential
  colimits commute with finite limits.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Localization HigherAlgebra.Quasicategories
open HigherToposTheory.LocalEquivalences (representedEdge)
open HigherToposTheory.LeftExactInfinityCategories (AdmitsFiniteLimits)
open HigherToposTheory.UniversalToposSheafMorphisms (IsEquivalenceEdge.comp_functor)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {S : Type u} {C D D' : SSet.{u}} {J : nerve (Set S) ⟶ (ihom C).obj C}

/-- A sequence of functors `C ⟶ D` with its pointwise colimit is an approximation tower if all the
arrows from one functor to the next one are approximation steps. -/
structure IsApproximationTower (J : nerve (Set S) ⟶ (ihom C).obj C)
    (X : nerve (WithTop (ULift.{u} ℕ)) ⟶ (ihom C).obj D) : Prop where
  step (n : ℕ) : IsApproximationStep J ((functionSpaceVertexEquiv C D).symm
    (X.app (op ⦋0⦌) (nerveVertex (stage n)))) (nerveLEEdge (stage_le_succ n) ≫ X)
  isColimitDiagram (c : C _⦋0⦌) : IsColimitDiagram (K := nerve (ULift.{u} ℕ))
    ((nerveWithTopIso (ULift.{u} ℕ)).hom ≫ X ≫ evalAtVertex c D)

/-- The arrow from `n` to `n + 1` in the base of the cone on the sequence `0 ≤ 1 ≤ ⋯`. -/
private theorem natSuccEdge_comp_nerveWithTopIso (n : ℕ) :
    (SSet.yonedaEquiv.symm (natSuccEdge.{u} n) ≫
      simplicialRightConeDiagram.app (nerve (ULift.{u} ℕ))) ≫ (nerveWithTopIso (ULift.{u} ℕ)).hom =
        nerveLEEdge (stage_le_succ n) := by
  refine (Category.assoc _ _ _).trans ((congrArg (SSet.yonedaEquiv.symm (natSuccEdge.{u} n) ≫ ·)
    (inl_nerveWithTopIso _)).trans ?_)
  refine nerve_hom_ext_of_vertices fun x ↦ ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i <;> rfl

private theorem functionSpaceVertexEquiv_symm_post (v : ((ihom C).obj D) _⦋0⦌) (g : D ⟶ D') :
    (functionSpaceVertexEquiv C D').symm (((ihom C).map g).app (op ⦋0⦌) v) =
      (functionSpaceVertexEquiv C D).symm v ≫ g := by
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv C D).surjective v
  rw [functionSpaceVertexEquiv_post, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable [D.Quasicategory]

/-- Every functor is the first member of an approximation tower. -/
theorem IsJoinCube.exists_isApproximationTower [Finite S] (hJ : IsJoinCube J)
    (hD : AdmitsFiniteLimits D) (hD' : HasColimitsOfShape (nerve (ULift.{u} ℕ)) D) (F : C ⟶ D) :
    ∃ X : nerve (WithTop (ULift.{u} ℕ)) ⟶ (ihom C).obj D, IsApproximationTower J X ∧
      X.app (op ⦋0⦌) (nerveVertex (stage 0)) = functionSpaceVertexEquiv C D F := by
  have h (v : ((ihom C).obj D) _⦋0⦌) : ∃ (w : ((ihom C).obj D) _⦋0⦌) (θ : _), IsArrow θ v w ∧
      IsApproximationStep J ((functionSpaceVertexEquiv C D).symm v) θ := by
    obtain ⟨F', θ, h, h'⟩ := hJ.exists_isApproximationStep hD
      ((functionSpaceVertexEquiv C D).symm v)
    rw [Equiv.apply_symm_apply] at h
    exact ⟨_, θ, h, h'⟩
  choose next θ hθ hθ' using h
  choose e he using fun v ↦ (hθ v).exists_edge
  let z : ℕ → ((ihom C).obj D) _⦋0⦌ := fun n ↦ next^[n] (functionSpaceVertexEquiv C D F)
  have hz (n : ℕ) : z (n + 1) = next (z n) := Function.iterate_succ_apply' _ _ _
  obtain ⟨Φ, hΦ⟩ := exists_sequentialDiagram_of_edges (fun n ↦ z n)
    fun n ↦ Edge.mk (e (z n)).edge (e (z n)).src_eq ((e (z n)).tgt_eq.trans (hz n).symm)
  obtain ⟨q, hq, hq'⟩ : ∃ q : simplicialRightCone (nerve (ULift.{u} ℕ)) ⟶ (ihom C).obj D,
      simplicialRightConeDiagram.app _ ≫ q = Φ ∧ IsColimitDiagram q :=
    exists_colimitDiagram_functorSimplicialSet Φ fun _ ↦ hD' _
  let X : nerve (WithTop (ULift.{u} ℕ)) ⟶ (ihom C).obj D := (nerveWithTopIso (ULift.{u} ℕ)).inv ≫ q
  have hX (n : ℕ) : nerveLEEdge (stage_le_succ n) ≫ X = θ (z n) := by
    rw [← he, ← natSuccEdge_comp_nerveWithTopIso, Category.assoc, Iso.hom_inv_id_assoc,
      Category.assoc, hq]
    exact (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ (hΦ n))
  have hX₀ (n : ℕ) : X.app (op ⦋0⦌) (nerveVertex (stage n)) = z n := by
    rw [← (hθ (z n)).1, ← hX, ← (isArrow_nerveLEEdge (stage_le_succ n)).1]
    rfl
  refine ⟨X, ⟨fun n ↦ ?_, fun c ↦ ?_⟩, hX₀ 0⟩
  · rw [hX, hX₀]
    exact hθ' _
  · have h : (nerveWithTopIso (ULift.{u} ℕ)).hom ≫ X ≫ evalAtVertex c D = q ≫ evalAtVertex c D := by
      rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact (congrArg (IsColimitDiagram (K := nerve (ULift.{u} ℕ))) h).mpr
      ((isColimitDiagram_functorSimplicialSet_iff (K := nerve (ULift.{u} ℕ)) q
        fun _ ↦ hD' _).1 hq' c)

/-- Postcomposition with a functor preserves approximation towers if the functor preserves Cartesian
cubes and sequential colimits. -/
theorem IsApproximationTower.postcomp [Finite S] [D'.Quasicategory] (hD : AdmitsFiniteLimits D)
    {X : nerve (WithTop (ULift.{u} ℕ)) ⟶ (ihom C).obj D} (h : IsApproximationTower J X)
    {g : D ⟶ D'} (hg : ∀ Z : nerve (Set S) ⟶ D, IsCartesianCube Z → IsCartesianCube (Z ≫ g))
    (hg' : ∀ q : simplicialRightCone (nerve (ULift.{u} ℕ)) ⟶ D, IsColimitDiagram q →
      IsColimitDiagram (q ≫ g)) :
    IsApproximationTower J (X ≫ (ihom C).map g) where
  step n := by
    have h' := (h.step n).postcomp hD hg
    rw [Category.assoc, ← functionSpaceVertexEquiv_symm_post] at h'
    exact h'
  isColimitDiagram c := by
    have h' := hg' _ (h.isColimitDiagram c)
    refine (congrArg (IsColimitDiagram (K := nerve (ULift.{u} ℕ))) ?_).mpr h'
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg ((nerveWithTopIso (ULift.{u} ℕ)).hom ≫ ·) (by
      rw [Category.assoc, Category.assoc, ihom_map_comp_evalAtVertex])

/-- The arrow from the first member of an approximation tower to the colimit is inverted by every
functor `G` that sends the strongly cocartesian cubes to Cartesian cubes. -/
theorem IsApproximationTower.isEquivalenceEdge_representedEdge [Finite S] [C.Quasicategory]
    (hJ : IsJoinCube J) (hD : AdmitsFiniteLimits D)
    {X : nerve (WithTop (ULift.{u} ℕ)) ⟶ (ihom C).obj D} (h : IsApproximationTower J X)
    {G : C ⟶ D} (hG : IsCubeExcisive S G) :
    IsEquivalenceEdge (representedEdge (functionSpaceVertexEquiv C D G)
      (nerveLEEdge (le_top : stage 0 ≤ ⊤) ≫ X)) := by
  refine isEquivalenceEdge_representedEdge_nerveLEEdge_top ?_ fun n ↦
    (h.step n).isEquivalenceEdge_representedEdge hJ hD hG
  refine (isColimitDiagram_functorSimplicialSet_iff (K := nerve (ULift.{u} ℕ)) _ fun c ↦
    ⟨_, rfl, h.isColimitDiagram c⟩).2 h.isColimitDiagram

omit [D.Quasicategory] in
/-- Suppose that the colimits of shape `I` commute with finite limits. Then a pointwise colimit of
Cartesian cubes is a Cartesian cube. -/
private theorem isCartesianCube_colimitConeApex [Finite S] {I : SSet.{u}}
    (h : ColimitsCommuteWithFiniteLimits I D)
    {q : simplicialJoin I (Δ[0] : SSet.{u}) ⟶ (ihom (nerve (Set S))).obj D}
    (hq : ∀ x, IsColimitDiagram (q ≫ evalAtVertex x D))
    (hq' : ∀ i : I _⦋0⦌, IsCartesianCube ((functionSpaceVertexEquiv _ D).symm
      ((simplicialJoinInl _ _ ≫ q).app (op ⦋0⦌) i))) :
    IsCartesianCube ((functionSpaceVertexEquiv _ D).symm (colimitConeApex q)) := by
  have hR (T : Set S) (_ : T.Nonempty) : ∅ ≤ T := bot_le
  obtain ⟨c, ⟨hl, hr⟩, -⟩ := existsUnique_leftCone hR
  have : (nerve {T : Set S // T.Nonempty}).Finite := FinitePosetAttachment.nerveFin
  exact ⟨c, hl, hr, h.isLimitDiagram_comp c q (fun _ ↦ hq _) fun i ↦
    (isLimitOver_iff_of_cone hR hl hr _).1 (hq' i)⟩

/-- If `D` is differentiable, then the colimit of an approximation tower sends strongly cocartesian
cubes to Cartesian cubes. -/
theorem IsApproximationTower.isCubeExcisive [Finite S] [C.Quasicategory] (hJ : IsJoinCube J)
    (hD : IsDifferentiable D) {X : nerve (WithTop (ULift.{u} ℕ)) ⟶ (ihom C).obj D}
    (h : IsApproximationTower J X) :
    IsCubeExcisive S ((functionSpaceVertexEquiv C D).symm
      (X.app (op ⦋0⦌) (nerveVertex ⊤))) := by
  obtain ⟨hD₁, hD₂, hD₃⟩ := (isDifferentiable_iff D).1 hD
  intro W hW
  let F (n : ℕ) : C ⟶ D := (functionSpaceVertexEquiv C D).symm
    (X.app (op ⦋0⦌) (nerveVertex (stage n)))
  have hF (n : ℕ) : functionSpaceVertexEquiv C D (F n) =
    X.app (op ⦋0⦌) (nerveVertex (stage n)) := Equiv.apply_symm_apply _ _
  have step (n : ℕ) := (h.step n).exists_isTriangle hJ hD₁ (F' := F (n + 1))
    (by
      rw [hF, hF]
      exact (isArrow_nerveLEEdge (stage_le_succ n)).map X) hW
  choose Y ζ κ hY hζ hκ t using step
  let c : simplicialRightCone (nerve (ULift.{u} ℕ)) ⟶ (ihom (nerve (Set S))).obj D :=
    (nerveWithTopIso (ULift.{u} ℕ)).hom ≫ X ≫ (pre W).app D
  have hc : IsColimitDiagram c := by
    refine (isColimitDiagram_functorSimplicialSet_iff (K := nerve (ULift.{u} ℕ)) c
      fun _ ↦ hD₂ _).2 fun x ↦ ?_
    refine (congrArg (IsColimitDiagram (K := nerve (ULift.{u} ℕ))) ?_).mp
      (h.isColimitDiagram (W.app (op ⦋0⦌) x))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (fun G ↦ (nerveWithTopIso (ULift.{u} ℕ)).hom ≫ X ≫ G)
      (SliceClassification.pre_evaluation W x).symm
  have hc' (n : ℕ) : SSet.yonedaEquiv.symm (natSuccEdge n) ≫
      simplicialRightConeDiagram.app (nerve (ULift.{u} ℕ)) ≫ c =
        (nerveLEEdge (stage_le_succ n) ≫ X) ≫ (pre W).app D := by
    rw [← natSuccEdge_comp_nerveWithTopIso]
    simp only [Category.assoc]
    rfl
  obtain ⟨q, hq, hq', e, he, he'⟩ := exists_isColimitDiagram_of_interleaving hc
    (fun Φ ↦ exists_colimitDiagram_functorSimplicialSet Φ fun _ ↦ hD₂ _) hζ hκ
      fun n ↦ (hc' n).symm ▸ t n
  have hcY : IsCartesianCube ((functionSpaceVertexEquiv _ D).symm (colimitConeApex q)) := by
    refine isCartesianCube_colimitConeApex hD₃
      ((isColimitDiagram_functorSimplicialSet_iff (K := nerve (ULift.{u} ℕ)) q
        fun _ ↦ hD₂ _).1 hq) fun i ↦ ?_
    obtain ⟨⟨n⟩, rfl⟩ := nerveVertex_surjective i
    exact (congrArg (fun v ↦ IsCartesianCube ((functionSpaceVertexEquiv _ D).symm v))
      (hq' n)).mpr ((congrArg IsCartesianCube (Equiv.symm_apply_apply _ _)).mpr (hY n))
  refine (isCartesianCube_iff_of_isEquivalenceEdge ?_ he).2 hcY
  rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply,
    ← nerveWithTopIso_app_coneVertex]
  exact he'

end HigherAlgebra.Excision
