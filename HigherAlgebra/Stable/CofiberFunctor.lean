module

public import HigherAlgebra.Stable.ExactFunctor
public import HigherAlgebra.Stable.FiberSequences
import HigherAlgebra.Limits.PullbackCancellation
import HigherAlgebra.Pointed.CofiberAdjunction
import HigherAlgebra.Pointed.CofiberChoices
import HigherAlgebra.Stable.FunctorCategory
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

/-!
# The cofiber functor of a stable quasicategory is exact

Let `C` be a stable quasicategory. A choice of cofibers for all arrows gives a functor from the
arrows of `C` to `C`. It is a left adjoint, so it preserves finite colimits, and its source and
target are stable. Hence it is exact.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Limits HigherAlgebra.Pointed
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open SSet (Edge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}} [C.Quasicategory]

/-- A trivial Kan fibration has a section. -/
private theorem exists_section {X Y : SSet.{u}} {p : X ⟶ Y} (hp : trivialKanFibrations p) :
    ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y := by
  have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
    rw [SSet.rlp_monomorphisms]
    exact hp
  have := hp (initial.to Y) (.infer_property _)
  have sq : CommSq (initial.to X) (initial.to Y) p (𝟙 Y) := ⟨initialIsInitial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

omit [C.Quasicategory] in
private theorem exists_hasFiberSequence_of_isCofiberSequence (hC : IsStable C)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsCofiberSequence σ) {a b : C _⦋0⦌} {e : Edge a b}
    (htop : SSet.ι₀ ≫ σ = SSet.yonedaEquiv.symm e.edge) {c : C _⦋0⦌}
    (hc : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = c) : ∃ g : Edge b c, HasFiberSequence e g := by
  subst hc
  obtain ⟨f, p, g, q, h⟩ := exists_isSquareWithSides σ
  have he : e.edge = f.edge := SSet.yonedaEquiv.symm.injective (htop.symm.trans h.left.symm)
  obtain rfl : _ = a := (f.src_eq.symm.trans (congrArg _ he.symm)).trans e.src_eq
  obtain rfl : _ = b := (f.tgt_eq.symm.trans (congrArg _ he.symm)).trans e.tgt_eq
  obtain rfl : f = e := Edge.ext he.symm
  exact ⟨g, σ, _, p, q, (hC.isFiberSequence_iff_isCofiberSequence σ).2 hσ, h⟩

omit [C.Quasicategory] in
private theorem cofiberFunctor_app
    (s : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (cofiberSequences C : SSet.{u}))
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    ((SSet.functionSpaceVertexEquiv _ C).symm ((s ≫ (cofiberSequences C).ι).app (op ⦋0⦌) v)).app
      (op ⦋0⦌) (squareShapeVertex 1 1) = (cofiberFunctor s).app (op ⦋0⦌) v := by
  rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  rfl

/-- **The cofiber functor.** The arrows of a stable quasicategory have an exact functor `K` such
that `K e` is the last term of a fiber sequence that starts with `e`. -/
theorem IsStable.exists_cofiberFunctor (hC : IsStable C) :
    ∃ K : (ihom (Δ[1] : SSet.{u})).obj C ⟶ C, IsExact K ∧ ∀ {a b : C _⦋0⦌} (e : Edge a b),
      ∃ g : Edge b (K.app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ C
        (SSet.yonedaEquiv.symm e.edge))), HasFiberSequence e g := by
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨s, hs⟩ := exists_section (trivialKanFibrations_topEdge hC.1 fun f ↦ hC.hasCofiber f)
  obtain ⟨t, ht⟩ := exists_section (trivialKanFibrations_arrowsFromZero hC.1)
  have hK := isQuasicategoryLeftAdjoint_cofiberFunctor hC.1 hs (G := t ≫ (arrowsFromZero C).ι)
    (by rw [Category.assoc, ht]) fun x ↦ (mem_fullSubcategory_obj_zero _ _).1 (t.app _ x).2
  refine ⟨cofiberFunctor s, (preservesFiniteColimits_iff_isExact (hC.functorCategory _) hC).1
    fun _ _ _ hc ↦ hK.isColimitDiagram_comp _ hc, fun {a b} e ↦ ?_⟩
  let v := SSet.functionSpaceVertexEquiv _ C (SSet.yonedaEquiv.symm e.edge)
  let σ := (SSet.functionSpaceVertexEquiv _ C).symm ((s ≫ (cofiberSequences C).ι).app (op ⦋0⦌) v)
  have hσ : IsCofiberSequence σ := (mem_fullSubcategory_obj_zero _ _).1 (s.app _ v).2
  have htop : SSet.ι₀ ≫ σ = SSet.yonedaEquiv.symm e.edge := by
    apply (SSet.functionSpaceVertexEquiv _ C).injective
    have h := ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) v
    refine Eq.trans ?_ h
    rw [← SSet.functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    rfl
  exact exists_hasFiberSequence_of_isCofiberSequence hC hσ htop (cofiberFunctor_app s v)

end HigherAlgebra.Stable
