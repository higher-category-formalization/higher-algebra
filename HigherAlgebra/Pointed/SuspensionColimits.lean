module

public import HigherAlgebra.Pointed.SuspensionFunctor
public import HigherToposTheory.Chapter4.FiniteColimits
import HigherAlgebra.Limits.SpanExtensions
import HigherAlgebra.Pointed.CofiberAdjunction
import HigherAlgebra.Pointed.CofiberChoices
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.FiberSequences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.ProductAdjunctions
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Suspension preserves colimits

For HA 1.4.2.15–16 the pointed source has finite colimits but need not
have loops. The top edge of a suspension section is a family of arrows
from the identity to zero. It preserves colimits pointwise. Since the
source projection splits this family, the chosen cofiber squares extend
to a cofiber functor on all arrows. This functor is a left adjoint.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsPointed IsZero IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C K : SSet.{u}} [C.Quasicategory]
  {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

omit [C.Quasicategory] in
/-- Push out along an arrow to a zero object. -/
theorem hasCofiber_of_admitsPushouts (hC : IsPointed C) (hp : AdmitsPushouts C)
    (f : (Δ[1] : SSet.{u}) ⟶ C) : HasCofiber f := by
  obtain ⟨z, hz⟩ := hC
  obtain ⟨p, he, hz'⟩ := HigherAlgebra.Limits.Span.exists_span f hz.2
  obtain ⟨c, hc⟩ := (admitsPushouts_iff_exists_isInfinityColimit C).mp hp p
  refine (hasCofiber_iff f).mpr ⟨p, _, ⟨?_, (isInfinityColimit_iff_isColimitCocone p c).mp hc⟩, he⟩
  exact hz'.symm ▸ hz

-- The second endpoint of the top edge is pointwise zero, hence homotopic
-- to a constant zero functor. The latter factors through the point by two left adjoints.
private theorem endpointColimit (hC : IsPointed C) (F : C ⟶ C)
    (hf : ∀ x, IsFinal C (F.app (op ⦋0⦌) x))
    (c : simplicialJoin K Δ[0] ⟶ C) (hc : IsColimitDiagram c) : IsColimitDiagram (c ≫ F) := by
  obtain ⟨z, hz⟩ := hC
  let G := (SSet.const z : C ⟶ C)
  have terminal (H : C ⟶ C) (h : ∀ x, IsFinal C (H.app (op ⦋0⦌) x)) :
      Nonempty (IsTerminal (HomotopyCategory.mk (functionSpaceVertexEquiv C C H))) := by
    apply SimplicialMap.IsHFinal.isTerminal_homotopyCategory
    apply (SimplicialMap.isHFinal_iff_isFinal _).mpr
    apply SliceClassification.isFinal_functor_of_pointwise
    intro x
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    exact h x
  obtain ⟨a⟩ := terminal F hf
  obtain ⟨b⟩ := terminal G (by intro x; simpa [G] using hz.2)
  have h := (areHomotopic_iff_nonempty_iso F G).mpr ⟨a.uniqueUpToIso b⟩
  apply (isColimitDiagram_iff_of_areHomotopic (h.comp_left c)).mpr
  have h₀ := (isQuasicategoryLeftAdjoint_const_of_isFinal hz.2).isColimitDiagram_comp c hc
  have h₁ := (isQuasicategoryLeftAdjoint_const_of_isInitial hz.1).isColimitDiagram_comp _ h₀
  rw [Category.assoc, SSet.comp_const] at h₁
  exact h₁

private theorem arrowsColimit (hC : IsPointed C)
    (a : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (ha : a ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C = 𝟙 C)
    (hz : ∀ x, IsFinal C ((a ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C).app (op ⦋0⦌) x))
    (c : simplicialJoin K Δ[0] ⟶ C) (hc : IsColimitDiagram c) : IsColimitDiagram (c ≫ a) := by
  have h (v : (Δ[1] : SSet.{u}) _⦋0⦌) : IsColimitDiagram ((c ≫ a) ≫ evalAtVertex v C) := by
    rw [Category.assoc]
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · change IsColimitDiagram (c ≫ a ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C)
      rw [ha, Category.comp_id]
      exact hc
    · exact endpointColimit hC _ hz c hc
  exact (isColimitDiagram_functorSimplicialSet_iff _ fun v =>
    ⟨_, (Category.assoc _ _ _).symm, h v⟩).mpr h

-- Extend the prescribed cofibers strictly along the family of top edges.
private theorem cofiberExtension (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f)
    (hs : IsSuspensionSection s) :
    let a := s ≫ (pre SSet.ι₀).app C
    ∃ t : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (cofiberSequences C : SSet.{u}),
      t ≫ topEdge C = 𝟙 _ ∧ a ≫ cofiberFunctor t = suspension s := by
  intro a
  have ha : a ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C = 𝟙 C := by
    unfold a
    rw [Category.assoc, pre_app_comp_evalAtVertex]
    exact hs.comp_evalAtVertex_zero_zero
  have : Mono a := mono_of_mono_fac ha
  let b := Subcomplex.lift s (show Subcomplex.range s ≤ cofiberSequences C from
    range_le_fullSubcategory_of_vertices _ _ fun x =>
      (isSuspensionSquare_iff.mp (hs.isSuspensionSquare x)).1)
  have hb : b ≫ (cofiberSequences C).ι = s := Subcomplex.lift_ι _ _
  have sq : CommSq b a (topEdge C) (𝟙 _) := by
    constructor
    rw [topEdge, ← Category.assoc, hb, Category.comp_id]
  have ht := trivialKanFibrations_topEdge hC h
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms] at ht
  obtain ⟨t, ht₀, ht₁⟩ := ((ht a (.infer_property _)).sq_hasLift sq).exists_lift
  refine ⟨t, ht₁, ?_⟩
  rw [cofiberFunctor, ← Category.assoc, ht₀, ← Category.assoc, hb, suspension]

/-- In a pointed quasicategory admitting cofibers, every choice of suspension
preserves all existing colimits. No limit hypothesis on `C` is required. -/
theorem IsSuspensionSection.isColimitDiagram_comp (hs : IsSuspensionSection s)
    (hC : IsPointed C) (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f)
    (c : simplicialJoin K Δ[0] ⟶ C) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ suspension s) := by
  let a := s ≫ (pre SSet.ι₀).app C
  have ev (j : Fin 2) : a ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm j) C =
      s ≫ evalAtVertex (squareShapeVertex j 0) C := by
    unfold a
    rw [Category.assoc, pre_app_comp_evalAtVertex]
    rfl
  have ha := arrowsColimit hC a ((ev 0).trans hs.comp_evalAtVertex_zero_zero)
    (by rw [ev]; exact fun x => (isSuspensionSquare_iff.mp (hs.isSuspensionSquare x)).2.1.2) c hc
  obtain ⟨t, ht, eq⟩ := cofiberExtension hC h hs
  obtain ⟨r, hr⟩ := exists_section_of_trivialKanFibrations (trivialKanFibrations_arrowsFromZero hC)
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have adj := isQuasicategoryLeftAdjoint_cofiberFunctor hC ht (G := r ≫ (arrowsFromZero C).ι)
    (by rw [Category.assoc, hr]) fun x => (mem_fullSubcategory_obj_zero _ _).mp (r.app _ x).2
  rw [← eq, ← Category.assoc]
  exact adj.isColimitDiagram_comp _ ha

/-- Suspension takes zero objects to zero objects, by the empty colimit. -/
theorem IsSuspensionSection.isZero_app (hs : IsSuspensionSection s)
    (hC : IsPointed C) (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f)
    {z : C _⦋0⦌} (hz : IsZero C z) : IsZero C ((suspension s).app (op ⦋0⦌) z) := by
  have hc := hs.isColimitDiagram_comp hC h _ ((isInitial_iff_isColimitDiagram_empty z).mp hz.1)
  rw [Category.assoc, SSet.const_comp] at hc
  exact isZero_of_isInitial hC ((isInitial_iff_isColimitDiagram_empty _).mpr hc)

end HigherAlgebra.Pointed
