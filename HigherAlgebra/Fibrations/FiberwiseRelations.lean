module

public import HigherAlgebra.Limits.FreeCocompletionRelations
public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherAlgebra.Quasicategory.FiberwiseRightAdjoints
import HigherAlgebra.Fibrations.FiberMaps
import HigherAlgebra.Fibrations.FiberwiseSubcategories
import HigherAlgebra.Localization.FiberwiseReflection
import HigherAlgebra.Quasicategory.TransportNaturality

/-!
# Fiberwise free cocompletions with relations

Let `p : X ⟶ S` be a coCartesian fibration whose fibers embed into the fibers of a second
coCartesian fibration by Yoneda embeddings. We adjoin colimits to the fibers of `p`, subject to
relations that are stable under transport.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Limits HigherAlgebra.Localization HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

noncomputable section

/-- Let `y` be a functor over `S` from a coCartesian fibration `p` to a coCartesian fibration `q`
that preserves coCartesian edges. Suppose that `y` is equivalent to a Yoneda embedding on each fiber
and that the transport functors of `q` preserve small colimits. Let `R s` be a small collection of
diagrams in each fiber of `p`, with shapes in a class `𝒦` of small shapes, and suppose that the
composition with transport functors preserves the functors that carry these diagrams to colimit
diagrams. Then there is a coCartesian fibration over `S` whose fibers are the free cocompletions
of the fibers of `p` with the relations `R s`. -/
theorem exists_fiberwise_isFreeCocompletion {X E S : SSet.{u + 1}} [S.Quasicategory] {p : X ⟶ S}
    (hp : IsCocartesianFibration p) {q : E ⟶ S} (hq : IsCocartesianFibration q) {y : X ⟶ E}
    (hy : y ≫ q = p)
    (hyc : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ y))
    (hyon : ∀ s, ∃ A : SSet.{u}, A.Quasicategory ∧
      AreEquivalentFunctors (mapOnFibers hy s) (printedYonedaEmbedding A))
    (hF : ∀ ⦃s t : S _⦋0⦌⦄ (g : Edge s t) ⦃F : strictFiber q s ⟶ strictFiber q t⦄
      ⦃H : strictFiber q s ⊗ Δ[1] ⟶ E⦄, IsEdgeTransport q g F H →
        PreservesColimitsIndexedBy smallShapes.{u, u + 1} F)
    {𝒦 : ObjectProperty SSet.{u + 1}} (h𝒦 : 𝒦 ≤ smallShapes.{u, u + 1})
    (R : ∀ s, DiagramCollection (strictFiber p s)) [∀ s, Small.{u} (R s)]
    (hR : ∀ s, ∀ x ∈ R s, 𝒦 x.1)
    (hT : ∀ ⦃s t : S _⦋0⦌⦄ (g : Edge s t) ⦃T : strictFiber p s ⟶ strictFiber p t⦄
      ⦃H : strictFiber p s ⊗ Δ[1] ⟶ X⦄, IsEdgeTransport p g T H →
        ∀ (D : SSet.{u + 1}) [D.Quasicategory] (G : strictFiber p t ⟶ D),
          CarriesToColimits (R t) G → CarriesToColimits (R s) (T ≫ G)) :
    ∃ (E' : SSet.{u + 1}) (q' : E' ⟶ S) (y' : X ⟶ E') (hy' : y' ≫ q' = p),
      IsCocartesianFibration q' ∧
      (∀ e : (Δ[1] : SSet.{u + 1}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q' (e ≫ y')) ∧
      (∀ s, IsFreeCocompletion 𝒦 (R s) (mapOnFibers hy' s)) ∧
      (∀ s, IsLocallySmallQuasicategory.{u} (strictFiber q' s)) ∧
      ∀ ⦃s t : S _⦋0⦌⦄ (g : Edge s t) ⦃F : strictFiber q' s ⟶ strictFiber q' t⦄
        ⦃H : strictFiber q' s ⊗ Δ[1] ⟶ E'⦄, IsEdgeTransport q' g F H →
          PreservesColimitsIndexedBy 𝒦 F := by
  have := quasicategory_fiber hp
  have := quasicategory_fiber hq
  choose A hA hyon using hyon
  choose P hP L hL hadm hcar hinv hfree using fun s ↦
    exists_reflection_of_relations (hyon s) (R s) fun x hx ↦ h𝒦 _ (hR s x hx)
  have hLq (s) := fullSubcategory_quasicategory (P s)
  have hPT : PreservesLocalEdges q P := fun s t g F H hF' f hf ↦ by
    obtain ⟨T, K, hT'⟩ := exists_isEdgeTransport hp g
    refine (isEquivalenceEdge_comp_leftAdjoint_iff (hL t) _).1 ?_
    rw [Category.assoc]
    refine hinv s _ (F ≫ L t) (hadm t) ((hF g hF').comp fun C _ c ↦ (hL t).isColimitDiagram_comp c)
      (.of_areHomotopic ?_ (hT g hT' _ _ (hcar t))) f
        ((isEquivalenceEdge_comp_leftAdjoint_iff (hL s) _).2 hf)
    simpa using (hT'.areHomotopic_comp_baseChangeMap hq hy hyc hF').comp_right (L t)
  obtain ⟨hq', Q, hQ, hQc, hQL⟩ := exists_fiberwise_reflector hq hL hPT
  have : InnerFibration ((fiberwiseSubcategory q P).ι ≫ q) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq').1
  have := quasicategory_strictFiber (p := (fiberwiseSubcategory q P).ι ≫ q)
  have hyQ : (y ≫ Q) ≫ (fiberwiseSubcategory q P).ι ≫ q = p := by rw [Category.assoc, hQ, hy]
  have hE (s) := admitsSmallColimits_of_areEquivalentFunctors (hyon s)
  obtain ⟨E', q', y', hy', hq'', hyc', hi, hF'⟩ := exists_fiberwise_colimitClosure hq' hp hyQ
    (fun e he ↦ by rw [← Category.assoc]; exact hQc _ (hyc e he)) (𝒦 := 𝒦)
    (fun s K hK ↦ (hadm s).of_categoricalEquivalences
      (categoricalEquivalences.of_isIso (fiberwiseSubcategoryFiberIso s).inv) (h𝒦 K hK))
    fun s t g F H h K hK ↦ preservesColimits_transport_of_reflector.{u} hq hL hq' hQ hQc hQL hE hF h
      (h𝒦 K hK)
  have hfree' (s) : IsFreeCocompletion 𝒦 (R s) (mapOnFibers hy' s) := by
    obtain ⟨i, hi⟩ := hi s
    have hR' : mapDiagrams (𝟙 _) (R s) = R s := by simp [mapDiagrams]
    have h := isFreeCocompletion_toColimitClosure_of_areHomotopic
      (b := (fiberwiseSubcategoryFiberIso s).hom) (j := mapOnFibers hyQ s)
      (j' := mapOnFibers hy s ≫ L s) (hR s) (categoricalEquivalences.id_mem _)
      (categoricalEquivalences.of_isIso _) (by
        rw [← mapOnFibers_comp hy hQ hyQ]
        simpa using (hQL s).comp_left (mapOnFibers hy s)) (hR'.symm ▸ (hfree s 𝒦 h𝒦 (hR s)).1)
    have : (strictFiber q' s).Quasicategory :=
      have := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq'').1
      quasicategory_strictFiber s
    have := h.quasicategory
    have h' := h.comp_categoricalEquivalences (categoricalEquivalences.of_isIso i.inv)
    rwa [← hi, Category.assoc, i.hom_inv_id, Category.comp_id] at h'
  refine ⟨E', q', y', hy', hq'', hyc', hfree', fun s ↦ ?_, hF'⟩
  have := (hfree' s).quasicategory
  have := (hfree s 𝒦 h𝒦 (hR s)).1.quasicategory
  obtain ⟨e, -, he, -⟩ := (hfree s 𝒦 h𝒦 (hR s)).1.exists_comparison (hfree' s)
  exact (hfree s 𝒦 h𝒦 (hR s)).2.of_categoricalEquivalences he

end

end HigherAlgebra.Fibrations
