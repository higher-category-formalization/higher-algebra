module

public import HASpec.Ch03.S02.S02.I001
-- Use the family extension and uniqueness arguments of 3.2.2.9 with a prescribed boundary.
import all HABook.Ch03.S02.S02.I009
import HigherAlgebra.Limits.ProductDiagrams
import HigherAlgebra.Operad.AlgebraLimits.ConePoint
import HigherAlgebra.Operad.AlgebraLimits.VertexExtension
import HigherAlgebra.Operad.RelativeAlgebras
import HigherAlgebra.Quasicategory.RelativeLimitRestriction
import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams

/-!
# Relative limits of algebras

We follow the two cone comparisons on pp. 363–364 of Higher Algebra. The
family extension in Lemma 3.2.2.9 works for every simplicial set, so the
initial quasicategory replacement in the proof of existence is unnecessary.
All relative limits here are taken in the total categories.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.Limits (transpose transpose_bijective transpose_evalAtVertex comp_transpose
  functionSpaceVertexEquiv_symm_transpose_app)
open HigherToposTheory (evalAtVertex simplicialLeftCone simplicialLeftConeDiagram
  simplicialLeftConeVertex leftConeBaseVertex simplicialJoin_vertex_mem_range overMappingSpace
  overMappingSpaceVertexEquiv)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HABook

section

variable {O C D K : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
  {s : D ⟶ FinitePointed.nerve.{u}} {p : C ⟶ D}

private theorem transpose_post (F : K ⊗ O ⟶ C) (p : C ⟶ D) :
    transpose (F ≫ p) = transpose F ≫ (ihom O).map p := by
  rw [transpose, transpose, ← curry_natural_right, Category.assoc]

private theorem isOperadMap_at {f : K ⟶ (mapsOverSubcomplex r s (IsOperadMap r s) : SSet.{u})}
    {F : K ⊗ O ⟶ D}
    (e : transpose F = f ≫ mapsOverInclusion r s (IsOperadMap r s)) (k : K _⦋0⦌) :
    IsOperadMap r s (sliceRight F k) := by
  rw [← functionSpaceVertexEquiv_symm_transpose_app, e]
  exact prop_of_mapsOverSubcomplex (f.app _ k)

private theorem evaluation_eq {F : K ⊗ O ⟶ D} {f : K ⟶ (mapsOverSubcomplex r s (IsOperadMap r s) : SSet.{u})}
    (e : transpose F = f ≫ mapsOverInclusion r s (IsOperadMap r s))
    (x : O _⦋0⦌) :
    sliceLeft F x = f ≫ mapsOverInclusion r s (IsOperadMap r s) ≫
      evalAtVertex x D := by
  rw [← transpose_evalAtVertex, e, Category.assoc]

variable [O.Quasicategory] [C.Quasicategory] [D.Quasicategory]

/-- Extend the family of algebras over the prescribed base cone, with a
relative limit at every vertex of the indexing operad. -/
private theorem exists_pointwise_extension (hp : IsOperadFibration (p ≫ s) s p) (hr : IsInfinityOperad r)
    (hc : IsInfinityOperad (p ≫ s)) (hd : IsInfinityOperad s)
    {q : (mapsOverSubcomplex r (p ≫ s) (IsOperadMap r (p ≫ s)) : SSet.{u}) ⟶
      (mapsOverSubcomplex r s (IsOperadMap r s) : SSet.{u})}
    (hq : q ≫ mapsOverInclusion r s (IsOperadMap r s) =
      mapsOverInclusion r (p ≫ s) (IsOperadMap r (p ≫ s)) ≫ (ihom O).map p)
    (f : K ⟶ (mapsOverSubcomplex r (p ≫ s) (IsOperadMap r (p ≫ s)) : SSet.{u}))
    (g : simplicialLeftCone K ⟶ (mapsOverSubcomplex r s (IsOperadMap r s) : SSet.{u}))
    (h : simplicialLeftConeDiagram.app K ≫ g = f ≫ q)
    (hu : ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      ∃ c : simplicialLeftCone K ⟶ C,
        simplicialLeftConeDiagram.app K ≫ c =
          f ≫ mapsOverInclusion r (p ≫ s) (IsOperadMap r (p ≫ s)) ≫ evalAtVertex x C ∧
        c ≫ p = g ≫ mapsOverInclusion r s (IsOperadMap r s) ≫ evalAtVertex x D ∧
        IsRelativeLimitDiagram p c) :
    ∃ a : simplicialLeftCone K ⟶ (mapsOverSubcomplex r (p ≫ s) (IsOperadMap r (p ≫ s)) : SSet.{u}),
      simplicialLeftConeDiagram.app K ≫ a = f ∧ a ≫ q = g ∧
        ∀ x, IsRelativeLimitDiagram p
          (a ≫ mapsOverInclusion r (p ≫ s) (IsOperadMap r (p ≫ s)) ≫ evalAtVertex x C) := by
  let i := simplicialLeftConeDiagram.app K
  let j := mapsOverInclusion r (p ≫ s) (IsOperadMap r (p ≫ s))
  let k := mapsOverInclusion r s (IsOperadMap r s)
  obtain ⟨F, eF⟩ := transpose_bijective.2 (f ≫ j)
  obtain ⟨G, eG⟩ := transpose_bijective.2 (g ≫ k)
  have w : F ≫ p = i ▷ O ≫ G := by
    apply transpose_bijective.1
    rw [transpose_post, ← comp_transpose, eF, eG, ← Category.assoc i, show i ≫ g = f ≫ q from h,
      Category.assoc, Category.assoc]
    exact congrArg (f ≫ ·) hq.symm
  have unary (x : O _⦋0⦌) (hx : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1)) :
      ∃ c : simplicialLeftCone K ⟶ C, i ≫ c = sliceLeft F x ∧ c ≫ p = sliceLeft G x ∧
        IsRelativeLimitDiagram p c := by
    rw [evaluation_eq eF, evaluation_eq eG]
    exact hu x hx
  let : InnerFibration p := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hp.2
  -- Extend along each inert decomposition before extending over all of O.
  have all := hp.exists_isRelativeLimitDiagram_of_unary hr hc hd
    (by
      intro E K A j _
      exact extendLimits p j)
    F G (isOperadMap_at eF) (isOperadMap_at eG) w unary
  obtain ⟨H, ⟨hF, hG⟩, hlim⟩ :=
    (relativeLimitsInFunctorCategories C D p hp.2 O K F G w all).1
  have eb : i ≫ transpose H = f ≫ j := by rw [comp_transpose, hF, eF]
  have ep : transpose H ≫ (ihom O).map p = g ≫ k := by rw [← transpose_post, hG, eG]
  have base (v : K _⦋0⦌) : IsOperadMap r (p ≫ s) (sliceRight H (leftConeBaseVertex v)) := by
    rw [← functionSpaceVertexEquiv_symm_transpose_app]
    change IsOperadMap _ _ ((functionSpaceVertexEquiv O C).symm ((i ≫ transpose H).app _ v))
    rw [eb]
    exact prop_of_mapsOverSubcomplex (f.app _ v)
  have projected (v) : IsOperadMap r s (sliceRight H v ≫ p) := by
    rw [sliceRight, Category.assoc, hG]
    exact isOperadMap_at eG v
  -- At the cone point the same product of cones is read in the other order.
  have apex := hp.isOperadMap_of_pointwise hr hc hd H base projected hlim
  have over : transpose H ≫ (ihom O).map (p ≫ s) =
      stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint r := by
    rw [Functor.map_comp, ← Category.assoc, ep, Category.assoc]
    unfold k
    rw [mapsOverInclusion_comp_map, ← Category.assoc]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have maps (v : (simplicialLeftCone K) _⦋0⦌) : IsOperadMap r (p ≫ s)
      ((functionSpaceVertexEquiv O C).symm ((transpose H).app (op ⦋0⦌) v)) := by
    rw [functionSpaceVertexEquiv_symm_transpose_app]
    rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u}) K v with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · have eq : x = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      subst x
      rw [HigherToposTheory.simplicialLeftConeVertex_eq] at apex
      exact apex
    · exact base x
  obtain ⟨a, ea⟩ := exists_comp_mapsOverInclusion (transpose H) over maps
  refine ⟨a, ?_, ?_, fun x ↦ ?_⟩
  · rw [← cancel_mono j, Category.assoc, show a ≫ j = transpose H from ea]
    exact eb
  · rw [← cancel_mono k, Category.assoc, show q ≫ k = j ≫ (ihom O).map p from hq,
      ← Category.assoc, show a ≫ j = transpose H from ea]
    exact ep
  · rw [← evaluation_eq ea.symm]
    exact hlim x

end

/-- Higher Algebra, Proposition 3.2.2.1. The limit of a diagram of algebras
relative to a fibration of operads is created by evaluation at the colors. -/
public theorem algebraRelativeLimits : HASpec.algebraRelativeLimits.{u} := by
  unfold HASpec.algebraRelativeLimits
  intro inert ρ isInfinityOperad inertEdge isOperadMap isOperadFibration Fun map Alg one
    O C D _ _ _ r sC s p (hr : IsInfinityOperad r) (hc : IsInfinityOperad sC)
    (hd : IsInfinityOperad s) (hp : IsOperadFibration sC s p)
  have e := hp.1.1
  subst sC
  intro evC evD
  let j := mapsOverInclusion r (p ≫ s) (IsOperadMap r (p ≫ s))
  let k := mapsOverInclusion r s (IsOperadMap r s)
  obtain ⟨q, hq⟩ := exists_comp_mapsOverInclusion_eq_comp_map p s
    (Q := IsOperadMap r (p ≫ s)) (Q' := IsOperadMap r s) r fun _ hF ↦ hF.comp hp.1
  have : ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk r) (Over.mk (p ≫ s))).HomotopyCategory ↦
        IsOperadMap r (p ≫ s) (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left :=
    isClosedUnderIsomorphisms_operadMapProperty
  let : InnerFibration q := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration
    (isCategoricalFibration_mapsOverSubcomplex hp.2 hq)
  let : InnerFibration p := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hp.2
  let : (mapsOverSubcomplex r (p ≫ s) (IsOperadMap r (p ≫ s)) : SSet.{u}).Quasicategory :=
    quasicategory_algebraSubcomplex _ _
  have eC (x : O _⦋0⦌) : j ≫ evalAtVertex x C = evC x :=
    Category.assoc (mapsOverSubcomplex r (p ≫ s) (IsOperadMap r (p ≫ s))).ι _ _
  have eD (x : O _⦋0⦌) : k ≫ evalAtVertex x D = evD x :=
    Category.assoc (mapsOverSubcomplex r s (IsOperadMap r s)).ι _ _
  refine ⟨q, ?_, ?_⟩
  · exact hq.trans (Category.assoc (mapsOverSubcomplex r (p ≫ s) (IsOperadMap r (p ≫ s))).ι _ _)
  intro K f g h hu
  have initial (x : O _⦋0⦌) (hx : r.app (op ⦋0⦌) x = one) :
      ∃ c : simplicialLeftCone K ⟶ C,
        simplicialLeftConeDiagram.app K ≫ c = f ≫ j ≫ evalAtVertex x C ∧
        c ≫ p = g ≫ k ≫ evalAtVertex x D ∧ IsRelativeLimitDiagram p c := by
    erw [eC, eD]
    exact hu x hx
  obtain ⟨a, ha, hag, hpoint⟩ := exists_pointwise_extension hp hr hc hd hq f g h initial
  have limit := isRelativeLimitDiagram_mapsOver_of_pointwise hq a hpoint
  refine ⟨⟨a, ha, hag, limit⟩, ?_⟩
  intro c hc₀ hcg
  constructor
  · -- Compare to the constructed extension by uniqueness of relative limits.
    intro hl x _
    have hom := relativeLimits_areHomotopic q limit hl (ha.trans hc₀.symm) (hag.trans hcg.symm)
    have hx := relativeLimit_of_homotopic p (hpoint x) (hom.comp_right (j ≫ evalAtVertex x C))
    erw [eC] at hx
    exact hx
  · -- Evaluation at the colors suffices by the inert projection criterion.
    intro h₁
    obtain ⟨F, eF⟩ := transpose_bijective.2 (c ≫ j)
    apply isRelativeLimitDiagram_mapsOver_of_pointwise hq
    intro x
    erw [← evaluation_eq eF]
    refine hp.isRelativeLimitDiagram_of_unary hr hc hd F (isOperadMap_at eF) ?_ x
    intro y hy
    erw [evaluation_eq eF]
    erw [eC]
    exact h₁ y hy

end HABook
