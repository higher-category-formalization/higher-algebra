module

public import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern
import HigherAlgebra.Fibrations.ConstantRelativeLimits
import HigherAlgebra.SimplicialSet.CotransitiveRelations
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter4.Idempotents

/-!
# Categorical patterns with constant diagrams

We consider diagrams `K◁ ⟶ S` that are constant, with `K` weakly contractible. For an inner
fibration `f : X ⟶ S` the coCartesian sections over such a diagram are limits relative to `f` if `S`
is an ∞-category or if `f` is a coCartesian fibration.

If a pattern contains all edges and all 2-simplices, then the map of an object with a coCartesian
marking is a coCartesian fibration. So for a pattern of this kind with constant diagrams on weakly
contractible simplicial sets, the diagrams put no condition on the fibered objects.

For a general pattern with such a diagram the coCartesian sections need not be relative limits. The
example is the vertex of the simplicial set of cotransitive relations.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherAlgebra.Quasicategory
open scoped Simplicial

universe u w

namespace HigherAlgebra

variable {S : SSet.{u}}

/-- Let `f` be an inner fibration and `K` weakly contractible. If `S` is an ∞-category or `f` is a
coCartesian fibration, then the coCartesian sections over a constant diagram `K◁ ⟶ S` are limits
relative to `f`. -/
theorem cocartesianSectionsAreLimits_const {X K : SSet.{u}} (f : X ⟶ S) [InnerFibration f]
    (hK : IsWeaklyContractible K) (s : S _⦋0⦌) (h : S.Quasicategory ∨ IsCocartesianFibration f) :
    CocartesianSectionsAreLimits f (SSet.const s : simplicialLeftCone K ⟶ S) := by
  intro c hc hs
  rcases h with hS | hf
  · exact isRelativeLimitDiagram_of_comp_eq_const f hK s c hc hs
  · exact isRelativeLimitDiagram_of_comp_eq_const_of_isCocartesianFibration hf hK s c hc hs

/-- An object with a coCartesian marking for all edges and all 2-simplices of `S` is a coCartesian
fibration over `S`. -/
theorem HasCocartesianMarking.isCocartesianFibration {X : MarkedSSetOver S}
    (h : HasCocartesianMarking Set.univ Set.univ X) : IsCocartesianFibration X.hom.hom := by
  have := h.1
  refine isCocartesianFibration_of_triangles X.hom.hom (fun e ↦ h.2.1 e trivial)
    fun e σ he ↦ h.2.2.2 e ?_ σ trivial
  rw [h.marked_eq]
  exact ⟨trivial, he⟩

/-- Consider a pattern with all edges and all 2-simplices of `S`, whose diagrams are constant
diagrams on weakly contractible simplicial sets. An object is fibered for this pattern if and only
if it has a coCartesian marking. In particular the fibered objects do not depend on the diagrams. -/
theorem isPatternFibered_univ_iff {A : Type w} {K : A → SSet.{u}}
    (p : ∀ α, simplicialLeftCone (K α) ⟶ S) (hK : ∀ α, IsWeaklyContractible (K α))
    (hp : ∀ α, ∃ s : S _⦋0⦌, p α = SSet.const s) (X : MarkedSSetOver S) :
    IsPatternFibered Set.univ Set.univ p X ↔ HasCocartesianMarking Set.univ Set.univ X := by
  choose s hs using hp
  obtain rfl : p = fun α ↦ SSet.const (s α) := funext hs
  refine ⟨fun h ↦ h.1, fun h ↦ ?_⟩
  have := h.1
  exact ⟨h, fun α ↦ isClassifiedByLimitDiagram_pullback_snd_const X.hom.hom (hK α) (s α),
    fun α ↦ cocartesianSectionsAreLimits_const X.hom.hom (hK α) (s α)
      (.inr h.isCocartesianFibration)⟩

open SimplicialSet in
/-- There are a categorical pattern with one diagram, which is constant on a weakly contractible
simplicial set, and an object with a coCartesian marking for this pattern, such that not every
coCartesian section over the diagram is a relative limit. -/
theorem exists_not_cocartesianSectionsAreLimits :
    ∃ (S : SSet.{u}) (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
      (K : SSet.{u}) (p : simplicialLeftCone K ⟶ S) (X : MarkedSSetOver S),
      IsCategoricalPattern S MS T (fun _ : PUnit.{w + 1} ↦ K) (fun _ ↦ p) ∧
        IsWeaklyContractible K ∧ (∃ s : S _⦋0⦌, p = SSet.const s) ∧ markedEdgesIn MS X ∧
        HasCocartesianMarking MS T X ∧ ¬ CocartesianSectionsAreLimits X.hom.hom p := by
  let i := cotransitiveRelations.vertexInclusion.{u}
  have hi : InnerFibration i := cotransitiveRelations.innerFibration_vertexInclusion
  let v := cotransitiveRelations.vertex.{u}
  let X : MarkedSSetOver cotransitiveRelations.{u} := MarkedSSetOver.mk
    { obj := Δ[0], marked := Set.univ, const_mem := fun _ ↦ trivial } i
  have hconst (e : (Δ[1] : SSet.{u}) ⟶ Δ[0]) :
      SSet.yonedaEquiv (e ≫ i) ∈ cotransitiveRelations.{u}.degenerate 1 := by
    rw [SSet.comp_const]
    exact (isDegenerateEdge_iff_mem_degenerate _).1 ⟨v, rfl⟩
  have hloc (e : (Δ[1] : SSet.{u}) ⟶ Δ[0]) : IsLocallyCocartesianEdge i e := by
    rw [stdSimplex.isTerminalObj₀.hom_ext e (SSet.const (stdSimplex.obj₀Equiv.symm 0))]
    exact isLocallyCocartesianEdge_const i _
  refine ⟨cotransitiveRelations, {e | SSet.yonedaEquiv e ∈ cotransitiveRelations.degenerate 1},
    {σ | SSet.yonedaEquiv σ ∈ cotransitiveRelations.degenerate 2}, Δ[0], SSet.const v, X,
    ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ ↦ ⟨fun e ↦ ?_, fun σ ↦ ?_⟩⟩,
    isWeaklyContractible_stdSimplex ⦋0⦌, ⟨_, rfl⟩, fun e _ ↦ hconst e,
    ⟨hi, fun e he ↦ ?_, fun e ↦ ?_, fun e _ σ hσ w ↦ ?_⟩, fun h ↦ ?_⟩
  · change SSet.yonedaEquiv (e ≫ SSet.const v) ∈ cotransitiveRelations.degenerate 1
    rw [SSet.comp_const]
    exact (isDegenerateEdge_iff_mem_degenerate _).1 ⟨v, rfl⟩
  · change SSet.yonedaEquiv (σ ≫ SSet.const v) ∈ cotransitiveRelations.degenerate 2
    rw [SSet.comp_const]
    exact ⟨0, by lia, SimplexCategory.const _ _ 0, v, rfl⟩
  · obtain ⟨x, rfl⟩ := (isDegenerateEdge_iff_mem_degenerate e).2 he
    exact isCocartesianFibration_pullback_snd_const i x
  · exact ⟨fun _ ↦ ⟨hconst e, (isCocartesianEdgeOver_id_iff i e).2 (hloc e)⟩, fun _ ↦ trivial⟩
  · refine cotransitiveRelations.isCocartesianEdgeOver_vertexInclusion σ e w fun h12 ↦ ?_
    have hσ' : SSet.yonedaEquiv σ ∈ cotransitiveRelations.degenerate 2 := hσ
    rw [degenerate_eq_iUnion_range_σ] at hσ'
    obtain ⟨k, y, hy⟩ := Set.mem_iUnion.1 hσ'
    have hv (a b : Fin 3) : cotransitiveRelations.rel σ a b ↔
        y.down.1 (Fin.predAbove k a) (Fin.predAbove k b) :=
      iff_of_eq (congrArg (fun z : cotransitiveRelations.{u} _⦋2⦌ ↦ z.down.1 a b) hy.symm)
    fin_cases k
    · exact (hv 0 2).2 ((hv 1 2).1 h12)
    · exact absurd (y.down.2.1 _ _ ((hv 1 2).1 h12)) (by decide)
  · refine cotransitiveRelations.not_isRelativeLimitDiagram_vertexInclusion
      (stdSimplex.isTerminalObj₀.from _) (h _ (SSet.comp_const _ _) fun e ↦ ?_)
    exact .of_isLocallyCocartesianEdge (isCocartesianFibration_pullback_snd_const i v)
      (by rw [Category.assoc, SSet.comp_const, SSet.comp_const]) (hloc _)

end HigherAlgebra
