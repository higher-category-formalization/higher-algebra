module

public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.InnerFibrationsJoyal
-- The map `joinTensor` from a cylinder on a join to the join of the cylinders is private.
import all HigherAlgebra.Quasicategories.CollageCylinders
-- The private theorem `eq_const_of_last` describes maps to the interval with the last value.
import all HigherAlgebra.Quasicategories.CollageExtension

/-!
# Comparison of homotopies of cones

Let `q : C ⟶ O` be an inner fibration. A homotopy of cones with a fixed cone point can be given by a
map on the product of the cone with the interval, or by a cone on the product of the diagram with
the interval. If two such families have the same end, the same restriction to the diagram and the
same image in `O`, then the cones at the start are homotopic.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

/-- The canonical map from the product of a cone with the interval to the cone on a product. -/
private theorem exists_coneCylinder (K : SSet.{u}) :
    ∃ κ : simplicialJoin K (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ simplicialJoin (K ⊗ Δ[1]) (Δ[0] : SSet.{u}),
      simplicialJoinInl K Δ[0] ▷ _ ≫ κ = simplicialJoinInl _ _ ∧
      simplicialJoinInr K Δ[0] ▷ _ ≫ κ = fst _ _ ≫ simplicialJoinInr _ _ ∧
      κ ≫ ⋆[fst K Δ[1], 𝟙 (Δ[0] : SSet.{u})] = fst _ _ ∧
      ι₀ ≫ κ = ⋆[ι₀, 𝟙 (Δ[0] : SSet.{u})] ∧ ι₁ ≫ κ = ⋆[ι₁, 𝟙 (Δ[0] : SSet.{u})] := by
  let κ := joinTensor K Δ[0] Δ[1] ≫ ⋆[𝟙 (K ⊗ Δ[1]), fst (Δ[0] : SSet.{u}) Δ[1]]
  have h₁ : simplicialJoinInl K Δ[0] ▷ _ ≫ κ = simplicialJoinInl _ _ := by
    rw [← Category.assoc, inl_joinTensor, simplicialJoinInl_naturality, Category.id_comp]
  have h₂ : simplicialJoinInr K Δ[0] ▷ _ ≫ κ = fst _ _ ≫ simplicialJoinInr _ _ := by
    rw [← Category.assoc, inr_joinTensor, simplicialJoinInr_naturality]
  refine ⟨κ, h₁, h₂, ?_, ?_, ?_⟩
  · rw [Category.assoc, simplicialJoin_map_comp_map, Category.id_comp, Category.comp_id]
    exact (exists_joinTensor K Δ[0] Δ[1]).choose_spec.1
  · refine join_hom_ext ι₀ (𝟙 _) ?_ ?_ (simplicialJoinInl_naturality _ _)
      (simplicialJoinInr_naturality _ _)
    · rw [← ι₀_comp_assoc, h₁]
    · rw [← ι₀_comp_assoc, h₂, ι₀_fst_assoc, Category.id_comp]
  · refine join_hom_ext ι₁ (𝟙 _) ?_ ?_ (simplicialJoinInl_naturality _ _)
      (simplicialJoinInr_naturality _ _)
    · rw [← ι₁_comp_assoc, h₁]
    · rw [← ι₁_comp_assoc, h₂, ι₁_fst_assoc, Category.id_comp]

/-- Two homotopies of cones with the same end, the same image in `O`, the same restriction to the
diagram and the same constant cone point have homotopic sources. -/
private theorem areHomotopic_of_cylinders {C O K : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} [InnerFibration q] {f g : simplicialJoin K (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hK : simplicialJoinInl K Δ[0] ▷ _ ≫ f = simplicialJoinInl K Δ[0] ▷ _ ≫ g) {x : C _⦋0⦌}
    (hf : simplicialJoinInr K Δ[0] ▷ _ ≫ f = SSet.const x)
    (hg : simplicialJoinInr K Δ[0] ▷ _ ≫ g = SSet.const x) (h₁ : ι₁ ≫ f = ι₁ ≫ g)
    (hq : f ≫ q = g ≫ q) : AreHomotopic (ι₀ ≫ f) (ι₀ ≫ g) := by
  refine Fibrations.areHomotopic_of_cartesian_homotopies (p := q)
    (Subcomplex.range (simplicialJoinInl K Δ[0]) ⊔ Subcomplex.range (simplicialJoinInr K Δ[0]))
    (fun v ↦ ?_) f g ?_ h₁ hq fun n σ hσ ↦ ?_
  · obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := simplicialJoin_vertex_mem_range _ _ v
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨a, rfl⟩
  · have := mono_joinInl K (Δ[0] : SSet.{u})
    have := mono_joinInr K (Δ[0] : SSet.{u})
    refine Fibrations.homotopy_sup_ext ?_ ?_
    · rw [← cancel_epi (Subcomplex.toRange (simplicialJoinInl K Δ[0]) ▷ _)]
      exact hK
    · rw [← cancel_epi (Subcomplex.toRange (simplicialJoinInr K Δ[0]) ▷ _)]
      exact hf.trans hg.symm
  · obtain ⟨a, ha⟩ | ⟨a, ha⟩ := simplicialJoin_vertex_mem_range _ _
      (σ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))))
    · obtain ⟨b, hb⟩ := exists_of_color_zero σ (eq_const_of_last _ (by
        refine (congrArg ((joinColor K Δ[0]).app (op ⦋0⦌)) ha.symm).trans ?_
        have h := congrArg (fun t ↦ t.app (op ⦋0⦌) a) (inl_color K (Δ[0] : SSet.{u}))
        exact h.trans (by simp)))
      refine (hσ (Or.inl ⟨SSet.yonedaEquiv b, ?_⟩)).elim
      rw [← hb, SSet.yonedaEquiv_comp]
    · rw [← ha, ← SSet.const_comp, ← CartesianMonoidalCategory.lift_whiskerRight_assoc, hf,
        SSet.comp_const]
      exact isPCartesianEdge_const q _

/-- Let `f` be a homotopy of cones and let `G` be a cone on the product of the diagram with the
interval. If they have the same end, the same restriction to the diagram, the same constant cone
point and the same image in `O`, then they have homotopic sources. -/
theorem areHomotopic_of_cone_family {C O K : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {q : C ⟶ O} [InnerFibration q] {f : simplicialJoin K (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {G : simplicialJoin (K ⊗ (Δ[1] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C}
    (hK : simplicialJoinInl K Δ[0] ▷ _ ≫ f = simplicialJoinInl _ _ ≫ G) {x : C _⦋0⦌}
    (hf : simplicialJoinInr K Δ[0] ▷ _ ≫ f = SSet.const x)
    (hG : simplicialJoinInr _ _ ≫ G = SSet.const x)
    (h₁ : ι₁ ≫ f = ⋆[ι₁, 𝟙 (Δ[0] : SSet.{u})] ≫ G) {e : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ O}
    (hfq : f ≫ q = fst _ _ ≫ e) (hGq : G ≫ q = ⋆[fst K Δ[1], 𝟙 (Δ[0] : SSet.{u})] ≫ e) :
    AreHomotopic (ι₀ ≫ f) (⋆[ι₀, 𝟙 (Δ[0] : SSet.{u})] ≫ G) := by
  obtain ⟨κ, hκ₁, hκ₂, hκ, hκ₀, hκ₁'⟩ := exists_coneCylinder K
  rw [← hκ₀, Category.assoc]
  refine areHomotopic_of_cylinders (q := q) (x := x) ?_ hf ?_ ?_ ?_
  · rw [hK, reassoc_of% hκ₁]
  · rw [reassoc_of% hκ₂, hG, SSet.comp_const]
  · rw [h₁, reassoc_of% hκ₁']
  · rw [hfq, Category.assoc, hGq, reassoc_of% hκ]

end HigherAlgebra.Quasicategory
