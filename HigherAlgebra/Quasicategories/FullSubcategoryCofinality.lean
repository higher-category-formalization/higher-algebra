module

public import HigherToposTheory.Chapter4.Cofinality
public import HigherAlgebra.Quasicategories.RelativeLinks
import HigherToposTheory.Chapter4.Idempotents

/-!
# Cofinal full subcategories

Let `X'` be a full subcategory of an ∞-category `X`. Suppose that for each object `x` of `X` which
is not in `X'` the category of maps from `x` to objects of `X'` is a point. Then the inclusion of
`X'` is right anodyne, so it is cofinal.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

variable {X X' : SSet.{u}}

/-- The simplicial set of maps from `x` to objects of `X'`. -/
private abbrev underLink (f : X' ⟶ X) (x : X _⦋0⦌) : SSet.{u} :=
  pullback f (simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ X))

private theorem underLink_hom_ext {f : X' ⟶ X} [Mono f] {x : X _⦋0⦌} {T : SSet.{u}}
    {a b : T ⟶ underLink f x}
    (h : (simplicialUndercategoryHomEquiv _ T (a ≫ pullback.snd _ _)).val =
      (simplicialUndercategoryHomEquiv _ T (b ≫ pullback.snd _ _)).val) : a = b := by
  have h' : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ :=
    (simplicialUndercategoryHomEquiv _ T).injective (Subtype.ext h)
  refine pullback.hom_ext ?_ h'
  rw [← cancel_mono f, Category.assoc, Category.assoc, pullback.condition, reassoc_of% h']

private theorem exists_underLink_hom {f : X' ⟶ X} {x : X _⦋0⦌} {T : SSet.{u}}
    (v : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ X) (hv : simplicialJoinInl _ _ ≫ v = SSet.const x)
    (t : T ⟶ X') (ht : t ≫ f = simplicialJoinInr _ _ ≫ v) :
    ∃ a : T ⟶ underLink f x,
      (simplicialUndercategoryHomEquiv _ T (a ≫ pullback.snd _ _)).val = v := by
  refine ⟨pullback.lift t ((simplicialUndercategoryHomEquiv _ T).symm ⟨v, hv⟩) ?_, ?_⟩
  · rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, ht]
  · rw [pullback.lift_snd, Equiv.apply_symm_apply]

/-- The maps from an object of a full subcategory to objects of the subcategory are contractible. -/
private theorem isWeaklyContractible_underLink_of_mem [X'.Quasicategory] (f : X' ⟶ X) [Mono f]
    (hf : IsFullOnVertices f) (x : X' _⦋0⦌) :
    IsWeaklyContractible (underLink f (f.app _ x)) := by
  let P := underLink f (f.app _ x)
  let E := simplicialUndercategoryHomEquiv (SSet.const (f.app _ x) : Δ[0] ⟶ X)
  let E' := simplicialUndercategoryHomEquiv (SSet.const x : Δ[0] ⟶ X')
  have hv : simplicialJoinInr _ _ ≫ (E P (pullback.snd _ _)).val = pullback.fst _ _ ≫ f := by
    rw [← simplicialUndercategoryProjection_homEquiv, pullback.condition]
  obtain ⟨s, hs⟩ := exists_lift_of_isFullOnVertices hf (E P (pullback.snd _ _)).val fun z ↦ by
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := simplicialJoin_vertex_mem_range _ _ z
    · have h₀ := congrArg (fun t ↦ t.app (op ⦋0⦌) a) (E P (pullback.snd _ _)).property
      exact ⟨x, by simpa using h₀.symm⟩
    · exact ⟨(pullback.fst _ _ : P ⟶ X').app _ b,
        (congrArg (fun t ↦ t.app (op ⦋0⦌) b) hv).symm⟩
  have hs' : simplicialJoinInl _ _ ≫ s = SSet.const x := by
    rw [← cancel_mono f, Category.assoc, hs, (E P (pullback.snd _ _)).property, SSet.const_comp]
  let U := simplicialUndercategory (SSet.const x : Δ[0] ⟶ X')
  obtain ⟨a, ha⟩ := exists_underLink_hom (f := f) (x := f.app _ x) ((E' U (𝟙 _)).val ≫ f)
    (by rw [← Category.assoc, (E' U (𝟙 _)).property, SSet.const_comp])
    (simplicialUndercategoryProjection _) (by
      rw [← Category.assoc, ← simplicialUndercategoryProjection_homEquiv, Category.id_comp])
  let b : P ⟶ U := (E' P).symm ⟨s, hs'⟩
  have hb : (E' P b).val = s := by rw [Equiv.apply_symm_apply]
  let e : U ≅ P :=
    { hom := a
      inv := b
      hom_inv_id := by
        refine (E' U).injective (Subtype.ext ?_)
        rw [← cancel_mono f, simplicialUndercategoryHomEquiv_naturality, hb, Category.assoc, hs,
          ← simplicialUndercategoryHomEquiv_naturality, ha]
      inv_hom_id := by
        refine underLink_hom_ext ?_
        rw [Category.assoc, simplicialUndercategoryHomEquiv_naturality, ha, Category.id_comp,
          ← Category.assoc, ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id, hb,
          hs] }
  exact (isWeaklyContractible_iff_of_iso e).1
    (isWeaklyContractible_simplicialUndercategory_vertex x)

/-- The inclusion of a full subcategory is right anodyne if the maps from each other object to the
subcategory form a point. -/
theorem isRightAnodyne_of_isFullOnVertices [X.Quasicategory] [X'.Quasicategory] (f : X' ⟶ X)
    [Mono f] (hf : IsFullOnVertices f)
    (H : ∀ x : X _⦋0⦌, x ∉ Set.range (f.app (op ⦋0⦌)) → ∀ T : SSet.{u},
      ∃ v : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ X,
        (simplicialJoinInl _ _ ≫ v = SSet.const x ∧
          ∃ t : T ⟶ X', t ≫ f = simplicialJoinInr _ _ ≫ v) ∧
        ∀ v' : simplicialJoin (Δ[0] : SSet.{u}) T ⟶ X, simplicialJoinInl _ _ ≫ v' = SSet.const x →
          (∃ t : T ⟶ X', t ≫ f = simplicialJoinInr _ _ ≫ v') → v' = v) :
    IsRightAnodyne f := by
  refine (isCofinal_iff_isRightAnodyne_of_mono f).1
    ((isCofinal_iff_isWeaklyContractible_pullback f).2 fun x ↦ ?_)
  by_cases hx : x ∈ Set.range (f.app (op ⦋0⦌))
  · obtain ⟨y, rfl⟩ := hx
    exact isWeaklyContractible_underLink_of_mem f hf y
  · obtain ⟨v, ⟨hv, t, ht⟩, -⟩ := H x hx (Δ[0])
    obtain ⟨a, -⟩ := exists_underLink_hom v hv t ht
    have hP (b : underLink f x ⟶ underLink f x) : b = 𝟙 _ := by
      obtain ⟨w, -, hw⟩ := H x hx (underLink f x)
      have key (c : underLink f x ⟶ underLink f x) :
          (simplicialUndercategoryHomEquiv _ _ (c ≫ pullback.snd _ _)).val = w :=
        hw _ (simplicialUndercategoryHomEquiv _ _ (c ≫ pullback.snd _ _)).property
          ⟨c ≫ pullback.fst _ _, by
            rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, Category.assoc,
              pullback.condition]⟩
      exact underLink_hom_ext ((key b).trans (key (𝟙 _)).symm)
    let e : underLink f x ≅ Δ[0] :=
      { hom := stdSimplex.isTerminalObj₀.from _
        inv := a
        hom_inv_id := hP _
        inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
    exact (isWeaklyContractible_iff_of_iso e).2 (isWeaklyContractible_stdSimplex ⦋0⦌)

end

end HigherAlgebra.Quasicategory
