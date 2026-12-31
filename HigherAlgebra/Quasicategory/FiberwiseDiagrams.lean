module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter3.LeftFibrationCotensor
import HigherAlgebra.Quasicategory.CocartesianExponentials
import HigherToposTheory.Chapter3.CocartesianSliceExponentials

/-!
# Diagrams in the fibers of a map

Let `p : X ⟶ S` be a map of simplicial sets and let `K` be a simplicial set. The simplicial set
`fiberwiseDiagrams K p` is the fiber product of `Fun(K, X)` and `S` over `Fun(K, S)`, where `S` maps
to the constant diagrams. A map `A ⟶ fiberwiseDiagrams K p` is a map `K ⊗ A ⟶ X` whose composite
with `p` does not depend on `K` (`fiberwiseDiagrams.exists_lift`).

This simplicial set is `HigherToposTheory.leftFibrationCotensor p K`, which is defined for every map
`p`. The names `fiberwiseDiagrams K p` and `fiberwiseDiagrams.proj K p` are abbreviations for it and
for its projection to `S`. The isomorphism `HigherToposTheory.leftFibrationCotensorFibreIso`
identifies the fiber over a vertex `s` of `S` with the simplicial set of maps from `K` to the fiber
of `p` over `s`.

Let `p` be a coCartesian fibration. Then the projection `fiberwiseDiagrams.proj K p` to `S` is a
coCartesian fibration, because it is a base change of composition with `p`. Its coCartesian edges
are those with a `p`-coCartesian value at each vertex of `K`. If `F` is a transport along an edge of
`S` between fibers of `p`, then composition with `F` is a transport for the projection.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration comp_evalAtVertex evalAtVertex
  ihom_map_comp_evalAtVertex)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}}

/-- The diagrams of shape `K` in the fibers of `p`: the maps from `K` to `X` whose composite with
`p` is constant. This is a shorter name for `HigherToposTheory.leftFibrationCotensor p K`. -/
noncomputable abbrev fiberwiseDiagrams (K : SSet.{u}) (p : X ⟶ S) : SSet.{u} :=
  HigherToposTheory.leftFibrationCotensor p K

namespace fiberwiseDiagrams

section

variable (K : SSet.{u}) (p : X ⟶ S)

/-- A diagram in a fiber of `p`, as a diagram in `X`. -/
noncomputable abbrev ι : fiberwiseDiagrams K p ⟶ (ihom K).obj X :=
  pullback.fst _ _

/-- The vertex of the base over which a diagram in a fiber of `p` lies. This is a shorter name for
`HigherToposTheory.leftFibrationCotensorProjection p K`. -/
noncomputable abbrev proj : fiberwiseDiagrams K p ⟶ S :=
  HigherToposTheory.leftFibrationCotensorProjection p K

end

variable {K : SSet.{u}} {p : X ⟶ S} {A : SSet.{u}}

/-- The map `K ⊗ A ⟶ X` given by a map from `A` to the diagrams in the fibers lies over `S`. -/
theorem uncurry_comp (f : A ⟶ fiberwiseDiagrams K p) :
    uncurry (f ≫ ι K p) ≫ p = snd K A ≫ f ≫ proj K p := by
  rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
    ← curry_natural_left, uncurry_curry, whiskerLeft_snd]

/-- A map `K ⊗ A ⟶ X` whose composite with `p` does not depend on `K` gives a map from `A` to the
diagrams in the fibers. -/
theorem exists_lift (h : K ⊗ A ⟶ X) (b : A ⟶ S) (w : h ≫ p = snd K A ≫ b) :
    ∃ L : A ⟶ fiberwiseDiagrams K p, L ≫ ι K p = curry h ∧ L ≫ proj K p = b := by
  have w' : curry h ≫ (ihom K).map p = b ≫ curry (snd K S) := by
    rw [← curry_natural_right, w, ← curry_natural_left, whiskerLeft_snd]
  exact ⟨pullback.lift _ _ w', pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- The values of a diagram lie over its image in the base. -/
theorem ι_evalAtVertex_comp (k : K _⦋0⦌) : (ι K p ≫ evalAtVertex k X) ≫ p = proj K p := by
  rw [Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc, pullback.condition,
    Category.assoc, comp_evalAtVertex, uncurry_curry, lift_snd, Category.comp_id]

/-! ### CoCartesian edges -/

/-- If `p` is a coCartesian fibration, then so is the projection from the diagrams in its fibers. -/
theorem isCocartesianFibration_proj (hp : IsCocartesianFibration p) :
    IsCocartesianFibration (proj K p) :=
  HigherToposTheory.isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    (isCocartesianFibration_ihom_map hp K)

/-- An edge of the simplicial set of diagrams in the fibers of a coCartesian fibration `p` is
coCartesian if and only if its value at each vertex of `K` is `p`-coCartesian. -/
theorem isCocartesianEdge_proj_iff (hp : IsCocartesianFibration p)
    (e : (Δ[1] : SSet.{u}) ⟶ fiberwiseDiagrams K p) :
    IsCocartesianEdge (proj K p) e ↔
      ∀ k : K _⦋0⦌, IsCocartesianEdge p (e ≫ ι K p ≫ evalAtVertex k X) := by
  rw [HigherToposTheory.CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback
    (isCocartesianFibration_ihom_map hp K) (IsPullback.of_hasPullback _ _),
    isCocartesianEdge_ihom_map_iff hp]
  simp only [Category.assoc]

/-! ### Transports -/

/-- The fiber over `s` maps to the vertex `s` of the base. -/
private theorem fst_comp (q : X ⟶ S) (s : S _⦋0⦌) :
    pullback.fst q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ q = SSet.const s := by
  rw [pullback.condition, SSet.comp_const]

/-- The restrictions of an edge to its two endpoints. -/
private theorem const_comp_yonedaEquiv_symm {s t : S _⦋0⦌} (g : Edge s t) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ SSet.yonedaEquiv.symm g.edge : A ⟶ S) =
      SSet.const s ∧
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ SSet.yonedaEquiv.symm g.edge : A ⟶ S) =
      SSet.const t := by
  have h (i : Fin 2) : (SSet.const (stdSimplex.obj₀Equiv.symm i) : A ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from A ≫ SSet.const (stdSimplex.obj₀Equiv.symm i) :=
    (SSet.comp_const _ _).symm
  constructor
  · rw [h, ← stdSimplex.δ_one_eq_const, Category.assoc, g.δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  · rw [h, ← stdSimplex.δ_zero_eq_const, Category.assoc, g.δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]

@[reassoc]
private theorem whiskerLeft_ι₀_associator_inv (K A : SSet.{u}) :
    K ◁ (ι₀ : A ⟶ _) ≫ (α_ K A Δ[1]).inv = ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp [SSet.comp_const]

@[reassoc]
private theorem whiskerLeft_ι₁_associator_inv (K A : SSet.{u}) :
    K ◁ (ι₁ : A ⟶ _) ≫ (α_ K A Δ[1]).inv = ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp [SSet.comp_const]

@[reassoc]
private theorem lift_const_associator_inv {K A B : SSet.{u}} (k : K _⦋0⦌) (a : A _⦋0⦌) :
    lift (SSet.const a) (𝟙 B) ≫ lift (SSet.const k) (𝟙 _) ≫ (α_ K A B).inv =
      lift (SSet.const a ≫ lift (SSet.const k) (𝟙 _)) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  · simp

/-- If `F` is a transport along `g` for a coCartesian fibration `p`, then composition with `F` is a
transport along `g` for the diagrams in the fibers. Here the fibers are identified by isomorphisms
that are compatible with the maps to `Fun(K, X)`, for example by
`HigherToposTheory.leftFibrationCotensorFibreIso`. -/
theorem exists_isEdgeTransport_proj (hp : IsCocartesianFibration p) {s t : S _⦋0⦌} {g : Edge s t}
    {F : strictFiber p s ⟶ strictFiber p t} {H : strictFiber p s ⊗ Δ[1] ⟶ X}
    (hF : IsEdgeTransport p g F H) {e : strictFiber (proj K p) s ≅ (ihom K).obj (strictFiber p s)}
    (he : e.hom ≫ (ihom K).map (pullback.fst _ _) = pullback.fst _ _ ≫ ι K p)
    {e' : strictFiber (proj K p) t ≅ (ihom K).obj (strictFiber p t)}
    (he' : e'.hom ≫ (ihom K).map (pullback.fst _ _) = pullback.fst _ _ ≫ ι K p) :
    ∃ L, IsEdgeTransport (proj K p) g (e.hom ≫ (ihom K).map F ≫ e'.inv) L := by
  let Y := strictFiber (proj K p) s
  let h : K ⊗ (Y ⊗ Δ[1]) ⟶ X := (α_ K Y Δ[1]).inv ≫ (uncurry e.hom ▷ Δ[1]) ≫ H
  obtain ⟨L, hL, hL'⟩ := exists_lift (K := K) (p := p) h
    (snd _ _ ≫ SSet.yonedaEquiv.symm g.edge) (by
      simp only [h, Category.assoc]
      rw [hF.comp_eq, whiskerRight_snd_assoc, associator_inv_snd_assoc])
  have hf : e'.inv ≫ pullback.fst _ _ ≫ ι K p = (ihom K).map (pullback.fst _ _) := by
    rw [← he', Iso.inv_hom_id_assoc]
  refine ⟨L, pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_, hL', fun c ↦ ?_⟩
  · rw [Category.assoc, hL, ← curry_natural_left, whiskerLeft_ι₀_associator_inv_assoc,
      ι₀_comp_assoc, hF.ι₀_comp, ← uncurry_natural_right, curry_uncurry, he]
  · rw [Category.assoc, hL', ← Category.assoc, ι₀_snd, (const_comp_yonedaEquiv_symm g).1, fst_comp]
  · rw [Category.assoc, hL, ← curry_natural_left, whiskerLeft_ι₁_associator_inv_assoc,
      ι₁_comp_assoc, hF.ι₁_comp, ← Category.assoc, curry_natural_right,
      ← uncurry_natural_right, curry_uncurry]
    simp only [Category.assoc]
    rw [hf]
  · rw [Category.assoc, hL', ← Category.assoc, ι₁_snd, (const_comp_yonedaEquiv_symm g).2,
      Category.assoc, fst_comp, SSet.comp_const]
  · rw [isCocartesianEdge_proj_iff hp]
    intro k
    have hk : (lift (SSet.const c) (𝟙 _) ≫ L) ≫ ι K p ≫ evalAtVertex k X =
        lift (SSet.const ((lift (SSet.const k) (𝟙 _) ≫ uncurry e.hom).app (op ⦋0⦌) c)) (𝟙 _) ≫
          H := by
      rw [Category.assoc, reassoc_of% hL, comp_evalAtVertex, uncurry_curry]
      simp only [h]
      rw [lift_const_associator_inv_assoc, lift_whiskerRight_assoc, Category.assoc, SSet.const_comp]
    rw [hk]
    exact hF.isCocartesianEdge _

end fiberwiseDiagrams

end HigherAlgebra.Quasicategory
