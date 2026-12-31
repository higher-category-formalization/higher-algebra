module

public import HigherAlgebra.MarkedSimplicialSet.ConstantObject
public import HigherAlgebra.MarkedSimplicialSet.MappingSpaceInclusion

/-!
# Restriction of maps to a fiber

Let `T` be a set of edges of `S`, let `s` be a vertex of `S`, and let `A` and `Y` be objects of
`MarkedOver T` whose mapping space is a Kan complex. Let `g : W ⟶ A` be a map whose image lies over
`s`. Restriction along `g` is a map from the mapping space of `A` and `Y` to the largest Kan complex
in the simplicial set of maps from `W` to the fiber of `Y` over `s`
(`MarkedOver.exists_fiberRestriction`).

Suppose that `A` is `W` with the constant map to `s` and with only the degenerate edges marked, and
that all invertible edges of the fiber are marked in `Y`. Then the restriction map is an isomorphism
(`MarkedOver.isIso_fiberRestriction`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.SimplicialCategory MonoidalCategory
open MonoidalClosed Opposite SSet
open HigherToposTheory (MarkedSSet evalAtVertex)
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)} {s : S _⦋0⦌}

/-- The largest Kan complex in the simplicial set of maps from `W` to the fiber of `Y` over `s`,
with its map to the simplicial set of maps from `W` to `Y`. -/
@[expose]
noncomputable def coreInclusion (s : S _⦋0⦌) (W : SSet.{u}) (Y : MarkedOver T) :
    (equivalenceCore ((ihom W).obj (fiberObj s Y).obj) : SSet.{u}) ⟶
      (ihom W).obj Y.obj.left.obj :=
  (equivalenceCore ((ihom W).obj (fiberObj s Y).obj)).ι ≫ (ihom W).map (fiberι s Y)

instance mono_coreInclusion (W : SSet.{u}) (Y : MarkedOver T) : Mono (coreInclusion s W Y) :=
  mono_comp _ _

/-- **Restriction to a fiber.** Let `g : W ⟶ A` be a map whose image lies over `s`. If the mapping
space of `A` and `Y` is a Kan complex, restriction along `g` sends it to the largest Kan complex in
the simplicial set of maps from `W` to the fiber of `Y`. -/
theorem exists_fiberRestriction {A : MarkedOver T} {W : SSet.{u}} (g : W ⟶ A.obj.left.obj)
    (hg : g ≫ A.obj.hom.hom = SSet.const s) (Y : MarkedOver T) [(A ⟶[SSet.{u}] Y).KanComplex] :
    ∃ κ : (A ⟶[SSet.{u}] Y) ⟶ (equivalenceCore ((ihom W).obj (fiberObj s Y).obj) : SSet.{u}),
      κ ≫ coreInclusion s W Y = homInclusion A Y ≫ (pre g).app Y.obj.left.obj := by
  have h : uncurry (homInclusion A Y) ≫ Y.obj.hom.hom = fst _ _ ≫ A.obj.hom.hom := by
    simpa only [Category.id_comp] using uncurry_comp_homInclusion_comp (𝟙 (A ⟶[SSet.{u}] Y))
  have hw : uncurry (homInclusion A Y ≫ (pre g).app _) ≫ Y.obj.hom.hom = SSet.const s := by
    rw [uncurry_pre_app, Category.assoc, h, whiskerRight_fst_assoc, hg, SSet.comp_const]
  let l := curry (fiberLift Y _ hw)
  have hl : l ≫ (ihom W).map (fiberι s Y) = homInclusion A Y ≫ (pre g).app _ := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, fiberLift_comp_fiberι]
  exact ⟨(equivalenceCoreLiftEquiv _ _).symm l, (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (ihom W).map (fiberι s Y))
      ((equivalenceCoreLiftEquiv _ _).apply_symm_apply l)).trans hl)⟩

/-- Let `A` be a simplicial set `W` with the constant map to `s` and with only the degenerate edges
marked. If the invertible edges of the fiber of `Y` are marked in `Y`, then the restriction map is
an isomorphism from the mapping space of `A` and `Y` to the largest Kan complex in the simplicial
set of maps from `W` to the fiber of `Y`. -/
theorem isIso_fiberRestriction (hs : SSet.const s ∈ T) {W : SSet.{u}} {Y : MarkedOver T}
    (hY : ∀ t : (Δ[1] : SSet.{u}) ⟶ (fiberObj s Y).obj,
      Nonempty (Edge.mk' (SSet.yonedaEquiv t)).InvStruct → t ∈ (fiberObj s Y).marked)
    {κ : ((const hs).obj (MarkedSSet.flat.obj W) ⟶[SSet.{u}] Y) ⟶
      (equivalenceCore ((ihom W).obj (fiberObj s Y).obj) : SSet.{u})}
    (hκ : κ ≫ coreInclusion s W Y = homInclusion ((const hs).obj (MarkedSSet.flat.obj W)) Y) :
    IsIso κ := by
  have : Mono κ := by
    have : Mono (κ ≫ coreInclusion s W Y) := hκ ▸ inferInstance
    exact mono_of_mono κ (coreInclusion s W Y)
  let c := (equivalenceCore ((ihom W).obj (fiberObj s Y).obj)).ι
  obtain ⟨g, hg⟩ := (exists_uncurry_comp_homInclusion_iff
    (X := (const hs).obj (MarkedSSet.flat.obj W)) (Y := Y) (uncurry c ≫ fiberι s Y)).2 ⟨by
      refine (Category.assoc _ _ _).trans ((congrArg (uncurry c ≫ ·) (fiberι_comp s Y)).trans ?_)
      exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm, by
      rintro _ ⟨x, rfl⟩ f
      have h : lift (SSet.const x) f ≫ uncurry c = f ≫ c ≫ evalAtVertex x _ := by
        rw [HigherToposTheory.comp_evalAtVertex, ← Category.assoc, comp_lift, SSet.comp_const,
          Category.comp_id]
      rw [← Category.assoc, h]
      apply hY
      have h' := edge_mem_equivalenceCore_iff.1 (SSet.yonedaEquiv f).2
      exact h'.map fun J ↦ (J.map (evalAtVertex x _)).ofEq rfl⟩
  have h : g ≫ κ = 𝟙 _ := by
    rw [← cancel_mono (coreInclusion s W Y), Category.assoc, hκ, Category.id_comp]
    apply uncurry_injective
    exact hg.trans (uncurry_natural_right _ _).symm
  exact ⟨g, by rw [← cancel_mono κ, Category.assoc, h, Category.comp_id, Category.id_comp], h⟩

end HigherAlgebra.MarkedOver
