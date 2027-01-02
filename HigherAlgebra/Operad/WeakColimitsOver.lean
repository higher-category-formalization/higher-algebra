module

public import HigherAlgebra.FinitePointed.Active
public import HigherAlgebra.FinitePointed.InverseImageMaps
public import HigherAlgebra.Monoidal.RelativeTensorFunctor.TensorDiagrams
public import HigherAlgebra.Operad.ActiveJoins
public import HigherAlgebra.RelativeSlices.ColimitsOver
import HigherAlgebra.Monoidal.RelativeTensorFunctor.ConcatenationColimits
import HigherAlgebra.Monoidal.RelativeTensorFunctor.WeakColimitComparison

/-!
# Weak operadic colimits over a cone

Let `c` be a weak operadic colimit cone in the active part of an ∞-category `C` over `O`, and let
`e` be an extension of its image by one more object of `O`. If the last edge of `e` is active and
ends at an object over `⟨1⟩`, then `c` is a colimit over `e`.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory HigherAlgebra.RelativeSlices HigherAlgebra.Operad
open HigherAlgebra.Operad.StrictConcatenation HigherAlgebra.Quasicategory
open HigherAlgebra.Monoidal.RelativeTensorFunctor HigherAlgebra.FinitePointed
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Operad

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {C O K : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

/-- The cone `e` lies in the active part. -/
private theorem exists_active_extension
    (c : simplicialJoin K Δ[0] ⟶ (activeSubcomplex r : SSet.{u}))
    (e : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ O)
    (he : simplicialJoinInl _ _ ≫ e = c ≫ (activeSubcomplex r).ι)
    (ha : IsActiveEdge (coneEdge (simplicialJoinInr K Δ[0]) ≫ e ≫ r)) :
    ∃ e' : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶
      (activeSubcomplex r : SSet.{u}), e' ≫ (activeSubcomplex r).ι = e := by
  suffices h : ∀ x, IsActiveEdge (coneEdge x ≫ e ≫ r) by
    obtain ⟨e', he'⟩ := exists_lift_actSub e (isActiveEdge_of_coneEdge (e ≫ r) h)
    exact ⟨e' ≫ (activeSubcomplexIso r).inv,
      by rw [Category.assoc, activeSubcomplexIso_inv_ι, he']⟩
  intro x
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective x
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := simplicialJoin_vertex_mem_range _ _ x
  · have h := (isActiveEdge_cone (e ≫ r) (coneEdge (SSet.yonedaEquiv.symm x))).2
    rw [coneEdge_source, coneEdge_target, SSet.yonedaEquiv_symm_comp] at h
    refine h ?_ ha
    have h' := isActiveEdge_actSub
      (coneEdge (SSet.yonedaEquiv.symm x) ≫ c ≫ (activeSubcomplexIso r).hom)
    simpa only [Category.assoc, reassoc_of% he, activeSubcomplexIso_hom_ι_assoc] using h'
  · rwa [← SSet.yonedaEquiv_symm_comp,
      stdSimplex.isTerminalObj₀.hom_ext (SSet.yonedaEquiv.symm y) (𝟙 _), Category.id_comp]

/-- A weak operadic colimit cone is a colimit over each extension of its image whose last edge is
active and ends over `⟨1⟩`. -/
theorem isColimitOverCone_of_isWeakOperadicColimit
    {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})}
    (hc : isWeakOperadicColimit r q c)
    (e : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ O)
    (ha : IsActiveEdge (coneEdge (simplicialJoinInr K Δ[0]) ≫ e ≫ r))
    (h₁ : simplicialJoinInr _ _ ≫ e ≫ r = SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))) :
    IsColimitOverCone q (c ≫ (activeSubcomplex (q ≫ r)).ι) e := by
  intro n a b ha' hb' hab'
  have he₀ := ha'.base_eq
  have hsq := isPullback_activeSubcomplex r q
  obtain ⟨ε, rfl⟩ := exists_active_extension (c ≫ activeMap q rfl) e
    (by rw [he₀, Category.assoc, Category.assoc, hsq.w]) ha
  have he : simplicialJoinInl _ _ ≫ ε = c ≫ activeMap q rfl := by
    rw [← cancel_mono (activeSubcomplex r).ι, Category.assoc, he₀, Category.assoc, Category.assoc,
      hsq.w]
  refine isColimitOverCone_of_isPullback_of_isColimitOverCone hsq he (fun n a b ha hb hab ↦ ?_)
    n a b ha' hb' hab'
  let w := ⋆[𝟙 (simplicialJoin K Δ[0]), stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})] ≫ ε
  have hw : ⋆[𝟙 (simplicialJoin K Δ[0]), (boundary.{u} n).ι] ≫ w = a ≫ activeMap q rfl := by
    rw [ha.2, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      stdSimplex.isTerminalObj₀.hom_ext ((boundary n).ι ≫ _) (stdSimplex.isTerminalObj₀.from _)]
  have hw' : ⋆[simplicialJoinInl K Δ[0], 𝟙 (Δ[n] : SSet.{u})] ≫ w = b ≫ activeMap q rfl := by
    simp only [w, hb.2, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      Category.comp_id]
  have hd : simplicialJoinInr K Δ[n] ≫ b ≫ (activeSubcomplex (q ≫ r)).ι ≫ q ≫ r =
      SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) := by
    rw [reassoc_of% hsq.w, reassoc_of% hb.2, reassoc_of% simplicialJoinInr_naturality,
      reassoc_of% simplicialJoinInr_naturality, Category.id_comp, ← Category.assoc ε, h₁]
    exact SSet.comp_const _ _
  let d : (Δ[n] : SSet.{u}) ⟶ (fiberOneSubcomplex (q ≫ r) : SSet.{u}) :=
    Subcomplex.lift (simplicialJoinInr K Δ[n] ≫ b) (by
      rintro k _ ⟨x, rfl⟩ v
      refine Eq.trans ?_ (congrArg (fun g ↦ g.app (op ⦋0⦌) ((Δ[n] : SSet.{u}).map v.op x)) hd)
      exact congrArg (fun y ↦ (q ≫ r).app (op ⦋0⦌) ((activeSubcomplex (q ≫ r)).ι.app (op ⦋0⦌) y))
        (ConcreteCategory.congr_hom ((simplicialJoinInr K Δ[n] ≫ b).naturality v.op) x).symm)
  obtain ⟨v, hv, hv', hv''⟩ := (trivialKanFibrations_restrictedUnder_iff _ _ _ _).1
    ((isWeakOperadicColimit_iff_restrictedUnder c).1 hc) n d a b w ha.1
      (Subcomplex.lift_ι _ _).symm hab hw hw'
  refine ⟨v, ⟨?_, hv''⟩, hv, hv'⟩
  have h := simplicialJoinInl_naturality (𝟙 (simplicialJoin K Δ[0])) (boundary.{u} n).ι
  rw [Category.id_comp] at h
  rw [← h, ← ha.1, ← hv]
  exact Category.assoc _ _ _

end HigherAlgebra.Operad
