module

public import HigherAlgebra.Monoidal.RelativeTensorFunctor.ConcatenationColimits
import HigherAlgebra.Monoidal.RelativeTensorFunctor.WeakColimitInvariance
import HigherAlgebra.Operad.ActiveNullaryProjectionCylinder
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences

/-!
# Operadic colimits and cofinal maps

A cone is a weak operadic colimit if and only if its restriction along a cofinal map is a weak
operadic colimit, and similarly for operadic colimits. An operadic colimit is a weak operadic
colimit.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Operad (IsInfinityOperad)
open HigherAlgebra.Operad.StrictConcatenation
open HigherToposTheory hiding simplicialJoin simplicialJoinInl simplicialJoinBifunctor
  simplicialJoin_map_mono simplicialJoinInl_naturality
open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinInl simplicialJoinBifunctor
  simplicialJoin_map_mono simplicialJoinInl_naturality)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Monoidal.RelativeTensorFunctor

noncomputable section

local notation "⋆[" f ", " g "]" => simplicialJoinBifunctor.map (f ×ₘ g)

variable {C O K K' : SSet.{u}} [O.Quasicategory] [C.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}
  {q : C ⟶ O}

private theorem isWeakOperadicColimit_iff_of_mono [InnerFibration q] (a : K' ⟶ K)
    [Mono a] (ha : IsRightAnodyne a)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})) :
    isWeakOperadicColimit r q (⋆[a, 𝟙 _] ≫ c) ↔ isWeakOperadicColimit r q c := by
  have : InnerFibration (activeSubcomplex (q ≫ r)).ι := innerFibration_activeSubcomplex (q ≫ r)
  have : InnerFibration (activeSubcomplex r).ι := innerFibration_activeSubcomplex r
  have : (activeSubcomplex (q ≫ r) : SSet.{u}).Quasicategory :=
    quasicategory_of_innerFibration (activeSubcomplex (q ≫ r)).ι
  have : (activeSubcomplex r : SSet.{u}).Quasicategory :=
    quasicategory_of_innerFibration (activeSubcomplex r).ι
  have : InnerFibration (activeMap (pX := q ≫ r) (pY := r) q rfl) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (isPullback_activeSubcomplex r q) (mem_innerFibrations q))
  have hk (K : SSet.{u}) : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  have : Mono ⋆[a, 𝟙 (Δ[0] : SSet.{u})] := simplicialJoin_map_mono _ _
  have hB : IsRightAnodyne ⋆[a, 𝟙 (Δ[0] : SSet.{u})] :=
    (isCofinal_iff_isRightAnodyne_of_mono _).1 (isCofinal_simplicialJoin_map_id_point a)
  rw [isWeakOperadicColimit_iff_restrictedUnder, isWeakOperadicColimit_iff_restrictedUnder]
  exact (restrictedUnder_iff_of_square _ _ a _ (simplicialJoinInl_naturality _ _) c
    (activeMap q rfl) (fiberOneSubcomplex (q ≫ r)).ι
    (trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne _ ha _ _)
    (trivialKanFibrations_simplicialUndercategoryRestrict _ hB _)
    (trivialKanFibrations_simplicialUndercategoryRestrict _ hB _)).symm

/-- A cone is a weak operadic colimit if and only if its restriction along a cofinal map is. -/
theorem isWeakOperadicColimit_iff_of_isCofinal [InnerFibration q] (a : K' ⟶ K) (ha : IsCofinal a)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})) :
    isWeakOperadicColimit r q (⋆[a, 𝟙 _] ≫ c) ↔ isWeakOperadicColimit r q c := by
  have hcomp {X Y Z : SSet.{u}} (x : X ⟶ Y) (y : Y ⟶ Z) :
      ⋆[x ≫ y, 𝟙 (Δ[0] : SSet.{u})] = ⋆[x, 𝟙 _] ≫ ⋆[y, 𝟙 _] := by
    rw [← Functor.map_comp, prod_comp, Category.comp_id]
  obtain ⟨Z, i, p, hi, hp, rfl⟩ := (isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations a).1 ha
  have : Mono i := mono_of_isRightAnodyne hi
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hp
  have : Mono s := mono_of_mono_fac hs
  have hp' := categoricalEquivalence_of_rlp_monomorphisms
    (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms])
  have hs' : IsRightAnodyne s := (isCofinal_iff_isRightAnodyne_of_mono s).1
    (isCofinal_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_postcomp s p hp' (hs ▸ categoricalEquivalences.id_mem _))))
  have h₁ := isWeakOperadicColimit_iff_of_mono (r := r) (q := q) i hi (⋆[p, 𝟙 _] ≫ c)
  have h₂ := isWeakOperadicColimit_iff_of_mono (r := r) (q := q) s hs' (⋆[p, 𝟙 _] ≫ c)
  rw [← Category.assoc, ← hcomp] at h₁
  rw [← Category.assoc, ← hcomp, hs, ← prod_id, simplicialJoinBifunctor.map_id,
    Category.id_comp] at h₂
  exact h₁.trans h₂.symm

/-- A cone is an operadic colimit if and only if its restriction along a cofinal map is. -/
theorem isOperadicColimit_iff_of_isCofinal [InnerFibration q] (a : K' ⟶ K) (ha : IsCofinal a)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})) :
    isOperadicColimit r q (⋆[a, 𝟙 _] ≫ c) ↔ isOperadicColimit r q c := by
  refine forall_congr' fun Y ↦ exists_congr fun G ↦ and_congr_right fun _ ↦ ?_
  rw [Category.assoc]
  exact isWeakOperadicColimit_iff_of_isCofinal a ha (c ≫ G)

/-- An operadic colimit is a weak operadic colimit. -/
theorem isOperadicColimit.isWeakOperadicColimit [InnerFibration q] (hp : IsInfinityOperad (q ≫ r))
    {c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})}
    (hc : isOperadicColimit r q c) : isWeakOperadicColimit r q c := by
  have : InnerFibration (q ≫ r) := (innerFibration_nerve_iff_quasicategory _).2 ‹_›
  obtain ⟨Y, -, hY, -⟩ := hp.2.2 (FinitePointed.obj 0) (fun i ↦ Fin.elim0 i.down)
    (fun i ↦ Fin.elim0 i.down)
  obtain ⟨F, hF⟩ := exists_isConcat hp 2
  let y : (actSub (q ≫ r) : SSet.{u}) _⦋0⦌ := ⟨Y, mem_actSub_vertex _ Y⟩
  let c₀ := c ≫ (activeSubcomplexIso (q ≫ r)).hom
  obtain ⟨H, h₀, h₁, h⟩ := nullaryProjectionCylinder r q c₀ y hY F hF
  refine (isWeakOperadicColimit_iff_of_areHomotopic ?_).1 (hc.isWeakOperadicColimit_concat hp hF y)
  have hc₀ : c₀ ≫ Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const y) =
      nullaryTuple c₀ y := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]
    split_ifs
    · exact Category.comp_id _
    · exact SSet.comp_const _ _
  have hH := SliceClassification.areHomotopic_of_homotopy
    { h := H, h₀, h₁, rel := by ext _ ⟨x, _⟩; exact x.2.elim } fun x ↦ by
    rw [← EdgeClass.isEquivalenceEdge_edge_iff]
    exact (congrArg IsEquivalenceEdge (SliceClassification.homEdge_yoneda _ x)).mpr (h x).1
  rw [← hc₀] at hH
  simpa only [c₀, Category.assoc, activeSubcomplexIso_inv_ι, activeSubcomplexIso_hom_ι] using hH

end

end HigherAlgebra.Monoidal.RelativeTensorFunctor
