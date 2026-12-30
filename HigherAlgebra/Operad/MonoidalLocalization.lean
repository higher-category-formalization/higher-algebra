module

public import HigherAlgebra.Operad.CompatibleLocalization
public import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Localization.RelativeReflection
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents

/-!
# Monoidal localizations

Let `r : O ⟶ N(Fin∗)` be an ∞-operad, let `p : X ⟶ O` be a coCartesian fibration of ∞-operads, and
let `L T` be localization functors of the fibers of `p` over the objects `T` over `⟨1⟩`. If the
family `L` is compatible with the operations, then the full subcategory of `X` on the direct sums of
local objects is a localization of `X` over `O`.

## Main results

* `IsCompatibleFamily.exists_reflection`: there is a reflector over `O`.
* `IsCompatibleFamily.isCocartesianFibration` and `IsCompatibleFamily.isInfinityOperad`: the full
  subcategory is a coCartesian fibration of ∞-operads over `O`.
* `IsCompatibleFamily.isOperadMap_ι`: the inclusion is a map of ∞-operads.
* `IsCompatibleFamily.isOperadMap_reflector` and `IsCompatibleFamily.isCocartesianEdge_comp`: every
  reflector over `O` is a map of ∞-operads and preserves coCartesian edges.
* `IsCompatibleFamily.areHomotopic_restriction`: a reflector over `O` restricts to `L T` on the
  fiber over `T`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Localization HigherAlgebra.Quasicategory Limits Opposite SSet
open CartesianMonoidalCategory (fst lift)
open HigherAlgebra.FinitePointed (IsInert ρ)
open HigherToposTheory (AdjunctionUnitTransformation AreHomotopic IsCocartesianEdge
  IsCocartesianFibration IsLocalizationEndofunctor IsQuasicategoryLeftAdjoint
  essentialImageProperty fullSubcategory)
open HigherToposTheory.PresentableFibrations (strictFiber)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-! ### Closure under equivalences -/

section

variable {X : SSet.{u}} [X.Quasicategory] {q : X ⟶ FinitePointed.nerve.{u}}

/-- Objects that are isomorphic in the homotopy category are joined by an invertible edge. -/
private theorem exists_invStruct_of_iso {Y : SSet.{u}} [Y.Quasicategory] {a b : Y _⦋0⦌}
    (i : HomotopyCategory.mk a ≅ HomotopyCategory.mk b) :
    ∃ k : Edge a b, Nonempty k.InvStruct := by
  obtain ⟨k, hk⟩ : ∃ k : Edge a b, homMk k = i.hom :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.hom
  exact ⟨k, (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).1 (hk ▸ inferInstance)⟩

omit [X.Quasicategory] in
/-- An invertible edge lies over an isomorphism. -/
private theorem isIso_of_edgeOver {x y : X _⦋0⦌} {k : Edge x y} (I : k.InvStruct)
    {M N : FinitePointed.{u}} {f : M ⟶ N} (hf : EdgeOver q k f) : IsIso f := by
  obtain ⟨g, hg⟩ := exists_edgeOver I.inv hf.target hf.source
  exact ⟨g, (hf.comp I.homInvId hg).unique (EdgeOver.id hf.source),
    (hg.comp I.invHomId hf).unique (EdgeOver.id hf.target)⟩

private theorem isInert_of_isIso {M N : FinitePointed.{u}} (f : M ⟶ N) [IsIso f] : IsInert f :=
  fun i ↦ ⟨(inv f).toFun (some i), congrFun (congrArg Pointed.Hom.toFun (IsIso.inv_hom_id f)) _,
    fun x hx ↦ (congrFun (congrArg Pointed.Hom.toFun (IsIso.hom_inv_id f)) x).symm.trans
      (congrArg (inv f).toFun hx)⟩

/-- A property of objects that defines a suboperad is closed under isomorphisms. -/
theorem IsSuboperad.isClosedUnderIsomorphisms {P : ObjectProperty X.HomotopyCategory}
    (hP : IsSuboperad q P) : P.IsClosedUnderIsomorphisms where
  of_iso {a b} i ha := by
    have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
    induction a using SSet.HomotopyCategory.rec with
    | mk a =>
    induction b using SSet.HomotopyCategory.rec with
    | mk b =>
    obtain ⟨k, ⟨I⟩⟩ := exists_invStruct_of_iso i
    have hk' := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).2 ⟨I⟩
    obtain ⟨M, hM⟩ := ComposableArrows.mk₀_surjective (q.app (op ⦋0⦌) a)
    obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective (q.app (op ⦋0⦌) b)
    obtain ⟨f, hf⟩ := exists_edgeOver k hM hN
    have := isIso_of_edgeOver I hf
    exact hP.of_isCocartesianLift (isInert_of_isIso f)
      ⟨hf, isCocartesianEdge_of_isIso_homMk q k⟩ ha

/-- If every object of the class `D'` has an invertible edge over the identity to an object of a
smaller class `D`, then the classes have the same direct sums. -/
private theorem directSums_eq_of_forall_exists {D D' : X _⦋0⦌ → Prop} (h : ∀ x, D x → D' x)
    (h' : ∀ x, D' x → ∃ (y : X _⦋0⦌) (k : Edge x y), D y ∧ Nonempty k.InvStruct ∧
      EdgeOver q k (𝟙 (FinitePointed.obj 1))) : directSums q D = directSums q D' := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  ext x
  constructor
  · rintro ⟨N, z, e, he, hz⟩
    exact ⟨N, z, e, he, fun i ↦ h _ (hz i)⟩
  · rintro ⟨N, z, e, he, hz⟩
    choose y k hy I hk using fun i ↦ h' _ (hz i)
    choose d τ using fun i ↦ exists_compStruct (e i) (k i)
    refine ⟨N, y, d, ⟨he.1, fun i ↦ ⟨by simpa using (he.2 i).1.comp (τ i).some (hk i), ?_⟩⟩, hy⟩
    have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (k i)).2 (I i)
    exact (isCocartesianEdge_iff_of_compStruct (τ i).some (he.2 i).2).1
      (isCocartesianEdge_of_isIso_homMk q (k i))

end

variable {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}}
  {p : X ⟶ O} {L : ∀ T : O _⦋0⦌, strictFiber p T ⟶ strictFiber p T}

omit [O.Quasicategory] in
/-- The values of the functors `L T` have the same direct sums as the objects that are equivalent to
such values in the fibers. -/
theorem directSums_values (hp : IsCocartesianFibration p) :
    directSums (p ≫ r) (fun x ↦ ∃ (T : O _⦋0⦌) (c : (strictFiber p T) _⦋0⦌),
      r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) ∧
        (L T ≫ pullback.fst p (SSet.const T)).app (op ⦋0⦌) c = x) =
      directSums (p ≫ r) (IsLocalObject r L) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  refine directSums_eq_of_forall_exists ?_ ?_
  · rintro x ⟨T, c, hT, hc⟩
    exact ⟨T, (L T).app (op ⦋0⦌) c, hT, hc, HomotopyCategory.mk c, ⟨Iso.refl _⟩⟩
  · rintro x ⟨T, c, hT, rfl, a, ⟨i⟩⟩
    induction a using SSet.HomotopyCategory.rec with
    | mk a =>
    obtain ⟨k, ⟨I⟩⟩ := exists_invStruct_of_iso (a := c) (b := (L T).app (op ⦋0⦌) a) i.symm
    exact ⟨_, k.map (pullback.fst p (SSet.const T)), ⟨T, a, hT, rfl⟩, ⟨I.map _⟩,
      (congrArg (r.app (op ⦋1⦌)) (strictFiber_edge_over k)).trans (EdgeOver.id (p := r) hT)⟩

namespace IsCompatibleFamily

variable (h : IsCompatibleFamily r p L) (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p)
  (hq : IsInfinityOperad (p ≫ r))
  (hL : ∀ T, r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1) →
    IsLocalizationEndofunctor (L T))

include h hr hp hq hL

private theorem isClosedUnderIsomorphisms :
    (directSums (p ≫ r) (IsLocalObject r L)).IsClosedUnderIsomorphisms :=
  ((h.isRepleteClass hr hp hq hL).isSuboperad hq.1).isClosedUnderIsomorphisms

/-- An object of the fiber over an object `T` over `⟨1⟩` is a direct sum of local objects if and
only if it lies in the essential image of `L T`. -/
theorem directSums_iff {T : O _⦋0⦌}
    (hT : r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1))
    (c : (strictFiber p T) _⦋0⦌) :
    directSums (p ≫ r) (IsLocalObject r L)
        (HomotopyCategory.mk ((pullback.fst p (SSet.const T)).app (op ⦋0⦌) c)) ↔
      essentialImageProperty (L T) (HomotopyCategory.mk c) :=
  ((h.isRepleteClass hr hp hq hL).directSums_iff_of_one
    ((congrArg _ (strictFiber_over c)).trans hT)).trans (isLocalObject_iff hT c)

/-- The full subcategory on the direct sums of local objects has a reflector over `O` with a unit
over the identity of `p`. -/
theorem exists_reflection :
    ∃ (F : X ⟶ (fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L)) : SSet.{u}))
      (α : AdjunctionUnitTransformation F (fullSubcategory X (directSums (p ≫ r)
        (IsLocalObject r L))).ι),
      F ≫ (fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L))).ι ≫ p = p ∧
        α.h ≫ p = fst _ _ ≫ p ∧ α.IsUnit := by
  have := h.isClosedUnderIsomorphisms hr hp hq hL
  exact exists_reflection_over hp (h.exists_isLocalizationMorphism_over hr hp hq hL)

/-- The full subcategory on the direct sums of local objects is a coCartesian fibration over `O`. -/
theorem isCocartesianFibration :
    IsCocartesianFibration
      ((fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L))).ι ≫ p) := by
  have := h.isClosedUnderIsomorphisms hr hp hq hL
  have : (fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L)) : SSet.{u}).Quasicategory :=
    HigherToposTheory.fullSubcategory_quasicategory _
  obtain ⟨F, α, hF, -, hα⟩ := h.exists_reflection hr hp hq hL
  exact isCocartesianFibration_fullSubcategory_over hp
    ((HigherToposTheory.isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨α, hα⟩) hF

/-- The full subcategory on the direct sums of local objects is an ∞-operad. -/
theorem isInfinityOperad :
    IsInfinityOperad
      ((fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L))).ι ≫ p ≫ r) :=
  (h.isRepleteClass hr hp hq hL).isInfinityOperad hq

/-- The inclusion of the full subcategory on the direct sums of local objects is a map of
∞-operads. -/
theorem isOperadMap_ι :
    IsOperadMap ((fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L))).ι ≫ p ≫ r) (p ≫ r)
      (fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L))).ι :=
  ((h.isRepleteClass hr hp hq hL).isSuboperad hq.1).isOperadMap_ι hq.1

section

variable {F : X ⟶ (fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L)) : SSet.{u})}

/-- A reflector over `O` onto the direct sums of local objects preserves coCartesian edges. -/
theorem isCocartesianEdge_comp
    (hF : IsQuasicategoryLeftAdjoint F
      (fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L))).ι)
    (hFp : F ≫ (fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L))).ι ≫ p = p)
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsCocartesianEdge p e) :
    IsCocartesianEdge ((fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L))).ι ≫ p)
      (e ≫ F) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have := h.isClosedUnderIsomorphisms hr hp hq hL
  exact isCocartesianEdge_comp_reflector_over hF hFp he

/-- A reflector over `O` onto the direct sums of local objects is a map of ∞-operads. -/
theorem isOperadMap_reflector
    (hF : IsQuasicategoryLeftAdjoint F
      (fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L))).ι)
    (hFp : F ≫ (fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L))).ι ≫ p = p) :
    IsOperadMap (p ≫ r)
      (((fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L))).ι ≫ p) ≫ r) F := by
  have hw : F ≫ ((fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L))).ι ≫ p) ≫ r =
      p ≫ r := by
    rw [← Category.assoc, hFp]
  refine ⟨hw, fun e he ↦ ?_⟩
  obtain ⟨M, N, f, hef, hf⟩ := he.1
  refine ⟨⟨M, N, f, by rw [Category.assoc, hw, hef], hf⟩, ?_⟩
  obtain ⟨e, rfl⟩ : ∃ d, SSet.yonedaEquiv.symm (Edge.mk' d).edge = e :=
    SSet.yonedaEquiv.symm.surjective e
  have he' := hr.1.isCocartesianLift_map hp hf
    (f := f) ⟨(symm_edge_comp_eq_nerveEdge_iff _ _).1 hef, he.2⟩
  refine Operads.isCocartesianEdge_comp _ r _ (h.isCocartesianEdge_comp hr hp hq hL hF hFp he'.2) ?_
  have hp' := he'.1.2
  rwa [Category.assoc, hFp, SSet.yonedaEquiv_symm_comp]

/-- A reflector over `O` onto the direct sums of local objects, with a unit over the identity of
`p`, restricts to a functor homotopic to `L T` on the fiber over `T`. -/
theorem areHomotopic_restriction
    (α : AdjunctionUnitTransformation F
      (fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L))).ι)
    (hαp : α.h ≫ p = fst _ _ ≫ p) (hα : α.IsUnit) {T : O _⦋0⦌}
    (hT : r.app (op ⦋0⦌) T = ComposableArrows.mk₀ (FinitePointed.obj 1))
    {G : strictFiber p T ⟶ strictFiber p T}
    (hG : G ≫ pullback.fst p (SSet.const T) = pullback.fst p (SSet.const T) ≫ F ≫
      (fullSubcategory X (directSums (p ≫ r) (IsLocalObject r L))).ι) :
    AreHomotopic G (L T) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have := h.isClosedUnderIsomorphisms hr hp hq hL
  exact Localization.areHomotopic_restriction α hαp
    ((isUnit_iff_forall_isLocalizationMorphism α).1 hα) (hL T hT)
    (fun _ ↦ h.isLocalizationMorphism_comp_fst_of_one hr hp hq hL hT) hG

end

end IsCompatibleFamily

end HigherAlgebra.Operad
