module

public import HigherAlgebra.Fibrations.FiberwiseFunctorRestriction
public import HigherAlgebra.Quasicategory.FiberwiseRightAdjoints
public import HigherAlgebra.Quasicategory.FunctorRestriction
public import HigherAlgebra.RelativeTensor.BarUniversalProperty.ColimitDatum
import HigherAlgebra.Fibrations.ClassifiedColimits
import HigherAlgebra.Fibrations.ColimitConeRestriction
import HigherAlgebra.Fibrations.FiberMaps
import HigherAlgebra.Limits.ConstantTransformations
import HigherAlgebra.Quasicategory.ColimitPreservingSubcategoryColimits
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
import HigherToposTheory.Chapter7.SheafStalks

/-!
# The universal property of colimit comparison data

Let `q : X ⟶ S` be a coCartesian fibration over a quasicategory and `D` a valid
`ColimitComparisonDatum` for `q`, a class `𝒦` of shapes and a homotopy-invariant condition `P_fib`
on functors on the fibers of `q`. Let `E` be a quasicategory with `𝒦`-indexed colimits. We show that
`D.mu`, a map from `X` to the fiber over the cone point, restricts equivalently from the functors
that preserve `𝒦`-indexed colimits to the functors on `X` that invert the coCartesian edges and
satisfy `P_fib` on the fibers (`restrictsEquivalently_mu`).

The map `D.Θ` restricts equivalently, because this holds on the fibers and the fibration over the
cone is classified by a colimit diagram. Restriction to the fiber over the cone point is an
equivalence, because the cone point is cofinal. The cylinder `D.pushforward` identifies the
restriction along `D.Θ` with the restriction along `D.mu` and the inclusion of this fiber.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Fibrations HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.CocompletionInclusionAdjoint
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.RelativeTensor.BarUniversalProperty

variable {𝒦 : ObjectProperty SSet.{u}} {X S E : SSet.{u}} [E.Quasicategory] {q : X ⟶ S}
  {P_fib : ∀ (s : S _⦋0⦌) (E : SSet.{u}), (strictFiber q s ⟶ E) → Prop}

/-- Let `Θ : X ⟶ Y` be a map over `i : S ⟶ C`. If `Θ` restricts equivalently on the fibers over a
vertex `s` to functors that preserve colimits, then so does the map from `X` to the base change of
`Y` along `i`. -/
private theorem restrictsEquivalently_baseChange {Y C : SSet.{u}} {r : Y ⟶ C}
    (hr : IsCocartesianFibration r) {i : S ⟶ C} {Θ : X ⟶ Y} (hΘ : Θ ≫ r = q ≫ i) (s : S _⦋0⦌)
    {P : (strictFiber q s ⟶ E) → Prop}
    (hP : ∀ {F G : strictFiber q s ⟶ E}, AreHomotopic F G → P F → P G)
    (h : RestrictsEquivalently (CartesianSections.fiberMap q hΘ s)
      (PreservesColimitsIndexedBy 𝒦) P) :
    RestrictsEquivalently (mapOnFibers (pullback.lift_snd Θ q hΘ) s)
      (PreservesColimitsIndexedBy 𝒦) P := by
  have pb := IsPullback.of_hasPullback r i
  have := isIso_fiberMapOfEq pb (s := s) rfl
  have := quasicategory_fiber hr (i.app _ s)
  have := quasicategory_fiber (isCocartesianFibration_of_isPullback pb hr) s
  have he : categoricalEquivalences (fiberMapOfEq pb.w (s := s) rfl) :=
    MorphismProperty.of_isIso _ _
  refine .of_comp_right (.of_categoricalEquivalences he
    (fun G ↦ (preservesColimitsIndexedBy_comp_iff he G).symm)
    fun h hG ↦ hG.of_areHomotopic h) ?_ hP
  convert h using 1
  apply pullback.hom_ext
  · rw [Category.assoc, fiberMapOfEq_fst, baseChangeMap_fst_assoc, pullback.lift_fst,
      CartesianSections.fiberMap_fst]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The functors on the total space of the fibration over the cone that invert the coCartesian edges
and preserve colimits on the fiber over the cone point. -/
private abbrev IsConeFunctor (D : ColimitComparisonDatum 𝒦 q) (F : D.Y_cone ⟶ E) : Prop :=
  InvertsCocartesianEdges D.q_cone F ∧ PreservesColimitsIndexedBy 𝒦
    (pullback.fst D.q_cone (SSet.const (simplicialRightConeVertex S) : (Δ[0] : SSet.{u}) ⟶ _) ≫ F)

private theorem restrictsEquivalently_Θ [S.Quasicategory] (hq : IsCocartesianFibration q)
    {D : ColimitComparisonDatum 𝒦 q} (hD : IsColimitComparisonDatum 𝒦 q P_fib D)
    (hP : ∀ s {F G : strictFiber q s ⟶ E}, AreHomotopic F G → P_fib s E F → P_fib s E G)
    (hE : AdmitsColimitsIndexedBy 𝒦 E) :
    RestrictsEquivalently D.Θ (IsConeFunctor D) (IsFunctorOnFibers q fun s ↦ P_fib s E) := by
  have : D.Y_cone.Quasicategory := D.qcat_Y_cone
  obtain ⟨hr, hdiag, hcolim, hΘ, hΘe, hfib, -⟩ := hD
  have pb := IsPullback.of_hasPullback D.q_cone (simplicialRightConeDiagram.app S)
  have hr' := hr.of_isPullback pb
  rw [← uliftRightConeIso_diagram, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
    hdiag] at hr'
  have : ((𝟭 SSet).obj S).Quasicategory := ‹S.Quasicategory›
  have := quasicategory_fiber hr'.1
  refine pullback.lift_fst D.Θ q hΘ ▸ (restrictsEquivalently_colimitConeBase hE pb hcolim hr).comp
    (restrictsEquivalently_of_fiberwise (P_X := fun s ↦ P_fib s E) (pullback.lift_snd D.Θ q hΘ)
      hq hr'.1 (fun e he ↦ ?_) hP (fun _ _ _ h hG ↦ hG.of_areHomotopic h) (fun s ↦ ?_)
      fun s t e T H hH G hG ↦ (((range_le_colimitPreservingSubcategory_iff hr' 𝒦).1
        ((exists_comp_catInfinityColimit_iff _).1 ⟨_, rfl⟩)).2 e hH).comp hG)
  · rw [CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hr.1 pb, Category.assoc,
      pullback.lift_fst]
    exact hΘe e he
  · obtain ⟨φ, hφ, hφ'⟩ := hfib hΘ s E hE
    obtain ⟨h, rfl⟩ := exists_eq_restrictFunctors hφ
    exact restrictsEquivalently_baseChange hr.1 hΘ s (hP s)
      ⟨h, (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hφ'⟩

/-- Let `D` be a valid `ColimitComparisonDatum` for a coCartesian fibration `q : X ⟶ S`, and let `E`
be a quasicategory with `𝒦`-indexed colimits. Then `D.mu` restricts equivalently from the functors
that preserve `𝒦`-indexed colimits to the functors that invert the coCartesian edges and satisfy
`P_fib` on the fibers. -/
theorem restrictsEquivalently_mu [S.Quasicategory] (hq : IsCocartesianFibration q)
    {D : ColimitComparisonDatum 𝒦 q} (hD : IsColimitComparisonDatum 𝒦 q P_fib D)
    (hP : ∀ s {F G : strictFiber q s ⟶ E}, AreHomotopic F G → P_fib s E F → P_fib s E G)
    (hE : AdmitsColimitsIndexedBy 𝒦 E) :
    RestrictsEquivalently D.mu (PreservesColimitsIndexedBy 𝒦)
      (IsFunctorOnFibers q fun s ↦ P_fib s E) := by
  have hP' {F G : X ⟶ E} (h : AreHomotopic F G) (hF : IsFunctorOnFibers q (fun s ↦ P_fib s E) F) :
      IsFunctorOnFibers q (fun s ↦ P_fib s E) G :=
    ⟨fun e he ↦ (isEquivalenceEdge_iff_of_areHomotopic (h.comp_left e)).1 (hF.1 e he),
      fun s ↦ hP s (h.comp_left _) (hF.2 s)⟩
  have hΘ := restrictsEquivalently_Θ hq hD hP hE
  obtain ⟨hr, -, -, -, -, -, -, h₀, h₁, hc⟩ := hD
  refine .of_comp_right (k := pullback.fst D.q_cone (SSet.const (simplicialRightConeVertex S)))
    (restrictsEquivalently_of_cocartesianFiber (.of_hasPullback _ _) hr.1
      (isRightConePoint_rightConeVertex S).isCofinal _) ?_ hP'
  exact (RestrictsEquivalently.iff_of_homotopy
    (homotopyOfCylinder ((β_ X Δ[1]).hom ≫ D.pushforward) h₀ h₁) (fun F hF x ↦ hF.1 _ (hc x))
    hP').1 hΘ

end HigherAlgebra.RelativeTensor.BarUniversalProperty
