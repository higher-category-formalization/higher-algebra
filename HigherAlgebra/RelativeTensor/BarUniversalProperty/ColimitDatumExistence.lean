module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherAlgebra.RelativeTensor.BarUniversalProperty.ColimitDatum
public import HigherToposTheory.Chapter5.FreeCocompletionExistence
import HigherAlgebra.Fibrations.ClassifiedColimits
import HigherAlgebra.Fibrations.ClassifiedTransformations
import HigherAlgebra.Fibrations.FiberMaps
import HigherAlgebra.Fibrations.FiberwiseCocompletion
import HigherAlgebra.Presentable.ColimitCategoryPresentable
import HigherAlgebra.Quasicategory.FiberwiseRightAdjoints
import HigherToposTheory.Chapter5.BicartesianClassificationDuality
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Existence of colimit comparison data

Let `q : X ⟶ S` be a coCartesian fibration with relations on its fibers that are stable under
transport. We take the fiberwise free cocompletion of `q` with these relations and form the colimit
of its classifying functor in the category of categories with colimits indexed by `𝒦`. This gives a
colimit comparison datum for `q`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Fibrations
open HigherAlgebra.Quasicategory HigherToposTheory HigherToposTheory.PresentableFibrations
open HigherToposTheory.CartesianSections (fiberMap fiberMap_fst isIso_fiberMap)
open HigherToposTheory.CocartesianSliceExponentials (isCocartesianEdge_iff_of_isPullback)
open HigherToposTheory.CocompletionInclusionAdjoint
open LeanFormalizations.Quasicategories (leftCylinderEndpoint quasicategory_simplicialJoin
  quasicategory_ulift_iff)
open scoped Simplicial

universe u

namespace HigherAlgebra.RelativeTensor.BarUniversalProperty

noncomputable section

/-- A map to a coCartesian fibration over a cone can be pushed forward to the fiber over the cone
point. -/
private theorem exists_pushforward_and_mu {X S Y : SSet.{u}} {q : X ⟶ S}
    {r : Y ⟶ simplicialRightCone S} (hr : IsCocartesianFibration r) {Θ : X ⟶ Y}
    (hΘ : Θ ≫ r = q ≫ simplicialRightConeDiagram.app S) :
    ∃ (H : (Δ[1] : SSet.{u}) ⊗ X ⟶ Y) (mu : X ⟶ strictFiber r (simplicialRightConeVertex S)),
      H ≫ r = (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ q) ≫ coneCylinderCollapse S ∧
      lift (SSet.const deltaOneZero) (𝟙 X) ≫ H = Θ ∧
      lift (SSet.const deltaOneOne) (𝟙 X) ≫ H = mu ≫ pullback.fst _ _ ∧
      ∀ x : X _⦋0⦌, IsCocartesianEdge r (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ H) := by
  obtain ⟨H, h₀, hr', hH⟩ := MarkedSSet.exists_cocartesian_lift_leftCylinder hr Θ
    ((𝟙 (Δ[1] : SSet.{u}) ⊗ₘ q) ≫ coneCylinderCollapse S) (by
      rw [hΘ]
      exact congrArg (q ≫ ·) (leftCylinderEndpoint_zero_coneCylinderCollapse S).symm)
  have h₁ : (lift (SSet.const deltaOneOne) (𝟙 X) ≫ H) ≫ r =
      stdSimplex.isTerminalObj₀.from X ≫ SSet.const (simplicialRightConeVertex S) := by
    rw [Category.assoc, hr']
    change q ≫ leftCylinderEndpoint (1 : Fin 2) S ≫ coneCylinderCollapse S = _
    have h : simplicialJoinInr S (Δ[0] : SSet.{u}) = SSet.const (simplicialRightConeVertex S) :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
    rw [leftCylinderEndpoint_one_coneCylinderCollapse, h]
    rfl
  exact ⟨H, pullback.lift _ _ h₁, hr', h₀, (pullback.lift_fst _ _ _).symm, hH⟩

/-- Let `q : X ⟶ S` be a coCartesian fibration over a quasicategory and `𝒦` an essentially small
class of shapes. Let `R s` be small collections of `𝒦`-indexed diagrams in the fibers of `q` that
are stable under transport. Then there is a valid comparison datum for `q`, `𝒦` and the functors
that carry the diagrams in `R s` to colimit diagrams. -/
theorem exists_colimitComparisonDatum {X S : SSet.{u}} [S.Quasicategory] {q : X ⟶ S}
    (hq : IsCocartesianFibration q) {𝒦 : ObjectProperty SSet.{u}}
    [ObjectProperty.EssentiallySmall.{u} 𝒦]
    (R : ∀ s : S _⦋0⦌, DiagramCollection (strictFiber q s)) [∀ s, Small.{u} (R s)]
    (hR : ∀ s, ∀ x ∈ R s, 𝒦 x.1)
    (hStab : ∀ (s t : S _⦋0⦌) (e : Edge s t)
      (T : strictFiber q s ⟶ strictFiber q t) (H : strictFiber q s ⊗ Δ[1] ⟶ X),
      IsEdgeTransport q e T H →
      ∀ (E : SSet.{u + 1}) [E.Quasicategory]
        (F : (SSet.uliftFunctor.{u + 1, u}).obj (strictFiber q t) ⟶ E),
        CarriesToColimits (universeLiftDiagrams.{u, u + 1} (R t)) F →
        CarriesToColimits (universeLiftDiagrams.{u, u + 1} (R s))
          ((SSet.uliftFunctor.{u + 1, u}).map T ≫ F)) :
    ∃ D : ColimitComparisonDatum 𝒦 q,
      IsColimitComparisonDatum 𝒦 q (fun s _ ↦ CarriesToColimits (R s)) D := by
  let i := simplicialRightConeDiagram.app S
  have : (SSet.uliftFunctor.{u + 1, u}.obj S).Quasicategory :=
    (quasicategory_ulift_iff S).2 inferInstance
  have : (simplicialRightCone S).Quasicategory := quasicategory_simplicialJoin S Δ[0]
  -- The classifying functor of the fiberwise free cocompletion.
  obtain ⟨E, r, y, hy, hr, hyc, hfree, hF⟩ := exists_fiberwise_freeCocompletion hq R hR hStab
  obtain ⟨χ, hχ⟩ := exists_classifiesCocartesianFibration hr
  have hle : Subcomplex.range χ ≤ colimitPreservingSubcategory 𝒦 :=
    (range_le_colimitPreservingSubcategory_iff hχ 𝒦).2 ⟨fun s ↦ (hfree s).admits, hF⟩
  let c : catInfinityColimit 𝒦 ≅ (colimitPreservingSubcategory 𝒦 : SSet.{u + 1}) :=
    catInfinityColimitIsoSubcategory 𝒦
  have hc : c.hom ≫ (colimitPreservingSubcategory 𝒦).ι = catInfinityColimitToCatInfinity 𝒦 :=
    catInfinityColimitIsoSubcategory_hom_ι 𝒦
  let barK : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ catInfinityColimit.{u} 𝒦 :=
    Subcomplex.lift χ hle ≫ c.inv
  have hbarK : barK ≫ catInfinityColimitToCatInfinity 𝒦 = χ := by
    rw [← hc, Category.assoc, Iso.inv_hom_id_assoc, Subcomplex.lift_ι]
  -- The colimit cone and the fibration over the cone that it classifies.
  have : FunctorToTypes.Small.{u} (SSet.uliftFunctor.{u + 1, u}.obj S) :=
    fun _ ↦ small_of_injective ULift.down_injective
  obtain ⟨colimBarK, hDiag, hColim⟩ :=
    (Presentable.isPresentableQuasicategory_catInfinityColimit 𝒦).1.2 barK
  obtain ⟨Y, r', hr'⟩ := exists_small_classifiesCocartesianFibration
    ((uliftRightConeIso.{u, u + 1} S).hom ≫ colimBarK ≫ catInfinityColimitToCatInfinity 𝒦)
  have : InnerFibration r' := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hr'.1).1
  have : Y.Quasicategory := quasicategory_of_innerFibration r'
  have sq := IsPullback.of_hasPullback r' i
  have hbase : ClassifiesCocartesianFibration (pullback.snd r' i) χ := by
    have h := hr'.of_isPullback sq
    rwa [← uliftRightConeIso_diagram.{u, u + 1} S, Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% hDiag, hbarK] at h
  obtain ⟨e, he, hec, hes⟩ := exists_equiv_of_classifiesCocartesianFibration hχ hbase
  let Θ : X ⟶ Y := y ≫ e ≫ pullback.fst r' i
  have hΘ : Θ ≫ r' = q ≫ i := by
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% he, reassoc_of% hy]
  have hΘc (f) (hf : IsCocartesianEdge q f) : IsCocartesianEdge r' (f ≫ Θ) := by
    have h := (isCocartesianEdge_iff_of_isPullback hr'.1 sq _).1 (hec _ (hyc f hf))
    simpa only [Category.assoc] using h
  have hΘf (s : S _⦋0⦌) : IsFreeCocompletion 𝒦 (R s) (fiberMap q hΘ s) := by
    have := isIso_fiberMap _ sq s
    have : (strictFiber (pullback.snd r' i) s).Quasicategory := quasicategory_fiber hbase.1 s
    have : (strictFiber r' (i.app (op ⦋0⦌) s)).Quasicategory := quasicategory_strictFiber _
    have h : fiberMap q hΘ s =
        (mapOnFibers hy s ≫ mapOnFibers he s) ≫ fiberMap _ sq.w s := by
      apply pullback.hom_ext
      · rw [fiberMap_fst, Category.assoc, fiberMap_fst, Category.assoc, baseChangeMap_fst_assoc,
          baseChangeMap_fst_assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h]
    exact ((hfree s).comp_categoricalEquivalences (hes s)).comp_categoricalEquivalences
      (categoricalEquivalences.of_isIso _)
  obtain ⟨H, mu, hH, hH₀, hH₁, hHc⟩ := exists_pushforward_and_mu hr'.1 hΘ
  refine ⟨{ barK, colimBarK, Y_cone := Y, q_cone := r', Θ, mu, pushforward := H }, hr', hDiag,
    hColim, hΘ, hΘc, fun _ s E _ hE ↦ ?_, hH, hH₀, hH₁, hHc⟩
  obtain ⟨-, -, hj, h⟩ := (IsFreeCocompletion.iff_restriction (hR s)).1 (hΘf s)
  exact ⟨freeCocompletionRestriction (hR s) hj E, freeCocompletionRestriction_ι _ _ _,
    .of_categoricalEquivalences _ (h E hE)⟩

end

end HigherAlgebra.RelativeTensor.BarUniversalProperty
