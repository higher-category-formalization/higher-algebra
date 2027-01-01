module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter2.RelativeOvercategories
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SmallLimitReduction
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion

/-!
# Two tests for right fibrations

For an inner fibration, the strict fiber of the slice map at an incoming
arrow is the space of its lifts ending at the chosen object. If all these
spaces are contractible Kan complexes, restricting triangles first to
their initial sides and then to their long sides proves that every edge
is Cartesian. Nonemptiness supplies the lifts. This gives the criterion
used in Higher Algebra 2.3.3.17(b) ⇒ (c).

For the converse direction of the operadic argument, a right fibration
between two families can be tested after moving each vertex along a
chosen edge. If both families are coCartesian along this edge, cofinality
reduces the test to the two fibers at its terminal vertex.
-/

public section

open CategoryTheory Limits SSet HigherToposTheory HomotopicalAlgebra
open LeanFormalizations.Quasicategories (kanComplex_standardPoint rightFibrations)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Fibrations

variable {X Y S T U V : SSet.{u}}

/-- Each strict fiber is a contractible Kan complex. -/
@[expose] def HasContractibleKanFibers (p : X ⟶ S) : Prop :=
  ∀ v : (Δ[0] : SSet.{u}) ⟶ S, trivialKanFibrations (pullback.snd p v)

/-- Test a trivial Kan fibration using any model of the given pullback. -/
theorem trivialKanFibrations_iff_pullback_snd {a : X ⟶ Y} {b : X ⟶ T} {p : Y ⟶ S} {v : T ⟶ S}
    (sq : IsPullback a b p v) : trivialKanFibrations b ↔ trivialKanFibrations (pullback.snd p v) := by
  rw [← sq.isoPullback_inv_snd]
  exact (MorphismProperty.cancel_left_of_respectsIso trivialKanFibrations sq.isoPullback.inv b).symm

/-- A base change preserves the vertex fiber condition. -/
theorem HasContractibleKanFibers.baseChange {p : X ⟶ S} (hp : HasContractibleKanFibers p) (t : T ⟶ S) :
    HasContractibleKanFibers (pullback.snd p t) := by
  intro v
  have sq := (IsPullback.of_hasPullback (pullback.snd p t) v).paste_horiz
    (IsPullback.of_hasPullback p t)
  exact (trivialKanFibrations_iff_pullback_snd sq).mpr (hp _)

/-- Precomposition with a trivial Kan fibration preserves the vertex fiber condition. -/
theorem HasContractibleKanFibers.precomp {p : X ⟶ S} (hp : HasContractibleKanFibers p) {f : Y ⟶ X}
    (hf : trivialKanFibrations f) : HasContractibleKanFibers (f ≫ p) := by
  intro v
  have w : f ≫ p = f ≫ p := rfl
  rw [← baseChangeMap_snd w v]
  exact trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations.of_isPullback (isPullback_baseChangeMap w v) hf) (hp v)

private theorem kanPoint {p : X ⟶ (Δ[0] : SSet.{u})} (h : trivialKanFibrations p) :
    X.KanComplex := by
  have := kanComplex_standardPoint.{u}
  have := fibration_of_isRightFibration_of_kanComplex p (isRightFibration_of_trivialKanFibrations h)
  exact isFibrant_of_fibration p

private theorem cancelPoint {f : X ⟶ Y} {p : Y ⟶ (Δ[0] : SSet.{u})}
    (hf : IsRightFibration f) (hp : trivialKanFibrations p)
    (hfp : trivialKanFibrations (f ≫ p)) : trivialKanFibrations f := by
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have := kanPoint hp
  have := kanPoint hfp
  have := fibration_of_isRightFibration_of_kanComplex f hf
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact rlp_monomorphisms_of_simplicialGeometricWeakEquivalences f
    (simplicialGeometricWeakEquivalences.of_postcomp f p
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hp)
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hfp))

-- Test a right fibration over any family of maps that covers the vertices
-- of the base. We will take T to be either a point or the interval.
private theorem ofCover {p : U ⟶ S} {q : V ⟶ S} {r : U ⟶ V}
    (w : r ≫ q = p) (hr : IsRightFibration r)
    (cover : ∀ v : (Δ[0] : SSet.{u}) ⟶ S, ∃ (t : T ⟶ S) (j : Δ[0] ⟶ T),
      j ≫ t = v ∧ trivialKanFibrations (baseChangeMap w t)) :
    trivialKanFibrations r := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  apply LeanFormalizations.Quasicategories.rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers
    r ((isRightFibration_iff_rightFibrations _).mp hr)
  intro v
  obtain ⟨t, j, hj, he⟩ := cover (v ≫ q)
  -- The fiber over v is also a fiber of the comparison over t.
  let z := pullback.lift v j hj.symm
  have sq := (IsPullback.of_hasPullback (baseChangeMap w t) z).paste_horiz
    (isPullback_baseChangeMap w t)
  rw [show z ≫ pullback.fst q t = v from pullback.lift_fst _ _ _] at sq
  have h := (trivialKanFibrations_iff_pullback_snd sq).mp (trivialKanFibrations.pullback_snd _ _ he)
  let e : (Δ[0] : SSet.{u}) ≅ ⊤_ SSet.{u} := stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  rw [← trivialKanFibrations_eq_rlp_monomorphisms,
    show terminal.from (pullback r v) = pullback.snd r v ≫ e.hom from terminal.hom_ext _ _]
  exact trivialKanFibrations.comp_mem _ _ h (trivialKanFibrations.of_isIso _)

/-- A right fibration between families with contractible Kan fibers is trivial. -/
theorem trivialKanFibrations_of_contractibleKanFibers {f : X ⟶ Y} {p : Y ⟶ S}
    (hf : IsRightFibration f) (hp : HasContractibleKanFibers p)
    (hfp : HasContractibleKanFibers (f ≫ p)) :
    trivialKanFibrations f := by
  have w : f ≫ p = f ≫ p := rfl
  refine ofCover (T := Δ[0]) w hf fun t ↦ ⟨t, 𝟙 _, Category.id_comp _, ?_⟩
  have hm := (isRightFibration_iff_rightFibrations _).mpr (rightFibrations.of_isPullback
    (isPullback_baseChangeMap w t) ((isRightFibration_iff_rightFibrations _).mp hf))
  exact cancelPoint hm (hp t) (by rw [baseChangeMap_snd]; exact hfp t)

/-! ### The incoming arrow criterion -/

/-- Fix a target object and an arrow into its image. The space of lifts
ending at the target is the corresponding strict fiber of the slice map. -/
@[expose] def HasContractibleLiftSpaces (p : X ⟶ S) : Prop :=
  ∀ x : (Δ[0] : SSet.{u}) ⟶ X, HasContractibleKanFibers (simplicialOvercategoryPostcomp x p)

private theorem HasContractibleLiftSpaces.change {p : X ⟶ S}
    (h : HasContractibleLiftSpaces p) {x : (Δ[0] : SSet.{u}) ⟶ X}
    {y : (Δ[0] : SSet.{u}) ⟶ S} (w : x ≫ p = y) :
    HasContractibleKanFibers (simplicialOvercategoryChange (r := y) x (𝟙 _) p (by rw [Category.id_comp, w])) := by
  subst y
  exact h x

/-- For a fixed last edge in the total space, the lifts of any triangle
form a contractible Kan complex. Restrict to the first edge of the triangle. -/
theorem HasContractibleLiftSpaces.triangles {p : X ⟶ S} [InnerFibration p]
    (h : HasContractibleLiftSpaces p) (e : (Δ[1] : SSet.{u}) ⟶ X) : HasContractibleKanFibers (simplicialOvercategoryPostcomp e p) := by
  let k := stdSimplex.δ.{u} (1 : Fin 2)
  have ht := trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_leftAnodyne
    k isLeftAnodyne_stdSimplex_δ_one e p
  have hx := h.change (Category.assoc k e p)
  have hp := hx.baseChange (simplicialOvercategoryRestrict (p := e ≫ p) (r := k ≫ e ≫ p) k rfl)
  rw [← simplicialOvercategoryRelativeComparison_snd k e p]
  exact hp.precomp ht

/-- Instead restrict triangles to their long edges. This is a right
fibration and both sides have contractible Kan fibers over base triangles. -/
theorem HasContractibleLiftSpaces.cartesian {p : X ⟶ S} [InnerFibration p]
    (h : HasContractibleLiftSpaces p) (e : (Δ[1] : SSet.{u}) ⟶ X) : IsCartesianEdge p e := by
  let k := stdSimplex.δ.{u} (0 : Fin 2)
  have hr := isRightFibration_simplicialOvercategoryRelativeComparison k e p
  have hx := h.change (Category.assoc k e p)
  have hp := hx.baseChange (simplicialOvercategoryRestrict (p := e ≫ p) (r := k ≫ e ≫ p) k rfl)
  refine trivialKanFibrations_of_contractibleKanFibers hr hp ?_
  rw [simplicialOvercategoryRelativeComparison_snd]
  exact h.triangles e

/-- The lift space has a point, giving an edge with the specified target. -/
theorem HasContractibleLiftSpaces.exists_lift {p : X ⟶ S} (h : HasContractibleLiftSpaces p)
    (f : (Δ[1] : SSet.{u}) ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ X)
    (w : x ≫ p = stdSimplex.δ 0 ≫ f) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ e = x ∧ e ≫ p = f := by
  let E := simplicialOvercategoryHomEquiv (x ≫ p) (Δ[0] : SSet.{u})
  let e := simplicialJoinStdIso.{u} 0 0
  have ht : simplicialJoinInr _ _ ≫ e.hom ≫ f = x ≫ p := by
    rw [← stdSimplex_δ_zero_joinStdIso_inv, Category.assoc, Iso.inv_hom_id_assoc, w]
  let a := E.symm ⟨e.hom ≫ f, ht⟩
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations (h x a)
  let b := s ≫ pullback.fst (simplicialOvercategoryPostcomp x p) a
  have hb : b ≫ simplicialOvercategoryPostcomp x p = a := by
    unfold b
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  let t := simplicialOvercategoryHomEquiv x Δ[0] b
  refine ⟨e.inv ≫ t.val, ?_, ?_⟩
  · rw [← Category.assoc, stdSimplex_δ_zero_joinStdIso_inv]
    exact t.property
  · have h' : t.val ≫ p = e.hom ≫ f :=
      (simplicialOvercategoryHomEquiv_postcomp x p b).symm.trans
        ((congrArg (fun z ↦ (E z).val) hb).trans (congrArg Subtype.val (E.apply_symm_apply _)))
    rw [Category.assoc, h', Iso.inv_hom_id_assoc]

/-- An inner fibration is a right fibration iff all incoming lift
spaces are contractible Kan complexes. -/
theorem isRightFibration_iff_hasContractibleLiftSpaces (p : X ⟶ S) [InnerFibration p] : IsRightFibration p ↔ HasContractibleLiftSpaces p := by
  constructor
  · intro h x t
    exact trivialKanFibrations.pullback_snd _ t
      (h.trivialKanFibrations_simplicialOvercategoryPostcomp_point x)
  · intro h
    refine (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).mpr
      ⟨⟨inferInstance, ?_⟩, h.cartesian⟩
    intro f x w
    obtain ⟨e, he, he'⟩ := h.exists_lift f x w
    exact ⟨e, he, he', h.cartesian e⟩

/-! ### Moving the test to a terminal fiber -/

/-- A right fibration between coCartesian families over the interval is
trivial if the two terminal fibers are contractible Kan complexes. -/
private theorem interval {p : U ⟶ Δ[1]} {q : V ⟶ Δ[1]} {r : U ⟶ V}
    (w : r ≫ q = p) (hr : IsRightFibration r)
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (hu : trivialKanFibrations (pullback.snd p (stdSimplex.δ (0 : Fin 2))))
    (hv : trivialKanFibrations (pullback.snd q (stdSimplex.δ (0 : Fin 2)))) :
    trivialKanFibrations r := by
  let t := stdSimplex.δ.{u} (0 : Fin 2)
  -- Both inclusions of terminal fibers are cofinal by smooth base change.
  have h₁ : HigherToposTheory.IsCofinal (pullback.fst p t) :=
    isCofinal_terminalEndpoint.of_isPullback_isCocartesianFibration
      (IsPullback.of_hasPullback p t).flip hp
  have h₂ : HigherToposTheory.IsCofinal (pullback.fst q t) :=
    isCofinal_terminalEndpoint.of_isPullback_isCocartesianFibration
      (IsPullback.of_hasPullback q t).flip hq
  have h₃ : IsRightFibration (baseChangeMap w t) :=
    (isRightFibration_iff_rightFibrations _).mpr (rightFibrations.of_isPullback
      (isPullback_baseChangeMap w t) ((isRightFibration_iff_rightFibrations _).mp hr))
  have h₄ : trivialKanFibrations (baseChangeMap w t) := by
    refine trivialKanFibrations_of_contractibleKanFibers h₃ (p := pullback.snd q t) ?_ ?_
    · exact fun v ↦ trivialKanFibrations.pullback_snd _ _ hv
    · rw [baseChangeMap_snd]
      exact fun v ↦ trivialKanFibrations.pullback_snd _ _ hu
  apply (isCofinal_iff_trivialKanFibrations_of_isRightFibration hr).mp
  apply (isCofinal_comp_iff h₁ r).mp
  rw [← baseChangeMap_fst w]
  exact (isCofinal_of_trivialKanFibrations h₄).comp h₂

/-- Pulling the family over an edge back to a vertex gives the same
fiber as pulling back directly to the image vertex. -/
private theorem endpoint (p : U ⟶ S) (t : (Δ[1] : SSet.{u}) ⟶ S) (i : Fin 2) :
    trivialKanFibrations (pullback.snd (pullback.snd p t) (stdSimplex.δ i)) ↔
      trivialKanFibrations (pullback.snd p (stdSimplex.δ i ≫ t)) :=
  trivialKanFibrations_iff_pullback_snd ((IsPullback.of_hasPullback (pullback.snd p t)
    (stdSimplex.δ i)).paste_horiz (IsPullback.of_hasPullback p t))

/-- Suppose both families are coCartesian along a chosen edge out of each
vertex and have contractible Kan fibers at its terminal vertex. Then a
right fibration between them is trivial. No compatible choice of edges
as the vertex varies is required. -/
theorem trivialKanFibrations_of_finalFibers {p : U ⟶ S} {q : V ⟶ S} {r : U ⟶ V}
    (w : r ≫ q = p) (hr : IsRightFibration r)
    (move : ∀ v : (Δ[0] : SSet.{u}) ⟶ S, ∃ t : (Δ[1] : SSet.{u}) ⟶ S,
      stdSimplex.δ 1 ≫ t = v ∧
      IsCocartesianFibration (pullback.snd p t) ∧
      IsCocartesianFibration (pullback.snd q t) ∧
      trivialKanFibrations (pullback.snd p (stdSimplex.δ 0 ≫ t)) ∧
      trivialKanFibrations (pullback.snd q (stdSimplex.δ 0 ≫ t))) :
    trivialKanFibrations r := by
  refine ofCover (T := Δ[1]) w hr fun v ↦ ?_
  obtain ⟨t, ht, hp, hq, hu, hv⟩ := move v
  have hb := (isRightFibration_iff_rightFibrations _).mpr (rightFibrations.of_isPullback
    (isPullback_baseChangeMap w t) ((isRightFibration_iff_rightFibrations _).mp hr))
  exact ⟨t, stdSimplex.δ 1, ht, interval (baseChangeMap_snd w t) hb hp hq
    ((endpoint p t 0).mpr hu) ((endpoint q t 0).mpr hv)⟩

end HigherAlgebra.Fibrations
