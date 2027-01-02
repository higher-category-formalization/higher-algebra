module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherAlgebra.Quasicategory.FunctorRestriction
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
import HigherAlgebra.MarkedSimplicialSet.EquivalenceMarking
import HigherAlgebra.Quasicategory.CartesianFiberRestriction
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter3.CatInfinityColimitTotalSpace
-- Uses private `flatMapOverInclusion_precomp`.
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import HigherToposTheory.Chapter3.OppositeDiagramNotation
import HigherToposTheory.Chapter5.ConesOnProducts
import HigherToposTheory.Chapter5.LeftKanExtensionComparison
import HigherToposTheory.Chapter5.PresentableRightLimitSections
import HigherToposTheory.Chapter6.CartesianSectionRelativeColimits
import HigherToposTheory.Chapter6.FiniteLimitCompletionOpposite
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
# Functors that invert coCartesian edges

Let `p : X ⟶ S` be a coCartesian fibration and `E` an ∞-category. This file studies the functors
`X ⟶ E` that send the `p`-coCartesian edges to equivalences (`InvertsCocartesianEdges`). The
following maps to `X` restrict equivalently to these functors:

* an equivalence of coCartesian fibrations over `S` (`restrictsEquivalently_of_over`);
* the inclusion of the fiber over a cofinal vertex of `S`
  (`restrictsEquivalently_of_cocartesianFiber`);
* the base change of `p` along a cofinal map (`restrictsEquivalently_of_isCofinal`);
* the inclusion of the part of `X` over `K` if `S` is the right cone on `K` and `p` is classified by
  a colimit diagram in `Cat_∞` (`restrictsEquivalently_of_colimitCone`).

In each case the map of the opposite Cartesian fibrations is an equivalence of marked simplicial
sets, and mapping into `E.op` gives the result.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open HigherAlgebra.Quasicategory HigherToposTheory HigherToposTheory.MarkedSSet
open HigherToposTheory.CocartesianSliceExponentials (isCocartesianEdge_iff_of_isPullback)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι
  categoricalEquivalences_restrictFunctors_of_opposite)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (IsLeftCofinal opEdgeMap opEdgeMap_comp
  oppositeUnderJoinSimplexIso oppositeUnderJoinSimplexIso_fixed)
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

/-- Every edge of `X.op` is the opposite of an edge of `X`. -/
private theorem opEdgeMap_surjective {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) :
    ∃ e' : (Δ[1] : SSet.{u}) ⟶ X, opEdgeMap e' = e := by
  refine ⟨opEdgeMap e ≫ opFunctorCompOpFunctorIso.hom.app X, ?_⟩
  rw [opEdgeMap_comp]
  exact (congrArg (opEdgeMap (opEdgeMap e) ≫ ·) (by ext d x; rfl)).trans
    (LeanFormalizations.Quasicategories.opEdgeMap_opEdgeMap_hom e)

/-- `opEdgeMap` preserves and reflects equivalence edges in a quasicategory. -/
private theorem isEquivalenceEdge_opEdgeMap_iff {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsEquivalenceEdge (opEdgeMap e) ↔ IsEquivalenceEdge e := by
  let : X.op.Quasicategory := quasicategory_op
  have hy : SSet.yonedaEquiv (opEdgeMap e) = opObjEquiv.symm (SSet.yonedaEquiv e) :=
    LeanFormalizations.Quasicategories.yonedaEquiv_map_op e
  constructor
  · intro h
    have h1 := (isEquivalenceEdge_iff_nonempty_invStruct (opEdgeMap e)).1 h
    rw [hy] at h1
    have h2 := LeanFormalizations.Quasicategories.nonempty_invStruct_op _ h1
    exact (isEquivalenceEdge_iff_nonempty_invStruct e).2
      (h2.map fun I ↦ (I.map (opFunctorCompOpFunctorIso.hom.app X)).ofEq rfl)
  · intro h
    have h1 := (isEquivalenceEdge_iff_nonempty_invStruct e).1 h
    have h2 := LeanFormalizations.Quasicategories.nonempty_invStruct_op _ h1
    rw [← hy] at h2
    exact (isEquivalenceEdge_iff_nonempty_invStruct (opEdgeMap e)).2 h2

/-! ### Functors that invert coCartesian edges -/

section Inverting

variable {X₁ X₂ S₁ S₂ E : SSet.{u}} [E.Quasicategory]

/-- The functor `F` sends the `p`-coCartesian edges to equivalences. -/
abbrev InvertsCocartesianEdges {X S E : SSet.{u}} (p : X ⟶ S) (F : X ⟶ E) : Prop :=
  ∀ e, IsCocartesianEdge p e → IsEquivalenceEdge (e ≫ F)

omit [E.Quasicategory] in
/-- A map that preserves coCartesian edges pulls back functors that invert them to functors that
invert them. -/
theorem InvertsCocartesianEdges.comp {p : X₁ ⟶ S₁} {q : X₂ ⟶ S₂} {φ : X₁ ⟶ X₂}
    (hφ : ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ φ)) {F : X₂ ⟶ E}
    (hF : InvertsCocartesianEdges q F) : InvertsCocartesianEdges p (φ ≫ F) :=
  fun e he ↦ by rw [← Category.assoc]; exact hF _ (hφ e he)

/-- The functor `F` sends the `p`-Cartesian edges to equivalences. -/
private abbrev InvertsCartesianEdges {X S E : SSet.{u}} (p : X ⟶ S) (F : X ⟶ E) : Prop :=
  ∀ e, IsCartesianEdge p e → IsEquivalenceEdge (e ≫ F)

private theorem restrict_mapOver {U₁ U₂ V : MarkedSSetOver (Δ[0] : SSet.{u})} (n : U₁ ⟶ U₂)
    (hn : categoricalEquivalences (flatMapOverPrecomp n V))
    (h : ∀ F, IsMapOver U₂ V F → IsMapOver U₁ V (n.left.hom ≫ F)) :
    categoricalEquivalences (restrictFunctors n.left.hom h) := by
  let e (U) : (flatMapOver U V : SSet.{u}) ≅ (functorSubcategory _ _ (IsMapOver U V) : SSet.{u}) :=
    flatMapOverFullSubcategoryIso U V
  have he (U) : (e U).hom ≫ (functorSubcategory _ _ (IsMapOver U V)).ι = flatMapOverInclusion U V :=
    flatMapOverFullSubcategoryIso_hom_ι U V
  refine categoricalEquivalences.of_precomp (e U₂).hom _ (categoricalEquivalences.of_isIso _) ?_
  have : (e U₂).hom ≫ restrictFunctors n.left.hom h = flatMapOverPrecomp n V ≫ (e U₁).hom := by
    refine (cancel_mono (functorSubcategory _ _ (IsMapOver U₁ V)).ι).1 ?_
    rw [Category.assoc, Category.assoc, restrictFunctors_ι, he, flatMapOverInclusion_precomp,
      ← he, Category.assoc]
  rw [this]
  exact categoricalEquivalences.comp_mem _ _ hn (categoricalEquivalences.of_isIso _)

/-- Restriction along an equivalence of naturally marked simplicial sets is an equivalence on the
functors that invert the Cartesian edges. -/
private theorem restrict_cartesian {p₁ : X₁ ⟶ S₁} {p₂ : X₂ ⟶ S₂} (hp₁ : IsCartesianFibration p₁)
    (hp₂ : IsCartesianFibration p₂) (m : natural p₁ hp₁ ⟶ natural p₂ hp₂)
    (hm : absoluteCartesianEquivalences m) {f : X₁ ⟶ X₂} (hf : m.hom = f)
    (h : ∀ F : X₂ ⟶ E, InvertsCartesianEdges p₂ F → InvertsCartesianEdges p₁ (f ≫ F)) :
    categoricalEquivalences (restrictFunctors f h) := by
  subst hf
  let V := MarkedSSetOver.mk (naturalQuasicategory E) (stdSimplex.isTerminalObj₀.from E)
  let U₁ := overPointFunctor.obj (natural p₁ hp₁)
  let U₂ := overPointFunctor.obj (natural p₂ hp₂)
  let n : U₁ ⟶ U₂ := overPointFunctor.map m
  have hP {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p) :
      InvertsCartesianEdges (E := E) p = IsMapOver (overPointFunctor.obj (natural p hp)) V := by
    funext F
    refine propext ⟨fun hF ↦ ⟨stdSimplex.isTerminalObj₀.hom_ext _ _, fun e he ↦ ?_⟩,
      fun hF e he ↦ ?_⟩
    · exact (mem_naturalQuasicategory_marked_iff _).2
        ((isEquivalenceEdge_iff_nonempty_invStruct _).1 (hF e he))
    · exact (isEquivalenceEdge_iff_nonempty_invStruct _).2
        ((mem_naturalQuasicategory_marked_iff _).1 (hF.2 e he))
  have key {P : (X₂ ⟶ E) → Prop} {Q : (X₁ ⟶ E) → Prop} (hP : P = IsMapOver U₂ V)
      (hQ : Q = IsMapOver U₁ V) (h : ∀ F, P F → Q (m.hom ≫ F)) :
      categoricalEquivalences (restrictFunctors m.hom h) := by
    subst hP hQ
    exact restrict_mapOver (V := V) n
      (hm _ (isCartesianFibration_toPoint E)).categoricalEquivalences h
  exact key (hP hp₂) (hP hp₁) h

private theorem inverts_iff_op {X S T : SSet.{u}} {p : X ⟶ S} {p' : X.op ⟶ T}
    (hp : ∀ e, IsCocartesianEdge p e ↔ IsCartesianEdge p' (opEdgeMap e)) (F : X ⟶ E) :
    InvertsCocartesianEdges p F ↔ InvertsCartesianEdges p' (opFunctor.map F) := by
  have : E.op.Quasicategory := quasicategory_op
  refine ⟨fun hF e he ↦ ?_, fun hF e he ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := opEdgeMap_surjective e
    rw [← opEdgeMap_comp, isEquivalenceEdge_opEdgeMap_iff]
    exact hF e ((hp e).2 he)
  · rw [← isEquivalenceEdge_opEdgeMap_iff, opEdgeMap_comp]
    exact hF _ ((hp e).1 he)

/-- The opposite of `restrict_cartesian`. The fibrations over `S₁` and `S₂` may differ from the
opposites of `p₁` and `p₂` as long as they have the same Cartesian edges. -/
private theorem restrict_of_marked {T₁ T₂ : SSet.{u}} {p₁ : X₁ ⟶ S₁} {p₂ : X₂ ⟶ S₂}
    {p₁' : X₁.op ⟶ T₁} {p₂' : X₂.op ⟶ T₂} (hp₁ : IsCartesianFibration p₁')
    (hp₂ : IsCartesianFibration p₂')
    (h₁ : ∀ e, IsCocartesianEdge p₁ e ↔ IsCartesianEdge p₁' (opEdgeMap e))
    (h₂ : ∀ e, IsCocartesianEdge p₂ e ↔ IsCartesianEdge p₂' (opEdgeMap e))
    {f : X₁ ⟶ X₂} (m : natural p₁' hp₁ ⟶ natural p₂' hp₂) (hm : absoluteCartesianEquivalences m)
    (hf : m.hom = opFunctor.map f)
    (h : ∀ F : X₂ ⟶ E, InvertsCocartesianEdges p₂ F → InvertsCocartesianEdges p₁ (f ≫ F)) :
    categoricalEquivalences (restrictFunctors f h) := by
  have : E.op.Quasicategory := quasicategory_op
  refine categoricalEquivalences_restrictFunctors_of_opposite f (inverts_iff_op h₂)
    (inverts_iff_op h₁) h (fun F hF e he ↦ ?_) (restrict_cartesian hp₁ hp₂ m hm hf _)
  rw [← Category.assoc, ← hf]
  exact hF _ (m.map_mem he)

variable {S : SSet.{u}} {p₁ : X₁ ⟶ S} {p₂ : X₂ ⟶ S}

/-- If the opposites of two maps to `S` are equivalent Cartesian fibrations over `S.op`, then the
two maps are related by an equivalence over `S` that preserves coCartesian edges. -/
theorem exists_equivalence_over_of_op (heq : CartesianFibrationsEquivalent (opFunctor.map p₁)
      (opFunctor.map p₂)) :
    ∃ f : X₁ ⟶ X₂, f ≫ p₂ = p₁ ∧ categoricalEquivalences f ∧
      ∀ e, IsCocartesianEdge p₁ e → IsCocartesianEdge p₂ (e ≫ f) := by
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  obtain ⟨g, hg, hgc, hge⟩ := heq
  obtain ⟨f, rfl⟩ := opFunctor.map_surjective g
  refine ⟨f, opFunctor.map_injective ((opFunctor.map_comp _ _).trans hg),
    (categoricalEquivalences_op_iff f).1 hge.categoricalEquivalences, fun e he ↦ ?_⟩
  change IsCartesianEdge _ (opEdgeMap (e ≫ f))
  rw [opEdgeMap_comp]
  exact hgc _ he

/-- An equivalence of coCartesian fibrations over a common base restricts equivalently to the
functors that invert the coCartesian edges. -/
theorem restrictsEquivalently_of_over (hp₁ : IsCocartesianFibration p₁)
    (hp₂ : IsCocartesianFibration p₂) {f : X₁ ⟶ X₂} (w : f ≫ p₂ = p₁)
    (hf : categoricalEquivalences f)
    (hfc : ∀ e, IsCocartesianEdge p₁ e → IsCocartesianEdge p₂ (e ≫ f)) :
    RestrictsEquivalently (E := E) f (InvertsCocartesianEdges p₂) (InvertsCocartesianEdges p₁) := by
  refine ⟨fun _ hF ↦ hF.comp hfc, ?_⟩
  have w' : opFunctor.map f ≫ opFunctor.map p₂ = opFunctor.map p₁ := by
    rw [← opFunctor.map_comp, w]
  have hc : ∀ e, IsCartesianEdge (opFunctor.map p₁) e →
      IsCartesianEdge (opFunctor.map p₂) (e ≫ opFunctor.map f) := fun e he ↦ by
    obtain ⟨e, rfl⟩ := opEdgeMap_surjective e
    rw [← opEdgeMap_comp]
    exact hfc e he
  exact restrict_of_marked hp₁ hp₂ (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
    ((naturalOverHomEquiv hp₁ hp₂).symm ⟨Over.homMk _ w', hc⟩).left
    (absoluteCartesianEquivalences_left_of_isCartesianEquivalence
      (((cartesianFibrationEquivalence_tfae hp₁ hp₂ _ w' hc).out 1 3).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          ((categoricalEquivalences_op_iff f).2 hf)))) rfl _

private theorem isLeftCofinal_op_point {S : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ S}
    (hv : IsCofinal v) : IsLeftCofinal ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map v) := by
  rw [isLeftCofinal_iff_isCofinal_opFunctor]
  let e : (Δ[0] : SSet.{u}).op.op ⟶ Δ[0] := opFunctorCompOpFunctorIso.hom.app Δ[0]
  have h : opFunctor.map ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map v) =
      ((opFunctor.map (stdSimplex.opIso ⦋0⦌).inv ≫ e) ≫ v) ≫
        opFunctorCompOpFunctorIso.inv.app S := by
    ext d x; rfl
  rw [h]
  have : IsIso e := inferInstanceAs (IsIso (opFunctorCompOpFunctorIso.hom.app _))
  exact ((isCofinal_of_isIso _).comp hv).comp (isCofinal_of_isIso _)

/-- Let `p` be a coCartesian fibration. The inclusion of the fiber over a cofinal vertex restricts
equivalently to the functors that invert the coCartesian edges. Here one may impose any condition
`R` on the restriction to the fiber. -/
theorem restrictsEquivalently_of_cocartesianFiber {X A S E : SSet.{u}} [E.Quasicategory]
    {i : A ⟶ X} {p : X ⟶ S} {q : A ⟶ Δ[0]} {v : (Δ[0] : SSet.{u}) ⟶ S}
    (h : IsPullback i q p v) (hp : IsCocartesianFibration p) (hv : IsCofinal v)
    (R : (A ⟶ E) → Prop) :
    RestrictsEquivalently i (fun F ↦ InvertsCocartesianEdges p F ∧ R (i ≫ F)) R := by
  refine ⟨fun _ hF ↦ hF.2, ?_⟩
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have : E.op.Quasicategory := quasicategory_op
  have h' : IsPullback (opFunctor.map i) (stdSimplex.isTerminalObj₀.from _) (opFunctor.map p)
      ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map v) :=
    (h.map opFunctor).of_iso (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
      (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) (by simp)
  let R' (G : A.op ⟶ E.op) : Prop := ∃ F, opFunctor.map F = G ∧ R F
  have hR' (F : A ⟶ E) : R F ↔ R' (opFunctor.map F) :=
    ⟨fun hF ↦ ⟨F, rfl, hF⟩, fun ⟨G, hG, hF⟩ ↦ opFunctor.map_injective hG ▸ hF⟩
  refine categoricalEquivalences_restrictFunctors_of_opposite i (fun F ↦ ?_) hR' _ _
    (categoricalEquivalences_of_trivialKanFibrations'
      (trivialKanFibrations_restrictFunctors_of_cartesianFiber h' hp ?_ R'))
  · rw [hR', opFunctor.map_comp]
    exact and_congr_left' (inverts_iff_op (fun _ ↦ Iff.rfl) F)
  · exact isLeftCofinal_op_point hv

private instance : PreservesLimits SSet.opFunctor.{u} :=
  SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits

/-- The base change of a coCartesian fibration along a cofinal map restricts equivalently to the
functors that invert the coCartesian edges. -/
theorem restrictsEquivalently_of_isCofinal {X X' S S' E : SSet.{u}} [E.Quasicategory]
    {i : X' ⟶ X} {q : X' ⟶ S'} {p : X ⟶ S} {j : S' ⟶ S} (h : IsPullback i q p j)
    (hp : IsCocartesianFibration p) (hj : IsCofinal j) :
    RestrictsEquivalently (E := E) i (InvertsCocartesianEdges p) (InvertsCocartesianEdges q) := by
  refine ⟨fun _ hF ↦ hF.comp fun e ↦ (isCocartesianEdge_iff_of_isPullback hp h e).1,
    ?_⟩
  have hj' : IsLeftCofinal (opFunctor.map j) := by
    rw [isLeftCofinal_iff_isCofinal_opFunctor]
    have heq : opFunctor.map (opFunctor.map j) =
        opFunctorCompOpFunctorIso.hom.app S' ≫ j ≫ opFunctorCompOpFunctorIso.inv.app S := by
      ext d x; rfl
    rw [heq]
    exact (isCofinal_of_isIso _).comp (hj.comp (isCofinal_of_isIso _))
  exact restrict_of_marked (isCartesianFibration_of_isPullback (h.map opFunctor) hp) hp
    (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) _
    (absoluteCartesianEquivalences_naturalBaseChangeMap_of_isLeftCofinal (h.map opFunctor) hp hj')
    rfl _

end Inverting

/-! ### The base of a colimit cone -/

private theorem eq_id_of_diagram_comp {J : SSet.{u}}
    (α : simplicialRightCone J ⟶ simplicialRightCone J)
    [IsIso α] (h : simplicialRightConeDiagram.app J ≫ α = simplicialRightConeDiagram.app J) :
    α = 𝟙 _ := by
  let i : J ⟶ simplicialRightCone J := simplicialJoinInl J Δ[0]
  let p : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone J := simplicialJoinInr J Δ[0]
  have hp : p ≫ α = p := by
    rcases simplicialJoin_vertex_mem_range J Δ[0] (SSet.yonedaEquiv (p ≫ α)) with ⟨j, hj⟩ | ⟨v, hv⟩
    · have h' : SSet.const j ≫ i = p := by
        rw [← cancel_mono α, Category.assoc, show i ≫ α = i from h]
        refine SSet.yonedaEquiv.injective (Eq.trans ?_ hj)
        exact (SSet.yonedaEquiv_comp _ _).trans (congrArg (i.app _) (SSet.yonedaEquiv_const j))
      exact absurd h' (IsRightConeInclusion.comp_diagram_ne_point J _)
    · refine SSet.yonedaEquiv.injective (hv.symm.trans ?_)
      exact congrArg (p.app _) (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  have hk (f : (Δ[0] : SSet.{u}) ⟶ Δ[0]) : f ≫ p = p := by
    rw [stdSimplex.isTerminalObj₀.hom_ext f (𝟙 _), Category.id_comp]
  exact simplicialJoin_hom_rightCone_ext (h.trans (Category.comp_id _).symm)
    (hp.trans (hk _).symm) ((Category.comp_id _).trans (hk _).symm)

/-- The opposite of a right cone is the left cone on the opposite. -/
private noncomputable def rightConeOpIso (K : SSet.{u}) :
    (simplicialRightCone K).op ≅ simplicialLeftCone K.op :=
  oppositeUnderJoinSimplexIso K ⦋0⦌

private theorem map_diagram_rightConeOpIso (K : SSet.{u}) :
    opFunctor.map (simplicialRightConeDiagram.app K) ≫ (rightConeOpIso K).hom =
      simplicialLeftConeDiagram.app K.op :=
  oppositeUnderJoinSimplexIso_fixed K ⦋0⦌

/-- The isomorphism `rightConeOpIso` is compatible with the lift to the next universe. -/
private theorem uliftLeftConeIso_op (S : SSet.{u}) :
    (uliftLeftConeIso.{u, u + 1} S.op).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (rightConeOpIso S).inv ≫
        opFunctor.map (uliftRightConeIso.{u, u + 1} S).hom =
      (rightConeOpIso ((SSet.uliftFunctor.{u + 1, u}).obj S)).inv := by
  have : SSet.opFunctor.{u + 1}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let L := SSet.uliftFunctor.{u + 1, u}
  let v : simplicialLeftCone (L.obj S).op ≅ L.obj (simplicialLeftCone S.op) :=
    (uliftLeftConeIso.{u, u + 1} S.op).symm
  let m : simplicialLeftCone (L.obj S).op ≅ (simplicialRightCone (L.obj S)).op :=
    v ≪≫ L.mapIso (rightConeOpIso S).symm ≪≫
      opFunctor.mapIso (uliftRightConeIso.{u, u + 1} S)
  obtain ⟨α, hα⟩ := opFunctor.map_surjective ((rightConeOpIso (L.obj S)).hom ≫ m.hom)
  have : IsIso (opFunctor.map α) := hα ▸ inferInstance
  have : IsIso α := isIso_of_reflects_iso α opFunctor
  have h₁ : simplicialLeftConeDiagram.app (L.obj S).op ≫ v.hom =
      L.map (simplicialLeftConeDiagram.app S.op) := uliftLeftConeIso_diagram S.op
  have h₂ : L.map (simplicialLeftConeDiagram.app S.op) ≫ L.map (rightConeOpIso S).inv =
      opFunctor.map (L.map (simplicialRightConeDiagram.app S)) := by
    rw [← L.map_comp, ← map_diagram_rightConeOpIso, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    rfl
  have hl : simplicialRightConeDiagram.app (L.obj S) ≫ α = simplicialRightConeDiagram.app _ := by
    refine opFunctor.map_injective ?_
    rw [opFunctor.map_comp, hα, ← Category.assoc, map_diagram_rightConeOpIso]
    change simplicialLeftConeDiagram.app (L.obj S).op ≫ v.hom ≫ L.map (rightConeOpIso S).inv ≫
      opFunctor.map (uliftRightConeIso.{u, u + 1} S).hom = _
    rw [reassoc_of% h₁]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
    refine (opFunctor.map_comp _ _).symm.trans (congrArg opFunctor.map ?_)
    exact (Iso.comp_inv_eq _).1 (uliftRightConeIso_diagram.{u, u + 1} S) |>.symm
  rw [eq_id_of_diagram_comp α hl, opFunctor.map_id] at hα
  exact ((Iso.eq_inv_comp _).2 hα.symm).trans (Category.comp_id _)

/-- Let `p` be a coCartesian fibration over `S ⋆ Δ⁰` that is classified by a colimit diagram in
`Cat_∞`. The inclusion of the part of `p` over `S` restricts equivalently to the functors that
invert the coCartesian edges. -/
theorem restrictsEquivalently_of_colimitCone {S W₀ W E : SSet.{u}} [E.Quasicategory]
    {p : W₀ ⟶ simplicialRightCone S} {q : W ⟶ S} {i : W ⟶ W₀}
    (hpb : IsPullback i q p (simplicialRightConeDiagram.app S))
    {c : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj S) ⟶ catInfinity.{u}}
    (hc : IsColimitDiagram c)
    (hp : ClassifiesCocartesianFibration p ((uliftRightConeIso.{u, u + 1} S).hom ≫ c)) :
    RestrictsEquivalently (E := E) i (InvertsCocartesianEdges p) (InvertsCocartesianEdges q) := by
  refine ⟨fun _ hF ↦ hF.comp fun e ↦ (isCocartesianEdge_iff_of_isPullback hp.1 hpb e).1,
    ?_⟩
  have : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let p' : W₀.op ⟶ simplicialLeftCone S.op := opFunctor.map p ≫ (rightConeOpIso S).hom
  have hp' : IsPullback (𝟙 W₀.op) p' (opFunctor.map p) (rightConeOpIso S).inv :=
    IsPullback.of_horiz_isIso ⟨by simp [p']⟩
  have hcart : IsCartesianFibration p' := isCartesianFibration_of_isPullback hp' hp.1
  have hpb' : IsPullback (opFunctor.map i) (opFunctor.map q) p'
      (simplicialLeftConeDiagram.app S.op) :=
    (hpb.map opFunctor).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (rightConeOpIso S)
      (by simp) (by simp) (by simp [p']) (by simpa using map_diagram_rightConeOpIso S)
  refine restrict_of_marked (p₂' := p') (isCocartesianFibration_of_isPullback hpb hp.1) hcart
    (fun _ ↦ Iff.rfl) (fun e ↦ ?_) (naturalBaseChangeMap hpb' hcart)
    ((classifierLeftConeIsLimit_iff_absoluteCartesianEquivalences_of_isPullback hpb' hcart _
      (hp.2.of_isPullback hp')).1 ?_) rfl _
  · change IsCartesianEdge _ _ ↔ _
    simpa using (IsCartesianFibration.isCartesianEdge_iff_of_isPullback hp.1 hp' (opEdgeMap e)).symm
  · have hc' := (isLimitDiagram_comp_iso_iff catInfinity.oppositeIso _).2
      ((isColimitDiagram_iff_isLimitDiagram_opposite _).1
        ((isColimitDiagram_comp_iff_of_categoricalEquivalences
          catInfinityOpposite_equivalence c).2 hc))
    refine Eq.mp (congrArg IsLimitDiagram (Eq.symm ?_)) hc'
    change (uliftLeftConeIso.{u, u + 1} S.op).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (rightConeOpIso S).inv ≫
        opFunctor.map ((uliftRightConeIso.{u, u + 1} S).hom ≫ c ≫ catInfinityOpposite) ≫
          catInfinity.oppositeIso.hom =
      ((rightConeOpIso _).inv ≫ opFunctor.map (c ≫ catInfinityOpposite)) ≫
        catInfinity.oppositeIso.hom
    rw [← uliftLeftConeIso_op, opFunctor.map_comp]
    rfl

/-- Let `T` be transport along the edge `e` of a coCartesian fibration `q`. If `F` inverts the
coCartesian edges, then the restrictions of `F` to the fibers are compatible with `T`. -/
theorem areHomotopic_fiber_of_isEdgeTransport {W B E : SSet.{u}} [E.Quasicategory]
    {q : W ⟶ B} {b₀ b₁ : B _⦋0⦌} {e : Edge b₀ b₁}
    {T : strictFiber q b₀ ⟶ strictFiber q b₁} {H : strictFiber q b₀ ⊗ Δ[1] ⟶ W}
    (hT : IsEdgeTransport q e T H) {F : W ⟶ E}
    (hF : InvertsCocartesianEdges q F) :
    AreHomotopic (pullback.fst q (SSet.const b₀) ≫ F)
      (T ≫ pullback.fst q (SSet.const b₁) ≫ F) := by
  have h := LeftKanExtensionComparison.areHomotopic_of_forall_isIsoAt (H := H ≫ F) fun x ↦ by
    change IsEquivalenceEdge (_ ≫ H ≫ F)
    rw [← Category.assoc]
    exact hF _ (hT.isCocartesianEdge x)
  rwa [← Category.assoc, ← Category.assoc, hT.ι₀_comp, hT.ι₁_comp, Category.assoc] at h

end HigherAlgebra.Fibrations
