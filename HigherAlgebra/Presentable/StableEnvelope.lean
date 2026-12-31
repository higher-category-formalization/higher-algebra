module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter5.PresentableFibrations
public import LeanFormalizations.Quasicategories.StableQuasicategories
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter6.ToposSectionProperties

/-!
# Stable envelopes of presentable ∞-categories and presentable fibrations

This module implements the notions of stable envelope of a presentable ∞-category and of a
presentable fibration from [HA Definition 7.3.1.1](https://www.math.ias.edu/~lurie/papers/HA.pdf)
and proves their comparison over the terminal simplex `Δ[0]` (HA Remark 7.3.1.2).

Key results:
- `isStableEnvelope_iff_of_arrowIso`: invariance of `IsStableEnvelope` under arrow isomorphisms.
- `isCartesianEdge_comp_toPoint`: every functor between quasicategories preserves Cartesian edges
  over `Δ[0]`, since Cartesian edges over a Kan base are precisely equivalences.
- `isStableEnvelope_iff_isStableEnvelopeOfFibration_toPoint`: a functor `u : C' ⟶ C` between
  quasicategories is a stable envelope of `C` if and only if it is a stable envelope of the
  terminal projection `C ⟶ Δ[0]`.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open HigherToposTheory.PresentableFibrations
  (IsPresentableFibration isPresentableFibration_toPoint_iff strictFiber)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (IsStableQuasicategory)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Presentable

/-- The full subcategory `Fun^R(E, C)` of `Fun(E, C)` spanned by functors admitting a left
adjoint. -/
abbrev rightAdjointFunctors (E C : SSet.{u + 1}) : ((ihom E).obj C).Subcomplex :=
  fullSubcategory ((ihom E).obj C) fun F ↦
    ∃ L : C ⟶ E, IsQuasicategoryLeftAdjoint L
      ((functionSpaceVertexEquiv E C).symm (HomotopyCategory.objEquiv F))

/-- **Higher Algebra, Definition 7.3.1.1 (part 1).** A categorical fibration `u : C' ⟶ C` is a
stable envelope of `C` if `C'` is stable and presentable, `u` admits a left adjoint, and for every
presentable stable ∞-category `E`, postcomposition with `u` induces a categorical equivalence
`Fun^R(E, C') ⟶ Fun^R(E, C)`. -/
@[expose] def IsStableEnvelope (C : SSet.{u + 1}) {C' : SSet.{u + 1}} (u : C' ⟶ C) : Prop :=
  IsCategoricalFibration u ∧
  IsStableQuasicategory C' ∧
  IsPresentableQuasicategory.{u, u + 1} C' ∧
  (∃ L : C ⟶ C', IsQuasicategoryLeftAdjoint L u) ∧
  ∀ (E : SSet.{u + 1}) [E.Quasicategory],
    IsPresentableQuasicategory.{u, u + 1} E → IsStableQuasicategory E →
    ∃ φ : (rightAdjointFunctors E C' : SSet.{u + 1}) ⟶ (rightAdjointFunctors E C : SSet.{u + 1}),
      φ ≫ (rightAdjointFunctors E C).ι = (rightAdjointFunctors E C').ι ≫ (ihom E).map u ∧
      SSet.categoricalEquivalences φ

/-- **Higher Algebra, Definition 7.3.1.1 (part 2).** For a map `p : C ⟶ D`, a categorical
fibration `u : C' ⟶ C` is a stable envelope of `p` if `u ≫ p` is a presentable fibration,
`u` preserves Cartesian edges, and for every vertex `d` of `D`, the induced map on strict fibers
`C'_d ⟶ C_d` is a stable envelope of `C_d`. -/
@[expose] def IsStableEnvelopeOfFibration {C D : SSet.{u + 1}} (p : C ⟶ D) {C' : SSet.{u + 1}}
    (u : C' ⟶ C) : Prop :=
  IsCategoricalFibration u ∧
  IsPresentableFibration.{u, u + 1} (u ≫ p) ∧
  (∀ e : (Δ[1] : SSet.{u + 1}) ⟶ C',
    IsCartesianEdge (u ≫ p) e → IsCartesianEdge p (e ≫ u)) ∧
  ∀ d : D _⦋0⦌,
    let C'd : SSet.{u + 1} := strictFiber (u ≫ p) d
    let Cd : SSet.{u + 1} := strictFiber p d
    let ud : C'd ⟶ Cd :=
      pullback.lift (pullback.fst _ _ ≫ u) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition])
    IsStableEnvelope Cd ud

/-- The strict fiber of any map `q : X ⟶ Δ[0]` over a vertex `d` of `Δ[0]` is isomorphic to `X`
via the first pullback projection. -/
@[expose] noncomputable def strictFiberToPointIso {X : SSet.{v}} (q : X ⟶ (Δ[0] : SSet.{v}))
    (d : (Δ[0] : SSet.{v}) _⦋0⦌) : strictFiber q d ≅ X where
  hom := pullback.fst q (SSet.const d)
  inv := pullback.lift (𝟙 X) q (stdSimplex.isTerminalObj₀.hom_ext _ _)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by simp

@[simp]
theorem strictFiberToPointIso_hom {X : SSet.{v}} (q : X ⟶ (Δ[0] : SSet.{v}))
    (d : (Δ[0] : SSet.{v}) _⦋0⦌) :
    (strictFiberToPointIso q d).hom = pullback.fst q (SSet.const d) := rfl

private theorem isCategoricalFibration_of_arrowIso {C₁ C'₁ C₂ C'₂ : SSet.{v}}
    {u₁ : C'₁ ⟶ C₁} {u₂ : C'₂ ⟶ C₂} (e' : C'₁ ≅ C'₂) (e : C₁ ≅ C₂)
    (h : u₁ ≫ e.hom = e'.hom ≫ u₂) (hu₁ : IsCategoricalFibration u₁) :
    IsCategoricalFibration u₂ := by
  intro A B i _ hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hinv : e'.inv ≫ u₁ = u₂ ≫ e.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have sq₁ : CommSq (f ≫ e'.inv) i u₁ (g ≫ e.inv) := ⟨by
    rw [Category.assoc, hinv, ← Category.assoc, sq.w, Category.assoc]⟩
  obtain ⟨l⟩ := ((hu₁ i hi).sq_hasLift sq₁).exists_lift
  refine CommSq.HasLift.mk' ⟨l.l ≫ e'.hom, ?_, ?_⟩
  · rw [← Category.assoc, l.fac_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rw [Category.assoc, ← h, ← Category.assoc, l.fac_right, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

private theorem isStableQuasicategory_iff_of_categoricalEquivalences {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : SSet.categoricalEquivalences F) :
    IsStableQuasicategory C ↔ IsStableQuasicategory D :=
  (HigherAlgebra.Stable.isStable_iff_isStableQuasicategory (C := C)).symm.trans
    ((HigherAlgebra.Stable.isStable_iff_of_categoricalEquivalences hF).trans
      (HigherAlgebra.Stable.isStable_iff_isStableQuasicategory (C := D)))

private theorem exists_leftAdjoint_of_arrowIso {C₁ C'₁ C₂ C'₂ : SSet.{v}}
    [C₁.Quasicategory] [C'₁.Quasicategory] [C₂.Quasicategory] [C'₂.Quasicategory]
    {u₁ : C'₁ ⟶ C₁} {u₂ : C'₂ ⟶ C₂} (e' : C'₁ ≅ C'₂) (e : C₁ ≅ C₂)
    (h : u₁ ≫ e.hom = e'.hom ≫ u₂)
    (hL : ∃ L : C₁ ⟶ C'₁, IsQuasicategoryLeftAdjoint L u₁) :
    ∃ L : C₂ ⟶ C'₂, IsQuasicategoryLeftAdjoint L u₂ := by
  obtain ⟨L₁, hL₁⟩ := hL
  refine ⟨e.inv ≫ L₁ ≫ e'.hom, hL₁.of_endpointIso e.symm e'.symm ?_ ?_⟩
  · simp [Category.assoc]
  · change e'.inv ≫ u₁ = u₂ ≫ e.inv
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem mem_rightAdjointFunctors_post {E C₁ C₂ : SSet.{u + 1}}
    [E.Quasicategory] [C₁.Quasicategory] [C₂.Quasicategory] (e : C₁ ≅ C₂)
    {x : ((ihom E).obj C₁) _⦋0⦌}
    (hx : ∃ L : C₁ ⟶ E, IsQuasicategoryLeftAdjoint L
      ((functionSpaceVertexEquiv E C₁).symm x)) :
    ∃ L : C₂ ⟶ E, IsQuasicategoryLeftAdjoint L
      ((functionSpaceVertexEquiv E C₂).symm (((ihom E).map e.hom).app (op ⦋0⦌) x)) := by
  obtain ⟨L, hL⟩ := hx
  let R : E ⟶ C₁ := (functionSpaceVertexEquiv E C₁).symm x
  have hR : (functionSpaceVertexEquiv E C₂).symm (((ihom E).map e.hom).app (op ⦋0⦌) x) =
      R ≫ e.hom := by
    apply (functionSpaceVertexEquiv E C₂).injective
    rw [Equiv.apply_symm_apply, ← SSet.functionSpaceVertexEquiv_post]
    simp [R]
  rw [hR]
  exact ⟨e.inv ≫ L, hL.of_endpointIso e.symm (Iso.refl E) (by simp) (by simp [R])⟩

private noncomputable def rightAdjointFunctorsMapIso (E : SSet.{u + 1}) [E.Quasicategory]
    {C₁ C₂ : SSet.{u + 1}} [C₁.Quasicategory] [C₂.Quasicategory] (e : C₁ ≅ C₂) :
    (rightAdjointFunctors E C₁ : SSet.{u + 1}) ≅ (rightAdjointFunctors E C₂ : SSet.{u + 1}) := by
  have hf := range_le_fullSubcategory_of_vertices
    (fun F ↦ ∃ L : C₂ ⟶ E, IsQuasicategoryLeftAdjoint L
      ((functionSpaceVertexEquiv E C₂).symm (HomotopyCategory.objEquiv F)))
    ((rightAdjointFunctors E C₁).ι ≫ (ihom E).map e.hom) fun x ↦
      mem_rightAdjointFunctors_post e ((mem_fullSubcategory_obj_zero _ _).1 x.2)
  have hg := range_le_fullSubcategory_of_vertices
    (fun F ↦ ∃ L : C₁ ⟶ E, IsQuasicategoryLeftAdjoint L
      ((functionSpaceVertexEquiv E C₁).symm (HomotopyCategory.objEquiv F)))
    ((rightAdjointFunctors E C₂).ι ≫ (ihom E).map e.inv) fun y ↦
      mem_rightAdjointFunctors_post e.symm ((mem_fullSubcategory_obj_zero _ _).1 y.2)
  refine ⟨SSet.Subcomplex.lift _ hf, SSet.Subcomplex.lift _ hg, ?_, ?_⟩
  · rw [← cancel_mono (rightAdjointFunctors E C₁).ι]
    simp [← Functor.map_comp]
  · rw [← cancel_mono (rightAdjointFunctors E C₂).ι]
    simp [← Functor.map_comp]

private theorem rightAdjointFunctorsMapIso_hom_ι (E : SSet.{u + 1}) [E.Quasicategory]
    {C₁ C₂ : SSet.{u + 1}} [C₁.Quasicategory] [C₂.Quasicategory] (e : C₁ ≅ C₂) :
    (rightAdjointFunctorsMapIso E e).hom ≫ (rightAdjointFunctors E C₂).ι =
      (rightAdjointFunctors E C₁).ι ≫ (ihom E).map e.hom := by
  simp [rightAdjointFunctorsMapIso]

private theorem rightAdjointFunctorsMapIso_inv_ι (E : SSet.{u + 1}) [E.Quasicategory]
    {C₁ C₂ : SSet.{u + 1}} [C₁.Quasicategory] [C₂.Quasicategory] (e : C₁ ≅ C₂) :
    (rightAdjointFunctorsMapIso E e).inv ≫ (rightAdjointFunctors E C₁).ι =
      (rightAdjointFunctors E C₂).ι ≫ (ihom E).map e.inv := by
  simp [rightAdjointFunctorsMapIso]

private theorem isStableEnvelope_of_arrowIso {C₁ C'₁ C₂ C'₂ : SSet.{u + 1}}
    [C₁.Quasicategory] [C'₁.Quasicategory] [C₂.Quasicategory] [C'₂.Quasicategory]
    {u₁ : C'₁ ⟶ C₁} {u₂ : C'₂ ⟶ C₂} (e' : C'₁ ≅ C'₂) (e : C₁ ≅ C₂)
    (h : u₁ ≫ e.hom = e'.hom ≫ u₂) (hu₁ : IsStableEnvelope C₁ u₁) :
    IsStableEnvelope C₂ u₂ := by
  rcases hu₁ with ⟨hfib, hstab, hpres, hadj, huniv⟩
  refine ⟨isCategoricalFibration_of_arrowIso e' e h hfib,
    (isStableQuasicategory_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e'.hom)).1 hstab,
    hpres.of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso e'.hom),
    exists_leftAdjoint_of_arrowIso e' e h hadj,
    fun E _ hEp hEs ↦ ?_⟩
  obtain ⟨φ₁, hφ₁, heq₁⟩ := huniv E hEp hEs
  refine ⟨(rightAdjointFunctorsMapIso E e').inv ≫ φ₁ ≫ (rightAdjointFunctorsMapIso E e).hom,
    ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, rightAdjointFunctorsMapIso_hom_ι,
      reassoc_of% hφ₁, ← Category.assoc, rightAdjointFunctorsMapIso_inv_ι,
      ← Functor.map_comp, Category.assoc, ← Functor.map_comp, h, Iso.inv_hom_id_assoc]
  · exact SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ heq₁
        (SSet.categoricalEquivalences.of_isIso _))

/-- Being a stable envelope is invariant under arrow isomorphisms between quasicategories. -/
theorem isStableEnvelope_iff_of_arrowIso {C₁ C'₁ C₂ C'₂ : SSet.{u + 1}}
    [C₁.Quasicategory] [C'₁.Quasicategory] [C₂.Quasicategory] [C'₂.Quasicategory]
    {u₁ : C'₁ ⟶ C₁} {u₂ : C'₂ ⟶ C₂} (e' : C'₁ ≅ C'₂) (e : C₁ ≅ C₂)
    (h : u₁ ≫ e.hom = e'.hom ≫ u₂) :
    IsStableEnvelope C₁ u₁ ↔ IsStableEnvelope C₂ u₂ := by
  refine ⟨isStableEnvelope_of_arrowIso e' e h, isStableEnvelope_of_arrowIso e'.symm e.symm ?_⟩
  change u₂ ≫ e.inv = e'.inv ≫ u₁
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Every functor between quasicategories carries Cartesian edges over `Δ[0]` to Cartesian edges
over `Δ[0]`, since Cartesian edges over a Kan base are precisely equivalences. -/
theorem isCartesianEdge_comp_toPoint {C C' : SSet.{v}} [C.Quasicategory] [C'.Quasicategory]
    (u : C' ⟶ C) (e : (Δ[1] : SSet.{v}) ⟶ C') :
    let p : C ⟶ (Δ[0] : SSet.{v}) := stdSimplex.isTerminalObj₀.from C
    IsCartesianEdge (u ≫ p) e → IsCartesianEdge p (e ≫ u) := by
  intro p he
  let : (Δ[0] : SSet.{v}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let : InnerFibration p := (quasicategory_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 ‹_›
  let : InnerFibration (u ≫ p) :=
    (quasicategory_iff_of_isTerminal (u ≫ p) stdSimplex.isTerminalObj₀).1 ‹_›
  obtain ⟨inv⟩ := (isCartesianEdge_iff_invStruct_of_kanBase (u ≫ p) e).1 he
  refine (isCartesianEdge_iff_invStruct_of_kanBase p (e ≫ u)).2 ⟨(inv.map u).ofEq ?_⟩
  exact (SSet.yonedaEquiv_comp e u).symm

/-- **Higher Algebra, Remark 7.3.1.2.** A functor `u : C' ⟶ C` between quasicategories is a
stable envelope of `C` if and only if it is a stable envelope of the projection `C ⟶ Δ[0]`. -/
theorem isStableEnvelope_iff_isStableEnvelopeOfFibration_toPoint
    {C C' : SSet.{u + 1}} [C.Quasicategory] [C'.Quasicategory] (u : C' ⟶ C) :
    IsStableEnvelope C u ↔
      IsStableEnvelopeOfFibration (stdSimplex.isTerminalObj₀.from C) u := by
  let p : C ⟶ (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.from C
  have hup : u ≫ p = stdSimplex.isTerminalObj₀.from C' := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hfib (d : (Δ[0] : SSet.{u + 1}) _⦋0⦌) :
      let C'd : SSet.{u + 1} := strictFiber (u ≫ p) d
      let Cd : SSet.{u + 1} := strictFiber p d
      let ud : C'd ⟶ Cd :=
        pullback.lift (pullback.fst _ _ ≫ u) (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition])
      IsStableEnvelope Cd ud ↔ IsStableEnvelope C u := by
    intro C'd Cd ud
    let e' : C'd ≅ C' := strictFiberToPointIso (u ≫ p) d
    let e : Cd ≅ C := strictFiberToPointIso p d
    let : C'd.Quasicategory := quasicategory_of_iso e'
    let : Cd.Quasicategory := quasicategory_of_iso e
    exact isStableEnvelope_iff_of_arrowIso e' e (pullback.lift_fst _ _ _)
  constructor
  · intro hu
    refine ⟨hu.1, ?_, fun e he ↦ isCartesianEdge_comp_toPoint u e he, fun d ↦ (hfib d).2 hu⟩
    rw [hup]
    exact (isPresentableFibration_toPoint_iff C').2 hu.2.2.1
  · intro hu
    let d₀ : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    exact (hfib d₀).1 (hu.2.2.2 d₀)

end HigherAlgebra.Presentable
