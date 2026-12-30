module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
-- `functionSpaceOpIso` is not exposed, and only its naturality in the source is stated. The proof
-- of `functionSpaceOpIso_post` unfolds it.
import all HigherToposTheory.Chapter6.FiniteLimitCompletion
-- `oppositeFullSubcategoryDiagram` occurs in the comparison of right and left Kan extensions. It is
-- not exposed, and the proof of `oppositeFullSubcategoryDiagram_eq` unfolds it.
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Restriction of relative right Kan extensions

Let `p : D ⟶ E` be a categorical fibration of quasicategories, let `G : B ⟶ E` be a map and let `A`
be a full simplicial subset of `B`. Suppose that every map `A ⟶ D` over `E` has the relative limits
that compute its right Kan extension along `A ⟶ B`. Then the restriction from the right Kan
extensions `B ⟶ D` over `E` to the maps `A ⟶ D` over `E` is a trivial Kan fibration.

This is the dual of [HTT, Proposition 4.3.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf),
and we deduce it from the statement on left Kan extensions. For this we compare the opposite of the
simplicial set of maps over a base with the simplicial set of maps between the opposites.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalClosed Opposite SSet
open HigherToposTheory (fullSubcategory overMappingSpace trivialKanFibrations)
open HigherToposTheory.FiniteLimitCompletion (functionSpaceOpIso functionSpaceOpIso_pre
  functionSpaceOpIso_vertex opOpIso)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {P X S : SSet.{u}}

/-- `functionSpaceOpIso` is natural in the target. -/
private theorem functionSpaceOpIso_post (P : SSet.{u}) (p : X ⟶ S) :
    opFunctor.map ((ihom P).map p) ≫ (functionSpaceOpIso P S).hom =
      (functionSpaceOpIso P X).hom ≫ (ihom P.op).map (opFunctor.map p) :=
  (expComparison opFunctor P).naturality p

/-- `functionSpaceOpIso` sends the vertex of a map to the vertex of its opposite. -/
private theorem symm_functionSpaceOpIso_app (y : ((ihom P).obj X) _⦋0⦌) :
    (functionSpaceVertexEquiv P.op X.op).symm
        ((functionSpaceOpIso P X).hom.app (op ⦋0⦌) (opObjEquiv.symm y)) =
      opFunctor.map ((functionSpaceVertexEquiv P X).symm y) := by
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv P X).surjective y
  rw [Equiv.symm_apply_apply]
  exact (Equiv.symm_apply_eq _).2 (functionSpaceOpIso_vertex F)

/-- `functionSpaceOpIso` sends the constant map at the vertex of `a` to the constant map at the
vertex of the opposite of `a`. -/
private theorem opFunctor_map_diagramPoint (a : P ⟶ S) (T : SSet.{u}) :
    opFunctor.map (stdSimplex.isTerminalObj₀.from T ≫ functionSpaceDiagramPoint a) ≫
      (functionSpaceOpIso P S).hom = stdSimplex.isTerminalObj₀.from T.op ≫
        functionSpaceDiagramPoint (opFunctor.map a) := by
  have h {A : SSet.{u}} (b : A ⟶ S) (T : SSet.{u}) : stdSimplex.isTerminalObj₀.from T ≫
      functionSpaceDiagramPoint b = SSet.const (functionSpaceVertexEquiv A S b) := by
    rw [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have h' : opFunctor.map (SSet.const (functionSpaceVertexEquiv P S a) : T ⟶ _) =
      SSet.const (opObjEquiv.symm (functionSpaceVertexEquiv P S a)) := by
    ext n x
    apply opObjEquiv.injective
    change ((ihom P).obj S).map _ _ = ((ihom P).obj S).map _ _
    congr 1
  rw [h, h', SSet.const_comp, functionSpaceOpIso_vertex]
  refine Eq.symm ?_
  rw [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-- Precomposition with `j` takes the vertex of a map `a` to the vertex of `j ≫ a`. -/
private theorem functionSpaceDiagramPoint_comp_pre (j : P ⟶ X) (a : X ⟶ S) :
    functionSpaceDiagramPoint a ≫ (pre j).app S = functionSpaceDiagramPoint (j ≫ a) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, functionSpaceVertexEquiv_pre,
    Equiv.apply_symm_apply]

/-- The vertices of a map to the simplicial set of all maps that lies over `a` are maps over
`a`. -/
private theorem symm_app_comp {T : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} {G : T ⟶ (ihom P).obj X}
    (hG : G ≫ (ihom P).map p = stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint a)
    (t : T _⦋0⦌) : (functionSpaceVertexEquiv P X).symm (G.app (op ⦋0⦌) t) ≫ p = a := by
  obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv P X).surjective (G.app (op ⦋0⦌) t)
  apply (functionSpaceVertexEquiv P S).injective
  rw [← hF, Equiv.symm_apply_apply, ← functionSpaceVertexEquiv_post, hF]
  refine (ConcreteCategory.congr_hom (congr_app hG (op ⦋0⦌)) t).trans ?_
  rw [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  refine (congrArg (fun k : ⦋0⦌ ⟶ ⦋0⦌ ↦ ((ihom P).obj S).map k.op _)
    (Subsingleton.elim _ (𝟙 _))).trans ?_
  exact ConcreteCategory.congr_hom (((ihom P).obj S).map_id _) _

/-- The vertices of a map to `mapsOverSubcomplex a p Q` have the property `Q`. -/
private theorem prop_comp_mapsOverInclusion {T : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S}
    {Q : (P ⟶ X) → Prop} (k : T ⟶ (mapsOverSubcomplex a p Q : SSet.{u})) (t : T _⦋0⦌) :
    Q ((functionSpaceVertexEquiv P X).symm ((k ≫ mapsOverInclusion a p Q).app (op ⦋0⦌) t)) :=
  prop_of_mapsOverSubcomplex (k.app (op ⦋0⦌) t)

/-- Let the property `Q` of maps correspond to the property `Q'` of their opposites. The opposite of
the simplicial set of maps over `a` with the property `Q` is a retract of the simplicial set of maps
over the opposite of `a` with the property `Q'`. The retraction and the section are compatible with
the inclusions into the simplicial sets of all maps. -/
private theorem exists_op_mapsOverSubcomplex {a : P ⟶ S} {p : X ⟶ S} {Q : (P ⟶ X) → Prop}
    {Q' : (P.op ⟶ X.op) → Prop} (hQ : ∀ F, F ≫ p = a → (Q F ↔ Q' (opFunctor.map F))) :
    ∃ (l : (mapsOverSubcomplex a p Q : SSet.{u}).op ⟶
        (mapsOverSubcomplex (opFunctor.map a) (opFunctor.map p) Q' : SSet.{u}))
      (m : (mapsOverSubcomplex (opFunctor.map a) (opFunctor.map p) Q' : SSet.{u}) ⟶
        (mapsOverSubcomplex a p Q : SSet.{u}).op), l ≫ m = 𝟙 _ ∧
      l ≫ mapsOverInclusion _ _ _ =
        opFunctor.map (mapsOverInclusion a p Q) ≫ (functionSpaceOpIso P X).hom ∧
      m ≫ opFunctor.map (mapsOverInclusion a p Q) ≫ (functionSpaceOpIso P X).hom =
        mapsOverInclusion _ _ _ := by
  let I := functionSpaceOpIso P X
  obtain ⟨l, hl⟩ := exists_comp_mapsOverInclusion (a := opFunctor.map a) (p := opFunctor.map p)
      (Q := Q') (opFunctor.map (mapsOverInclusion a p Q) ≫ I.hom) (by
    rw [Category.assoc, ← functionSpaceOpIso_post, ← Functor.map_comp_assoc,
      mapsOverInclusion_comp_map, opFunctor_map_diagramPoint]) (fun t ↦ by
    obtain ⟨t, rfl⟩ := opObjEquiv.symm.surjective t
    refine (congrArg Q' (symm_functionSpaceOpIso_app _)).mpr ((hQ _ ?_).1
      (prop_of_mapsOverSubcomplex t))
    exact symm_app_comp (mapsOverInclusion_comp_map _ _ _) t)
  let Y := (mapsOverSubcomplex (opFunctor.map a) (opFunctor.map p) Q' : SSet.{u})
  let i := mapsOverInclusion (opFunctor.map a) (opFunctor.map p) Q'
  let g : Y.op ⟶ (ihom P).obj X := opEquivalence.fullyFaithfulFunctor.preimage
    ((opOpIso Y).hom ≫ i ≫ I.inv)
  have hg : opFunctor.map g ≫ I.hom = (opOpIso Y).hom ≫ i := by
    have : opFunctor.map g = (opOpIso Y).hom ≫ i ≫ I.inv :=
      opEquivalence.fullyFaithfulFunctor.map_preimage _
    rw [this, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hg' : g ≫ (ihom P).map p =
      stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint a := by
    apply opEquivalence.functor.map_injective
    change opFunctor.map _ = opFunctor.map _
    rw [← cancel_mono (functionSpaceOpIso P S).hom, opFunctor_map_diagramPoint, Functor.map_comp,
      Category.assoc, functionSpaceOpIso_post, ← Category.assoc]
    refine (congrArg (· ≫ _) hg).trans ?_
    rw [Category.assoc, mapsOverInclusion_comp_map, ← Category.assoc]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨m, hm⟩ := exists_comp_mapsOverInclusion (a := a) (p := p) (Q := Q) g hg' fun t ↦ by
    refine (hQ _ (symm_app_comp hg' t)).2 ?_
    have h := prop_comp_mapsOverInclusion (opOpIso Y).hom (opObjEquiv.symm t)
    rw [← hg] at h
    exact (congrArg Q' (symm_functionSpaceOpIso_app (g.app (op ⦋0⦌) t))).mp h
  have h : ((opOpIso Y).inv ≫ opFunctor.map m) ≫ opFunctor.map (mapsOverInclusion a p Q) ≫
      I.hom = i := by
    rw [Category.assoc, ← Functor.map_comp_assoc, hm, hg, Iso.inv_hom_id_assoc]
  refine ⟨l, _, ?_, hl, h⟩
  have : Mono (opFunctor.map (mapsOverInclusion a p Q)) :=
    inferInstanceAs (Mono (opEquivalence.functor.map _))
  rw [← cancel_mono (opFunctor.map (mapsOverInclusion a p Q) ≫ I.hom), Category.assoc, h, hl,
    Category.id_comp]

variable {B D E : SSet.{u}}

/-- The two descriptions of the vertices of the simplicial set of maps over a base agree. -/
private theorem mapsOverSubcomplex_eq (G : B ⟶ E) (p : D ⟶ E) (Q : (B ⟶ D) → Prop) :
    mapsOverSubcomplex G p Q = fullSubcategory _ fun x ↦
      Q (strictSectionVertexEquiv p G (HomotopyCategory.objEquiv x)).val := by
  refine congrArg (fullSubcategory _) (funext fun x ↦ congrArg Q ?_)
  let y : (mapsOverSubcomplex G p fun _ ↦ True : SSet.{u}) _⦋0⦌ :=
    ⟨HomotopyCategory.objEquiv x, (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 trivial⟩
  exact (functionSpaceVertexEquiv_symm_mapsOverInclusion y).symm.trans
    ((Equiv.symm_apply_eq _).2 (strictSectionVertex_projection p G _).symm)

/-- **[HTT, Proposition 4.3.2.15]** for maps over a base: the restriction from relative left Kan
extensions to the maps with the relative colimits that compute them is a trivial Kan fibration. -/
private theorem exists_trivialKanFibrations_leftKanExtension [B.Quasicategory] [D.Quasicategory]
    [E.Quasicategory] (T : ObjectProperty B.HomotopyCategory) (p : D ⟶ E) (G : B ⟶ E)
    (hp : categoricalFibrations p) :
    ∃ r : (mapsOverSubcomplex G p fun F ↦ IsPointwiseRelativeLeftKanExtension T
          ((fullSubcategory B T).ι ≫ F) p G F : SSet.{u}) ⟶
        (mapsOverSubcomplex ((fullSubcategory B T).ι ≫ G) p fun F ↦
          HasRelativeCommaColimits T F p G : SSet.{u}),
      trivialKanFibrations r ∧ r ≫ mapsOverInclusion _ _ _ =
        mapsOverInclusion _ _ _ ≫ (pre (fullSubcategory B T).ι).app D := by
  let e₁ := Subcomplex.eqToIso (mapsOverSubcomplex_eq G p fun F ↦
    IsPointwiseRelativeLeftKanExtension T ((fullSubcategory B T).ι ≫ F) p G F)
  let e₂ := Subcomplex.eqToIso (mapsOverSubcomplex_eq ((fullSubcategory B T).ι ≫ G) p fun F ↦
    HasRelativeCommaColimits T F p G)
  have h := trivialKanFibrations_pointwiseRestriction T p G hp
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at h ⊢
  refine ⟨e₁.hom ≫ pointwiseRestriction T p G ≫ e₂.inv,
    MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
      (MorphismProperty.comp_mem _ _ _ h (MorphismProperty.of_isIso _ _)), ?_⟩
  exact congrArg (e₁.hom ≫ ·) ((pointwiseRestriction_ι_assoc T p G _).trans
    (congrArg ((pointwiseExtensions T p G).ι ≫ ·) (pullback.lift_fst _ _ _)))

/-- The opposite of a map on a full simplicial subset. -/
private theorem oppositeFullSubcategoryDiagram_eq (T : ObjectProperty B.HomotopyCategory)
    (F₀ : (fullSubcategory B T : SSet.{u}) ⟶ D) : oppositeFullSubcategoryDiagram T F₀ =
      (fullSubcategoryOppositeIso T).inv ≫ opFunctor.map F₀ :=
  rfl

/-- **The dual of [HTT, Proposition 4.3.2.15] over a base.** Let `p : D ⟶ E` be a categorical
fibration of quasicategories, let `G : B ⟶ E` be a map and let `A` be the full simplicial subset of
`B` on the objects with the property `T`. Suppose that every map `A ⟶ D` over `E` has the relative
limits that compute its right Kan extension. Then restriction to `A` is a trivial Kan fibration from
the maps `B ⟶ D` over `E` that are relative right Kan extensions to the maps `A ⟶ D` over `E`. -/
theorem trivialKanFibrations_of_isPointwiseRelativeRightKanExtension [B.Quasicategory]
    [D.Quasicategory] [E.Quasicategory] {T : ObjectProperty B.HomotopyCategory} {p : D ⟶ E}
    (hp : categoricalFibrations p) {G : B ⟶ E}
    (hT : ∀ F₀ : (fullSubcategory B T : SSet.{u}) ⟶ D, F₀ ≫ p = (fullSubcategory B T).ι ≫ G →
      HasRelativeCommaLimits T F₀ p G)
    {Q : (B ⟶ D) → Prop} (hQ : ∀ F, F ≫ p = G →
      (Q F ↔ IsPointwiseRelativeRightKanExtension T ((fullSubcategory B T).ι ≫ F) p G F))
    {R : (mapsOverSubcomplex G p Q : SSet.{u}) ⟶
      overMappingSpace (Over.mk ((fullSubcategory B T).ι ≫ G)) (Over.mk p)}
    (hR : R ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint _) =
      mapsOverInclusion G p Q ≫ (pre (fullSubcategory B T).ι).app D) :
    trivialKanFibrations R := by
  let : B.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : E.op.Quasicategory := HigherToposTheory.quasicategory_op
  have : InnerFibration p := ((quasicategoryIsofibrations_iff p).1
    (categoricalFibrations_le_quasicategoryIsofibrations p hp)).1
  have hp' : categoricalFibrations (opFunctor.map p) := by
    intro A₁ B₁ i hi
    have : Mono i := hi.1
    exact (opEquivalence.toAdjunction.hasLiftingProperty_iff i p).1
      (hp _ ⟨inferInstanceAs (Mono (opEquivalence.functor.map i)),
        (categoricalEquivalences_op_iff i).2 hi.2⟩)
  let T' := oppositeObjectProperty T
  let i := (fullSubcategory B T).ι
  let i' := (fullSubcategory B.op T').ι
  let e := fullSubcategoryOppositeIso T
  have he : e.inv ≫ opFunctor.map i = i' := by
    rw [← fullSubcategoryOppositeIso_hom_ι T, Iso.inv_hom_id_assoc]
  obtain ⟨r, hr, hr'⟩ := exists_trivialKanFibrations_leftKanExtension T' (opFunctor.map p)
    (opFunctor.map G) hp'
  obtain ⟨l, m, hlm, hl, hm⟩ := exists_op_mapsOverSubcomplex (a := G) (p := p) (Q := Q)
    (Q' := fun F ↦ IsPointwiseRelativeLeftKanExtension T' (i' ≫ F) (opFunctor.map p)
      (opFunctor.map G) F) fun F hF ↦ by
    rw [hQ F hF, isPointwiseRelativeRightKanExtension_iff_opposite,
      oppositeFullSubcategoryDiagram_eq, Functor.map_comp, ← Category.assoc, he]
  -- The maps `A ⟶ D` over `E` are among the maps on the opposites that have relative colimits.
  let f := pullback.fst ((ihom (fullSubcategory B T : SSet.{u})).map p)
    (functionSpaceDiagramPoint (i ≫ G))
  have hf : f ≫ (ihom _).map p = stdSimplex.isTerminalObj₀.from _ ≫
      functionSpaceDiagramPoint (i ≫ G) :=
    pullback.condition.trans (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have mf : Mono f := ⟨fun _ _ h ↦ pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  let I := functionSpaceOpIso (fullSubcategory B T : SSet.{u}) D
  let c := (pre e.inv).app D.op
  obtain ⟨b, hb⟩ := exists_comp_mapsOverInclusion (a := i' ≫ opFunctor.map G)
    (p := opFunctor.map p) (Q := fun F ↦ HasRelativeCommaColimits T' F (opFunctor.map p)
      (opFunctor.map G)) (opFunctor.map f ≫ I.hom ≫ c) (by
    have h : c ≫ (ihom _).map (opFunctor.map p) = _ :=
      ((pre e.inv).naturality (opFunctor.map p)).symm
    rw [Category.assoc, Category.assoc, h, ← reassoc_of% (functionSpaceOpIso_post _ p),
      ← Functor.map_comp_assoc, hf, reassoc_of% (opFunctor_map_diagramPoint (i ≫ G)),
      functionSpaceDiagramPoint_comp_pre, Functor.map_comp, reassoc_of% he]) (fun t ↦ by
    obtain ⟨t, rfl⟩ := opObjEquiv.symm.surjective t
    have h := (hasRelativeCommaLimits_iff_opposite T _ p G).1 (hT _ (symm_app_comp hf t))
    rw [oppositeFullSubcategoryDiagram_eq, ← symm_functionSpaceOpIso_app] at h
    obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv _ _).surjective
      (I.hom.app (op ⦋0⦌) (opObjEquiv.symm (f.app (op ⦋0⦌) t)))
    refine (congrArg (fun F ↦ HasRelativeCommaColimits T' F _ _) ?_).mpr h
    rw [← hF, Equiv.symm_apply_apply, Equiv.symm_apply_eq, ← functionSpaceVertexEquiv_pre, hF]
    rfl)
  have : Mono b := by
    have : Mono (opFunctor.map f) := inferInstanceAs (Mono (opEquivalence.functor.map f))
    have : IsIso c := ⟨(pre e.hom).app D.op, by
      rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl, by
      rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl⟩
    have : Mono (b ≫ mapsOverInclusion _ _ _) := hb ▸ mono_comp _ _
    exact mono_of_mono b (mapsOverInclusion _ _ _)
  have hml : m ≫ l = 𝟙 _ := by
    rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, hl, hm, Category.id_comp]
  replace hR : R ≫ f = _ := hR
  have sq : l ≫ r = opFunctor.map R ≫ b := by
    rw [← cancel_mono (mapsOverInclusion _ _ _), Category.assoc, Category.assoc, hb, hr',
      reassoc_of% hl, ← Functor.map_comp_assoc, hR, Functor.map_comp, Category.assoc,
      reassoc_of% (functionSpaceOpIso_pre (D := D) i), ← NatTrans.comp_app, ← pre_map, he]
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hr ⊢
  rw [← LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff]
  intro K K' k hk
  have := hr k hk
  refine ⟨fun {x y} s ↦ ?_⟩
  have s' : CommSq (x ≫ l) k r (y ≫ b) := ⟨by rw [Category.assoc, sq, reassoc_of% s.w]⟩
  refine CommSq.HasLift.mk' ⟨s'.lift ≫ m, ?_, ?_⟩
  · rw [reassoc_of% s'.fac_left, hlm, Category.comp_id]
  · rw [← cancel_mono b, Category.assoc, Category.assoc, ← sq, reassoc_of% hml, s'.fac_right]

end HigherAlgebra.Quasicategory
