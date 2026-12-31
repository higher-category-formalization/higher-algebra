module

public import HigherToposTheory.Chapter1.KanModelStructure
public import HigherToposTheory.Chapter2.FibrationClasses
public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.CovariantBaseChangeEquivalence
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter3.MarkedSmallObject
import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
import HigherToposTheory.Chapter3.SharpGeometricEquivalences
import LeanFormalizations.Quasicategories.CoherentIntervalSimplices
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.InnerAnodyneVertices
import LeanFormalizations.Quasicategories.SimplicialDependentProduct

/-!
# Localizations and two-sided fibrations

Every set `W` of edges of a simplicial set `K` can be inverted by a localization `K ⟶ D` that is
built in steps: attach a walking coherent isomorphism to an edge in `W`, or fill an inner horn. In
the construction the edges to be inverted are marked. So there is a third kind of step, which marks
all edges of a walking coherent isomorphism and does not change the simplicial set.

This construction gives control over base changes. Let `T ⟶ D` be the fiber product of a left
fibration and a right fibration. The base change of an inner horn inclusion along `T ⟶ D` is a
categorical equivalence, since both kinds of fibrations preserve categorical equivalences under
base change. Over the walking coherent isomorphism, which is a Kan complex, `T` becomes a Kan
fibration, so the base change of the attached edge is a weak homotopy equivalence. Hence the base
change `K ×_D T ⟶ T` of the localization is a weak homotopy equivalence.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Localization

noncomputable section

/-! ### Maps with anodyne base changes -/

section BaseChange

variable {T D : SSet.{u}}

/-- The maps `j : A ⟶ B` such that, for every map `B ⟶ D`, the base change of `j` along
`t : T ⟶ D` is anodyne. -/
private def anodyneAlong (t : T ⟶ D) : MorphismProperty SSet.{u} := fun _ B j ↦
  ∀ b : B ⟶ D, anodyneExtensions
    ((Over.pullback t).map (Over.homMk j rfl : Over.mk (j ≫ b) ⟶ Over.mk b)).left

private theorem exists_anodyneAlong_eq_llp (t : T ⟶ D) :
    ∃ Q : MorphismProperty SSet.{u}, anodyneAlong t = Q.llp := by
  have : (Over.pullback t).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint t
  let F := Over.pullback t ⋙ Over.forget T
  let H := Functor.rightAdjoint F
  let adj : F ⊣ H := Adjunction.ofIsLeftAdjoint F
  refine ⟨fun X Y q ↦ ∃ (E E' : SSet.{u}) (e : E ⟶ E') (_ : Fibration e),
    Nonempty (Arrow.mk (H.map e).left ≅ Arrow.mk q), ?_⟩
  ext A B j
  constructor
  · rintro h X Y q ⟨E, E', e, he, ⟨i⟩⟩
    refine (HasLiftingProperty.iff_of_arrow_iso_right j i).1 ⟨fun {f g} sq ↦ ?_⟩
    let b := g ≫ (H.obj E').hom
    let j' : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j rfl
    have h' : HasLiftingProperty j' (H.map e) := by
      rw [← adj.hasLiftingProperty_iff]
      exact h b _ ((fibration_iff _).1 he)
    let f' : Over.mk (j ≫ b) ⟶ H.obj E := Over.homMk f (by
      rw [← Over.w (H.map e), reassoc_of% sq.w]; exact (Category.assoc _ _ _).symm)
    let g' : Over.mk b ⟶ H.obj E' := Over.homMk g rfl
    have sq' : CommSq f' j' (H.map e) g' := ⟨by ext1; exact sq.w⟩
    exact ⟨⟨⟨sq'.lift.left, congrArg Over.Hom.left sq'.fac_left,
      congrArg Over.Hom.left sq'.fac_right⟩⟩⟩
  · intro h b
    change (fibrations _).llp (F.map (Over.homMk j rfl : Over.mk (j ≫ b) ⟶ Over.mk b))
    intro E E' e he
    rw [adj.hasLiftingProperty_iff]
    have : HasLiftingProperty j (H.map e).left :=
      h _ ⟨E, E', e, (fibration_iff _).2 he, ⟨Iso.refl _⟩⟩
    have : HasLiftingProperty (Over.homMk j rfl : Over.mk (j ≫ b) ⟶ Over.mk b).left
      (H.map e).left := this
    refine ⟨fun {f g} sq ↦ ?_⟩
    have sq' : CommSq f.left j (H.map e).left g.left := ⟨congrArg Over.Hom.left sq.w⟩
    refine ⟨⟨⟨Over.homMk sq'.lift ?_, ?_, ?_⟩⟩⟩
    · rw [← Over.w (H.map e), ← Category.assoc, sq'.fac_right]
      exact Over.w g
    · ext1; exact sq'.fac_left
    · ext1; exact sq'.fac_right

private theorem anodyneAlong_isWeaklySaturated (t : T ⟶ D) :
    IsWeaklySaturated.{u} (anodyneAlong t) := by
  obtain ⟨Q, hQ⟩ := exists_anodyneAlong_eq_llp t
  rw [hQ]
  infer_instance

private theorem anodyneExtensions_of_anodyneAlong {t : T ⟶ D} {A B : SSet.{u}} {j : A ⟶ B}
    (hj : anodyneAlong t j) (b : B ⟶ D) {TA TB : SSet.{u}} {fA : TA ⟶ A} {gA : TA ⟶ T}
    {fB : TB ⟶ B} {gB : TB ⟶ T} (hA : IsPullback fA gA (j ≫ b) t) (hB : IsPullback fB gB b t)
    {k : TA ⟶ TB} (hk₁ : k ≫ fB = fA ≫ j) (hk₂ : k ≫ gB = gA) : anodyneExtensions k := by
  refine (anodyneExtensions.arrow_mk_iso_iff
    (Arrow.isoMk hA.isoPullback hB.isoPullback ?_)).2 (hj b)
  apply pullback.hom_ext
  · simp [hk₁]
  · simp [hk₂]

/-- To test a map it is enough to look at one choice of base changes for every map to `D`. -/
private theorem anodyneAlong_of_forall {t : T ⟶ D} {A B : SSet.{u}} {j : A ⟶ B} [Mono j]
    (h : ∀ b : B ⟶ D, simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.fst b t) j)) : anodyneAlong t j := by
  intro b
  let k := ((Over.pullback t).map (Over.homMk j rfl : Over.mk (j ≫ b) ⟶ Over.mk b)).left
  have hk₁ : k ≫ pullback.fst b t = pullback.fst (j ≫ b) t ≫ j := by simp [k]
  have hk₂ : k ≫ pullback.snd b t = pullback.snd (j ≫ b) t := by simp [k]
  have sq : IsPullback k (pullback.fst (j ≫ b) t) (pullback.fst b t) j :=
    IsPullback.of_right (hk₂ ▸ (IsPullback.of_hasPullback (j ≫ b) t).flip) hk₁
      (IsPullback.of_hasPullback b t).flip
  change anodyneExtensions k
  rw [anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences,
    ← sq.isoPullback_hom_fst]
  exact ⟨inferInstance, simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) (h b)⟩

variable {A R : SSet.{u}} {p : A ⟶ D} {q : R ⟶ D} {a : T ⟶ A} {r : T ⟶ R}

/-- A base change of the product of a left fibration and a right fibration factors as a right
fibration followed by a left fibration. -/
private theorem exists_factorization_pullback (hp : leftFibrations p)
    (hq : rightFibrations q) (sq : IsPullback a r p q) {B' : SSet.{u}} (b : B' ⟶ D) :
    ∃ (P : SSet.{u}) (l : P ⟶ B') (m : pullback b (a ≫ p) ⟶ P),
      leftFibrations l ∧ rightFibrations m ∧ m ≫ l = pullback.fst b (a ≫ p) := by
  let m : pullback b (a ≫ p) ⟶ pullback b p :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ a) (by simp [pullback.condition])
  have hlm : m ≫ pullback.fst b p = pullback.fst b (a ≫ p) := by simp [m]
  have sq' : IsPullback m (pullback.snd b (a ≫ p)) (pullback.snd b p) a :=
    IsPullback.of_right (hlm ▸ IsPullback.of_hasPullback b (a ≫ p)) (by simp [m])
      (IsPullback.of_hasPullback b p)
  exact ⟨_, _, m, leftFibrations.of_isPullback (IsPullback.of_hasPullback b p).flip hp,
    rightFibrations.of_isPullback sq'.flip (rightFibrations.of_isPullback sq.flip hq), hlm⟩

/-- A monomorphism that is a categorical equivalence has anodyne base changes along the product of
a left fibration and a right fibration. -/
private theorem anodyneAlong_of_categoricalEquivalences (hp : leftFibrations p)
    (hq : rightFibrations q) (sq : IsPullback a r p q) {A' B' : SSet.{u}} {j : A' ⟶ B'} [Mono j]
    (hj : categoricalEquivalences j) : anodyneAlong (a ≫ p) j := by
  refine anodyneAlong_of_forall fun b ↦ ?_
  obtain ⟨P, l, m, hl, hm, hlm⟩ := exists_factorization_pullback hp hq sq b
  have h₁ : SimplicialMap.IsCategoricalEquivalence (pullback.fst l j) :=
    isCategoricalEquivalence_pullback_fst_of_leftFibration
      ((isLeftFibration_iff_leftFibrations l).2 hl) (.of_categoricalEquivalences _ hj)
  have h₂ : SimplicialMap.IsCategoricalEquivalence (pullback.fst m (pullback.fst l j)) :=
    ((isRightFibration_iff_rightFibrations m).2
      hm).isCartesianFibration.isCategoricalEquivalence_pullback_fst h₁
  have sq' := (IsPullback.of_hasPullback m (pullback.fst l j)).paste_vert
    (IsPullback.of_hasPullback l j)
  rw [← hlm, ← sq'.isoPullback_inv_fst]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences_of_categoricalEquivalences h₂.categoricalEquivalences)

attribute [local instance] kanQuillenModelCategory in
/-- The inclusion of the edge into the walking coherent isomorphism has anodyne base changes along
the product of a left fibration and a right fibration. -/
private theorem anodyneAlong_forwardEdge (hp : leftFibrations p)
    (hq : rightFibrations q) (sq : IsPullback a r p q) :
    anodyneAlong (a ≫ p) (SSet.yonedaEquiv.symm coherentIso.hom.{u}.edge) := by
  have hj := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
    anodyneExtensions_coherentIso_forwardEdge.{u}
  have := hj.1
  have : coherentIso.{u}.KanComplex := coherentIso_kanComplex
  refine anodyneAlong_of_forall fun b ↦ ?_
  obtain ⟨P, l, m, hl, hm, hlm⟩ := exists_factorization_pullback hp hq sq b
  have : Fibration l := fibration_of_isLeftFibration_of_kanComplex l
    ((isLeftFibration_iff_leftFibrations l).2 hl)
  have : P.KanComplex := isFibrant_of_fibration l
  have : Fibration m := fibration_of_isRightFibration_of_kanComplex m
    ((isRightFibration_iff_rightFibrations m).2 hm)
  have : Fibration (pullback.fst b (a ≫ p)) := hlm ▸ inferInstance
  exact (weakEquivalence_iff _).1 ((isRightProper_iff SSet.{u}).1 KanModelStructure.rightProper
    (IsPullback.of_hasPullback (pullback.fst b (a ≫ p)) _).flip inferInstance
    ((weakEquivalence_iff _).2 hj.2))

end BaseChange

/-! ### The replacement -/

/-- The edge of the walking coherent isomorphism, marked on both sides. -/
private abbrev markedForwardEdge :
    MarkedSSet.ofEdges (Δ[1] : SSet.{u}) {𝟙 _} ⟶ sharp.obj coherentIso.{u} :=
  ofEdgesLift _ _ (SSet.yonedaEquiv.symm coherentIso.hom.edge) fun _ _ ↦ mem_sharp_marked _ _

/-- The generators of the replacement. -/
private abbrev generators : MorphismProperty MarkedSSet.{u} :=
  innerHornGenerators ⊔ (ofHoms fun _ : PUnit.{u + 1} ↦ markedForwardEdge) ⊔
    ofHoms fun _ : PUnit.{u + 1} ↦ flatToSharp.app coherentIso.{u}

private theorem isSmall_generators : IsSmall.{u} generators.{u} where
  small_toSet := by
    change Small.{u} ↥((innerHornGenerators.toSet ∪ (ofHoms _).toSet) ∪ (ofHoms _).toSet)
    infer_instance

private theorem hasSmallObjectArgument_generators : HasSmallObjectArgument.{u} generators.{u} := by
  have := isSmall_generators.{u}
  have hκ : (Cardinal.aleph.{u} 1).IsRegular := Cardinal.isRegular_aleph_one
  have : Fact (Cardinal.aleph.{u} 1).IsRegular := ⟨hκ⟩
  have := Cardinal.nonempty_ord_toType hκ.ne_zero
  have := WellFoundedLT.toOrderBot (Cardinal.aleph.{u} 1).ord.ToType
  have : Countable coherentIso.{u}.S :=
    (countable_S_iff _).2 fun n ↦ (coherentIso.simplexVerticesEquiv n).injective.countable
  refine ⟨Cardinal.aleph.{u} 1, inferInstance, inferInstance,
    { preservesColimit := fun {A _ _ _} _ hi _ hf ↦ ?_ }⟩
  have : IsCardinalPresentable A (Cardinal.aleph.{u} 1) := by
    rcases hi with (h | h) | h
    · cases h with
      | mk n j _ _ =>
        exact isCardinalPresentable_of_countable (Cardinal.aleph.{u} 1) _
          Cardinal.aleph0_lt_aleph_one
    · cases h with
      | mk j =>
        exact isCardinalPresentable_of_countable (Cardinal.aleph.{u} 1) _
          Cardinal.aleph0_lt_aleph_one
    · cases h with
      | mk j =>
        exact isCardinalPresentable_of_countable (Cardinal.aleph.{u} 1) (flat.obj _)
          Cardinal.aleph0_lt_aleph_one
  have := preservesColimitsOfShape_of_isCardinalPresentable A (Cardinal.aleph.{u} 1)
    (Cardinal.aleph.{u} 1).ord.ToType
  infer_instance

/-- The two markings of the edge agree. -/
private theorem mem_ofEdges_id (e : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    e ∈ (MarkedSSet.ofEdges (Δ[1] : SSet.{u}) {𝟙 _}).marked := by
  obtain ⟨f, rfl⟩ := (stdSimplex.objEquiv.symm.trans SSet.yonedaEquiv.symm).surjective e
  have h : f = 𝟙 _ ∨ ∃ i, f = SimplexCategory.const ⦋1⦌ ⦋1⦌ i := by
    obtain ⟨f, rfl⟩ := SimplexCategory.homEquivOrderHom.symm.surjective f
    have h₀₁ : f 0 ≤ f 1 := f.monotone (Fin.zero_le _)
    by_cases h : f 0 = f 1
    · refine Or.inr ⟨f 0, ?_⟩
      ext i : 3
      fin_cases i
      · rfl
      · exact h.symm
    · refine Or.inl ?_
      ext i : 3
      have h' : f 0 < f 1 := lt_of_le_of_ne h₀₁ h
      fin_cases i
      · exact (Fin.lt_one_iff _).1 (h'.trans_le (Fin.le_last (n := 1) _))
      · exact (Fin.eq_one_of_ne_zero _ (Fin.pos_iff_ne_zero.1 ((Fin.zero_le _).trans_lt h')))
  rcases h with rfl | ⟨i, rfl⟩
  · exact Or.inl (SSet.yonedaEquiv.injective rfl)
  · exact Or.inr ⟨stdSimplex.obj₀Equiv.symm i, SSet.yonedaEquiv.injective rfl⟩

private theorem absoluteCartesianEquivalences_markedForwardEdge :
    absoluteCartesianEquivalences markedForwardEdge.{u} := by
  let i : MarkedSSet.ofEdges (Δ[1] : SSet.{u}) {𝟙 _} ≅ sharp.obj Δ[1] :=
    { hom := (sharpHomEquiv _ _).symm (𝟙 _)
      inv := ⟨𝟙 _, fun {e} _ ↦ mem_ofEdges_id _⟩
      hom_inv_id := hom_ext (Category.id_comp _)
      inv_hom_id := hom_ext (Category.id_comp _) }
  have h : markedForwardEdge.{u} =
      i.hom ≫ sharp.map (SSet.yonedaEquiv.symm coherentIso.hom.{u}.edge) :=
    hom_ext (Category.id_comp _).symm
  rw [h]
  have : IsIso (overPointFunctor.map i.hom) := (overPointFunctor.mapIso i).isIso_hom
  refine absoluteCartesianEquivalences.comp_mem _ _
    (isCartesianEquivalence_of_isIso (overPointFunctor.map i.hom)) ?_
  exact absoluteCartesianEquivalences_sharpMap_of_geometricWeakEquivalence
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
      anodyneExtensions_coherentIso_forwardEdge.{u}).2

private theorem bijective_forwardEdge : Function.Bijective
    ((SSet.yonedaEquiv.symm coherentIso.hom.{u}.edge).app (op ⦋0⦌)) := by
  let e : coherentIso.{u} _⦋0⦌ ≃ Bool :=
    (coherentIso.simplexVerticesEquiv 0).trans (Equiv.funUnique (Fin 1) Bool)
  have h : e ∘ (SSet.yonedaEquiv.symm coherentIso.hom.{u}.edge).app (op ⦋0⦌) =
      finTwoEquiv ∘ stdSimplex.obj₀Equiv := by
    funext x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i <;> rfl
  exact (e.bijective.of_comp_iff' _).1
    (h ▸ finTwoEquiv.bijective.comp stdSimplex.obj₀Equiv.bijective)

private theorem generators_le : generators.{u} ≤ absoluteCartesianEquivalences ⊓ cofibrations := by
  rintro _ _ _ ((h | h) | h)
  · have h' := markedAnodyneGenerators_le _ (Or.inl (Or.inl (Or.inl h)))
    exact ⟨absoluteCartesianEquivalences_of_markedAnodyne _ h',
      markedAnodyne_le_cofibrations _ h'⟩
  · cases h with
    | mk j => exact ⟨absoluteCartesianEquivalences_markedForwardEdge,
      (cofibrations_iff _).2 ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences
        _).1 anodyneExtensions_coherentIso_forwardEdge.{u}).1⟩
  · cases h with
    | mk j =>
      have : coherentIso.{u}.KanComplex := coherentIso_kanComplex
      have h' := markedAnodyneGenerators_le _ (Or.inr (.mk coherentIso.{u}))
      exact ⟨absoluteCartesianEquivalences_of_markedAnodyne _ h',
      markedAnodyne_le_cofibrations _ h'⟩

/-- An object with the extension property for the generators is fibrant. -/
private theorem isCartesianFibrant_of_rlp {X : MarkedSSet.{u}}
    (hX : generators.rlp (isTerminalSharpPoint.from X)) :
    IsCartesianFibrant (overPointFunctor.obj X) := by
  let p := isTerminalSharpPoint.from X
  have hq : X.obj.Quasicategory := by
    have : InnerFibration p.hom := (innerFibration_iff_hasLiftingProperty_innerHorn p).2
      fun n i h₀ hn ↦ hX _ (Or.inl (Or.inl (.mk n i h₀ hn)))
    exact quasicategory_of_innerFibration p.hom
  have hm (e : (Δ[1] : SSet.{u}) ⟶ X.obj) :
      e ∈ X.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
    rw [nonempty_invStruct_iff_exists_coherentIso_extension]
    constructor
    · intro he
      have : HasLiftingProperty markedForwardEdge p := hX _ (Or.inl (Or.inr (.mk PUnit.unit)))
      let f : MarkedSSet.ofEdges (Δ[1] : SSet.{u}) {𝟙 _} ⟶ X :=
        ofEdgesLift _ _ e (by rintro _ rfl; simpa using he)
      have sq : CommSq f markedForwardEdge p (isTerminalSharpPoint.from _) :=
        ⟨isTerminalSharpPoint.hom_ext _ _⟩
      exact ⟨sq.lift.hom, congrArg Hom.hom sq.fac_left⟩
    · rintro ⟨g, rfl⟩
      exact (hasLiftingProperty_flatToSharp_iff p coherentIso.{u}).1
        (hX _ (Or.inr (.mk PUnit.unit))) g (fun _ ↦ mem_sharp_marked _ _) _
  obtain ⟨M, _, hW, hF, hFib, _⟩ := exists_absoluteMarkedModelCategory.{u}
  let _ : ModelCategory MarkedSSet.{u} := M
  have hA : IsFibrant X := (hFib X).2 ⟨hq, hm⟩
  intro A B i hi hi' f
  have : HasLiftingProperty i.left (terminal.from X) := by
    have h := (fibration_iff _).1 ((isFibrant_iff X).1 hA)
    rw [hF] at h
    refine h _ ⟨hi, ?_⟩
    let c (B : MarkedSSetOver (Δ[0] : SSet.{u})) : B ≅ overPointFunctor.obj B.left :=
      Over.isoMk (Iso.refl B.left) (isTerminalSharpPoint.hom_ext _ _)
    have w : (c A).hom ≫ overPointFunctor.map i.left = i ≫ (c B).hom :=
      Over.OverMorphism.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    let C := cartesianEquivalences (Δ[0] : SSet.{u})
    exact C.of_precomp (c A).hom _ (isCartesianEquivalence_of_isIso _)
      (w ▸ C.comp_mem i (c B).hom hi' (isCartesianEquivalence_of_isIso _))
  let f' : A.left ⟶ X := f.left
  have sq : CommSq f' i.left (terminal.from X) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  exact ⟨Over.homMk sq.lift (isTerminalSharpPoint.hom_ext _ _), Over.OverMorphism.ext sq.fac_left⟩

/-- Every set of edges of a simplicial set `K` can be inverted by a localization `L : K ⟶ D` that is
a monomorphism, is surjective on vertices and has the following property. If `T ⟶ D` is the fiber
product of a left fibration and a right fibration, then the base change `K ×_D T ⟶ T` of `L` is a
weak homotopy equivalence. -/
public theorem exists_isLocalizationAt_forall_isPullback {K : SSet.{u}}
    (W : Set ((Δ[1] : SSet.{u}) ⟶ K)) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory) (L : K ⟶ D),
      Mono L ∧
      IsLocalizationAt (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ W) L ∧
      Function.Surjective (L.app (op ⦋0⦌)) ∧
      ∀ {A R T X : SSet.{u}} {p : A ⟶ D} {q : R ⟶ D} {a : T ⟶ A} {r : T ⟶ R} {f : X ⟶ T}
        {k : X ⟶ K}, leftFibrations p → rightFibrations q → IsPullback a r p q →
        IsPullback f k (a ≫ p) L → simplicialGeometricWeakEquivalences f := by
  have := isSmall_generators.{u}
  have := hasSmallObjectArgument_generators.{u}
  let F := factorizationData generators.{u}.rlp.llp generators.rlp
    (isTerminalSharpPoint.from (MarkedSSet.ofEdges K W))
  have hi : weakSaturation.{u} generators.{u} F.i := by
    rw [weakSaturation_eq_llp_rlp]
    exact F.hi
  have hp : generators.rlp (isTerminalSharpPoint.from F.Z) := by
    rw [isTerminalSharpPoint.hom_ext (isTerminalSharpPoint.from F.Z) F.p]
    exact F.hp
  have hw : IsCartesianEquivalence (overPointFunctor.map F.i) :=
    (weakSaturation_le generators_le _ hi).1
  obtain ⟨hD, hL⟩ := isLocalizationAt_of_isCartesianFibrant (isCartesianFibrant_of_rlp hp)
    (overPointFunctor.map F.i) hw
  refine ⟨F.Z.obj, hD, F.i.hom, (cofibrations_iff _).1 (weakSaturation_le generators_le _ hi).2,
    hL, ?_, ?_⟩
  · let V : MarkedSSet.{u} ⥤ Type u := forget ⋙ (evaluation _ _).obj (op ⦋0⦌)
    have : IsWeaklySaturated.{u} (isomorphisms (Type u)) := {}
    have : IsWeaklySaturated.{u} ((isomorphisms (Type u)).inverseImage V) :=
      isWeaklySaturated_inverseImage
        (sharpAdjunction.comp (evaluationAdjunctionLeft (Type u) (op ⦋0⦌))) _
    have hg : generators.{u} ≤ (isomorphisms (Type u)).inverseImage V := by
      rintro _ _ _ ((h | h) | h)
      · cases h with
        | mk n i h₀ hn =>
          exact (isIso_iff_bijective _).2
            (SSet.innerAnodyneExtensions.bijective_app_zero
              (SSet.innerAnodyneExtensions.horn_ι h₀ hn))
      · cases h with
        | mk j => exact (isIso_iff_bijective _).2 bijective_forwardEdge
      · cases h with
        | mk j => exact inferInstanceAs (IsIso (𝟙 _))
    exact ((isIso_iff_bijective _).1 (weakSaturation_le hg _ hi)).2
  · intro A R T X p q a r f k hp hq sq sq'
    have : IsWeaklySaturated.{u} ((anodyneAlong (a ≫ p)).inverseImage forget) := by
      have := anodyneAlong_isWeaklySaturated (a ≫ p)
      exact isWeaklySaturated_inverseImage sharpAdjunction _
    have hg : generators.{u} ≤ (anodyneAlong (a ≫ p)).inverseImage forget := by
      rintro _ _ _ ((h | h) | h)
      · cases h with
        | mk n i h₀ hn =>
          have : Mono (forget.map (flat.map Λ[n, i].ι)) := inferInstanceAs (Mono Λ[n, i].ι)
          exact anodyneAlong_of_categoricalEquivalences hp hq sq
            (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
              (innerAnodyneExtensions.horn_ι h₀ hn)).categoricalEquivalences
      · cases h with
        | mk j => exact anodyneAlong_forwardEdge hp hq sq
      · cases h with
        | mk j => exact anodyneAlong_of_categoricalEquivalences hp hq sq (j := 𝟙 _)
                    (categoricalEquivalences.id_mem _)
    have h : anodyneAlong (a ≫ p) F.i.hom := weakSaturation_le hg _ hi
    have h' := anodyneExtensions_of_anodyneAlong h (𝟙 _) (fA := k) (gA := f) (fB := a ≫ p)
      (gB := 𝟙 _) (k := f) (by simpa using sq'.flip) (IsPullback.of_vert_isIso ⟨by simp⟩)
      sq'.w (Category.comp_id _)
    exact ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 h').2

end

end HigherAlgebra.Localization
