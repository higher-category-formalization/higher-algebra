module

public import HigherAlgebra.Quasicategory.FiberwiseDiagrams
public import HigherAlgebra.Quasicategory.FullSubcategoryCartesian
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherAlgebra.Quasicategory.FiberFullSubcategory
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.RelativeProduct
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration

/-!
# Diagrams with a property in the fibers of a Cartesian fibration

Let `p : X ⟶ S` be a map of simplicial sets, let `K` be a simplicial set and let `Q` be a property
of maps from `K` to `X`. The simplicial set `fiberwiseSubdiagrams K p Q` is the full simplicial
subset of `fiberwiseDiagrams K p` on the diagrams in the fibers of `p` with the property `Q`.
A map from `A` to it is a map `K ⊗ A ⟶ X` over a map `A ⟶ S` whose restriction to each vertex
of `A` has the property `Q`.

Let `p` be a Cartesian fibration. Suppose that the source of a Cartesian edge of
`fiberwiseDiagrams K p` has the property `Q` whenever its target does. Then the projection of
`fiberwiseSubdiagrams K p Q` to `S` is a Cartesian fibration, and an edge is Cartesian if and only
if its value at each vertex of `K` is `p`-Cartesian. If `S` is a quasicategory, then the evaluation
at a vertex of `K` is a categorical fibration to `X`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}}

/-- The objects of `fiberwiseDiagrams K p` whose underlying map from `K` to `X` has the
property `Q`. -/
@[expose] noncomputable def diagramProperty (K : SSet.{u}) (p : X ⟶ S) (Q : (K ⟶ X) → Prop) :
    ObjectProperty (fiberwiseDiagrams K p).HomotopyCategory := fun x ↦
  Q ((functionSpaceVertexEquiv K X).symm
    ((fiberwiseDiagrams.ι K p).app (op ⦋0⦌) (HomotopyCategory.objEquiv x)))

/-- The diagrams of shape `K` in the fibers of `p` with the property `Q`. -/
noncomputable abbrev fiberwiseSubdiagrams (K : SSet.{u}) (p : X ⟶ S) (Q : (K ⟶ X) → Prop) :
    (fiberwiseDiagrams K p).Subcomplex :=
  fullSubcategory (fiberwiseDiagrams K p) (diagramProperty K p Q)

namespace fiberwiseSubdiagrams

variable (K : SSet.{u}) (p : X ⟶ S) (Q : (K ⟶ X) → Prop)

/-- The projection of the diagrams with the property `Q` to the base. -/
@[expose] noncomputable def proj : (fiberwiseSubdiagrams K p Q : SSet.{u}) ⟶ S :=
  (fiberwiseSubdiagrams K p Q).ι ≫ fiberwiseDiagrams.proj K p

/-- The universal family of diagrams with the property `Q`. -/
@[expose] noncomputable def ev : K ⊗ (fiberwiseSubdiagrams K p Q : SSet.{u}) ⟶ X :=
  uncurry ((fiberwiseSubdiagrams K p Q).ι ≫ fiberwiseDiagrams.ι K p)

/-- The value of a diagram at a vertex of `K`. -/
@[expose] noncomputable def eval (k : K _⦋0⦌) : (fiberwiseSubdiagrams K p Q : SSet.{u}) ⟶ X :=
  lift (SSet.const k) (𝟙 _) ≫ ev K p Q

variable {K p Q}

/-- The universal family lies over the projection to the base. -/
@[reassoc]
theorem ev_comp : ev K p Q ≫ p = snd _ _ ≫ proj K p Q :=
  fiberwiseDiagrams.uncurry_comp _

/-- The evaluation at a vertex of `K` is a map over the base. -/
@[reassoc]
theorem eval_comp (k : K _⦋0⦌) : eval K p Q k ≫ p = proj K p Q := by
  rw [eval, Category.assoc, ev_comp, lift_snd_assoc, Category.id_comp]

/-- The evaluation at a vertex of `K` is the restriction of the evaluation of all diagrams. -/
theorem eval_eq (k : K _⦋0⦌) : eval K p Q k =
    (fiberwiseSubdiagrams K p Q).ι ≫ fiberwiseDiagrams.ι K p ≫ evalAtVertex k X := by
  rw [eval, ev, ← comp_evalAtVertex, Category.assoc]

/-- The restriction of the universal family to a vertex has the property `Q`. -/
theorem prop_ev (x : (fiberwiseSubdiagrams K p Q : SSet.{u}) _⦋0⦌) :
    Q (lift (𝟙 K) (SSet.const x) ≫ ev K p Q) := by
  have h := prop_fullSubcategory x
  rw [ev, ← LocalEquivalences.functionSpaceVertexEquiv_symm_app]
  exact h

variable {A : SSet.{u}}

/-- The value at a vertex of `K` of a map to the diagrams with the property `Q`. -/
theorem comp_eval (L : A ⟶ fiberwiseSubdiagrams K p Q) (k : K _⦋0⦌) :
    L ≫ eval K p Q k = lift (SSet.const k) (𝟙 A) ≫ K ◁ L ≫ ev K p Q := by
  rw [eval, ← Category.assoc, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id,
    lift_whiskerLeft, Category.id_comp]

/-- Two maps to the diagrams with the property `Q` are equal if they give the same map to the base
and the same family of diagrams. -/
theorem hom_ext {L L' : A ⟶ fiberwiseSubdiagrams K p Q} (h : L ≫ proj K p Q = L' ≫ proj K p Q)
    (h' : K ◁ L ≫ ev K p Q = K ◁ L' ≫ ev K p Q) : L = L' := by
  rw [← cancel_mono (fiberwiseSubdiagrams K p Q).ι]
  refine pullback.hom_ext (uncurry_injective ?_) (by simpa only [proj, Category.assoc] using h)
  simpa only [ev, ← uncurry_natural_left, Category.assoc] using h'

/-- A family of diagrams over a map to the base whose restriction to each vertex has the property
`Q` gives a map to the diagrams with the property `Q`. -/
theorem exists_lift (h : K ⊗ A ⟶ X) (b : A ⟶ S) (w : h ≫ p = snd K A ≫ b)
    (hQ : ∀ a : A _⦋0⦌, Q (lift (𝟙 K) (SSet.const a) ≫ h)) :
    ∃ L : A ⟶ fiberwiseSubdiagrams K p Q, K ◁ L ≫ ev K p Q = h ∧ L ≫ proj K p Q = b := by
  obtain ⟨L, hL, hb⟩ := fiberwiseDiagrams.exists_lift h b w
  have hr : Subcomplex.range L ≤ fiberwiseSubdiagrams K p Q := by
    refine range_le_fullSubcategory_of_vertices _ L fun a ↦ ?_
    change Q ((functionSpaceVertexEquiv K X).symm ((L ≫ fiberwiseDiagrams.ι K p).app (op ⦋0⦌) a))
    rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app, hL, uncurry_curry]
    exact hQ a
  refine ⟨Subcomplex.lift L hr, ?_, ?_⟩
  · rw [ev, ← uncurry_natural_left, Subcomplex.lift_ι_assoc, hL, uncurry_curry]
  · rw [proj, Subcomplex.lift_ι_assoc, hb]

/-! ### Cartesian edges -/

/-- The property `Q` is closed under the sources of Cartesian edges of diagrams. The edge is given
as a map from `K ⊗ Δ[1]` to `X` that is `p`-Cartesian at each vertex of `K`. -/
@[expose] def IsClosedUnderCartesianSources (p : X ⟶ S) (Q : (K ⟶ X) → Prop) : Prop :=
  ∀ (h : K ⊗ Δ[1] ⟶ X) (g : (Δ[1] : SSet.{u}) ⟶ S), h ≫ p = snd _ _ ≫ g →
    (∀ k : K _⦋0⦌, IsCartesianEdge p (lift (SSet.const k) (𝟙 _) ≫ h)) → Q (ι₁ ≫ h) → Q (ι₀ ≫ h)

end fiberwiseSubdiagrams

namespace fiberwiseDiagrams

variable {K : SSet.{u}} {p : X ⟶ S}

/-- If `p` is a Cartesian fibration, then so is the projection from the diagrams in its fibers. -/
theorem isCartesianFibration_proj (hp : IsCartesianFibration p) :
    IsCartesianFibration (proj K p) :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    (isCartesianFibration_ihom_map hp K)

/-- An edge of the simplicial set of diagrams in the fibers of a Cartesian fibration `p` is
Cartesian if and only if its value at each vertex of `K` is `p`-Cartesian. -/
theorem isCartesianEdge_proj_iff (hp : IsCartesianFibration p)
    (e : (Δ[1] : SSet.{u}) ⟶ fiberwiseDiagrams K p) :
    IsCartesianEdge (proj K p) e ↔
      ∀ k : K _⦋0⦌, IsCartesianEdge p (e ≫ ι K p ≫ evalAtVertex k X) := by
  rw [(isCartesianFibration_ihom_map hp K).isCartesianEdge_iff_of_isPullback
    (IsPullback.of_hasPullback _ _), isCartesianEdge_ihom_map_iff hp]
  simp only [Category.assoc]

/-- The map from `X` to the constant diagrams, with the vertex `Δ[0]` as shape, is an
isomorphism. -/
private theorem isIso_curry_snd (X : SSet.{u}) :
    IsIso (curry (snd (Δ[0] : SSet.{u}) X)) := by
  let k : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have h₁ : curry (snd (Δ[0] : SSet.{u}) X) ≫ evalAtVertex k X = 𝟙 X := by
    rw [comp_evalAtVertex, uncurry_curry, lift_snd]
  refine ⟨evalAtVertex k X, h₁, uncurry_injective ?_⟩
  rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, uncurry_id_eq_ev, evalAtVertex,
    LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation, ← Category.assoc]
  conv_rhs => rw [← Category.id_comp ((ihom.ev (Δ[0] : SSet.{u})).app X)]
  congr 1
  exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)

/-- The evaluation of diagrams at a vertex of `K` is an isofibration. -/
theorem quasicategoryIsofibrations_ι_evalAtVertex [S.Quasicategory]
    (hp : quasicategoryIsofibrations p) (k : K _⦋0⦌) :
    quasicategoryIsofibrations (ι K p ≫ evalAtVertex k X) := by
  let i : (Δ[0] : SSet.{u}) ⟶ K := SSet.const k
  have : Mono i := by
    refine ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let sq := Functor.PullbackObjObj.ofHasPullback internalHom i p
  have hsq := LeanFormalizations.Quasicategories.quasicategoryIsofibrations_leibnizCotensor hp sq
  let c := curry (snd (Δ[0] : SSet.{u}) X)
  let d := curry (snd K S)
  have hc : (ι K p ≫ evalAtVertex k X) ≫ c = ι K p ≫ (pre i).app X := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, uncurry_pre_app, comp_evalAtVertex,
      ← Category.assoc]
    congr 1
  have hd : d ≫ (pre i).app S = curry (snd (Δ[0] : SSet.{u}) S) := by
    rw [curry_pre_app, whiskerRight_snd]
  have hc' : c ≫ (ihom _).map p = p ≫ curry (snd (Δ[0] : SSet.{u}) S) := by
    rw [← curry_natural_right, ← curry_natural_left, whiskerLeft_snd]
  obtain ⟨Z, f, g, π, pb, hf, hg, hπ⟩ : ∃ (Z : SSet.{u}) (f : Z ⟶ (ihom Δ[0]).obj X)
      (g : Z ⟶ (ihom K).obj S) (π : (ihom K).obj X ⟶ Z),
      IsPullback f g ((ihom Δ[0]).map p) ((pre i).app S) ∧ π ≫ f = (pre i).app X ∧
        π ≫ g = (ihom K).map p ∧ quasicategoryIsofibrations π :=
    ⟨sq.pt, sq.fst, sq.snd, sq.π, sq.isPullback, sq.π_fst, sq.π_snd, hsq⟩
  let m : X ⟶ Z := pb.lift c (p ≫ d) (by rw [Category.assoc, hd, hc'])
  have := isIso_curry_snd X
  have := isIso_curry_snd S
  have h₁ : IsPullback m p g d := by
    refine IsPullback.of_right (h₁₂ := f) (h₂₂ := (pre i).app S) ?_ (pb.lift_snd _ _ _) pb
    rw [pb.lift_fst, hd]
    exact IsPullback.of_horiz_isIso ⟨hc'⟩
  have h₂ : IsPullback (ι K p) (ι K p ≫ evalAtVertex k X) π m := by
    refine IsPullback.of_bot (h₃₁ := d) (v₂₁ := p) (v₂₂ := g) ?_ ?_ h₁.flip.flip
    · rw [ι_evalAtVertex_comp, hg]
      exact IsPullback.of_hasPullback _ _
    · refine pb.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, hf, pb.lift_fst, hc]
      · rw [Category.assoc, Category.assoc, hg, pb.lift_snd, ← Category.assoc,
          ι_evalAtVertex_comp]
        exact pullback.condition
  exact quasicategoryIsofibrations.of_isPullback h₂ hπ

end fiberwiseDiagrams

namespace fiberwiseSubdiagrams

variable {K : SSet.{u}} {p : X ⟶ S} {Q : (K ⟶ X) → Prop}

/-- The diagram at an endpoint of an edge of diagrams. -/
private theorem diagramProperty_yonedaEquiv_iff (e : (Δ[1] : SSet.{u}) ⟶ fiberwiseDiagrams K p)
    (i : Fin 2) :
    diagramProperty K p Q (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ i ≫ e))) ↔
      Q (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫
        uncurry (e ≫ fiberwiseDiagrams.ι K p)) := by
  have h : SSet.yonedaEquiv (stdSimplex.δ i ≫ e) =
      e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i.rev) := by
    have hi : (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
      fin_cases i
      · exact stdSimplex.δ_zero_eq_const
      · exact stdSimplex.δ_one_eq_const
    rw [hi, SSet.const_comp, SSet.yonedaEquiv_const]
  rw [h, ← LocalEquivalences.functionSpaceVertexEquiv_symm_app]
  rfl

/-- The closure condition for families of diagrams is the closure condition for the full
subcategory. -/
theorem isClosedUnderCartesianSources_diagramProperty (hp : IsCartesianFibration p)
    (hQ : IsClosedUnderCartesianSources p Q) :
    Quasicategory.IsClosedUnderCartesianSources (fiberwiseDiagrams.proj K p)
      (diagramProperty K p Q) := by
  intro e he h
  rw [diagramProperty_yonedaEquiv_iff] at h ⊢
  refine hQ _ (e ≫ fiberwiseDiagrams.proj K p) (fiberwiseDiagrams.uncurry_comp e) (fun k ↦ ?_) h
  rw [← comp_evalAtVertex, Category.assoc]
  exact (fiberwiseDiagrams.isCartesianEdge_proj_iff hp e).1 he k

/-- If `Q` is closed under the sources of Cartesian edges, then the diagrams with the property `Q`
in the fibers of a Cartesian fibration form a Cartesian fibration. -/
theorem isCartesianFibration_proj (hp : IsCartesianFibration p)
    (hQ : IsClosedUnderCartesianSources p Q) : IsCartesianFibration (proj K p Q) :=
  isCartesianFibration_fullSubcategory_ι_comp (fiberwiseDiagrams.isCartesianFibration_proj hp)
    (isClosedUnderCartesianSources_diagramProperty hp hQ)

/-- An edge of the simplicial set of diagrams with the property `Q` is Cartesian if and only if its
value at each vertex of `K` is `p`-Cartesian. -/
theorem isCartesianEdge_proj_iff [S.Quasicategory] (hp : IsCartesianFibration p)
    (hQ : IsClosedUnderCartesianSources p Q)
    (e : (Δ[1] : SSet.{u}) ⟶ fiberwiseSubdiagrams K p Q) :
    IsCartesianEdge (proj K p Q) e ↔ ∀ k : K _⦋0⦌, IsCartesianEdge p (e ≫ eval K p Q k) := by
  rw [proj, isCartesianEdge_fullSubcategory_ι_comp_iff
    (fiberwiseDiagrams.isCartesianFibration_proj hp)
      (isClosedUnderCartesianSources_diagramProperty hp hQ),
    fiberwiseDiagrams.isCartesianEdge_proj_iff hp]
  simp only [eval_eq, Category.assoc]

/-- A property that is closed under the sources of Cartesian edges is invariant under equivalences
of diagrams. -/
theorem isClosedUnderIsomorphisms_diagramProperty [S.Quasicategory] (hp : IsCartesianFibration p)
    (hQ : IsClosedUnderCartesianSources p Q) :
    (diagramProperty K p Q).IsClosedUnderIsomorphisms where
  of_iso {x y} i hx := by
    have hM := fiberwiseDiagrams.isCartesianFibration_proj (K := K) hp
    have := hM.innerFibration
    have := quasicategory_of_innerFibration (fiberwiseDiagrams.proj K p)
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨e, he⟩ :=
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.symm.hom
    have hi : IsIso (HomotopyCategory.homMk e) := he ▸ i.symm.isIso_hom
    have h := isClosedUnderCartesianSources_diagramProperty hp hQ (SSet.yonedaEquiv.symm e.edge)
      (isCartesianEdge_of_invStruct _ ((isIso_homMk_iff_nonempty_invStruct e).1 hi))
    rw [e.δ_zero_yonedaEquiv_symm, e.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h
    have h' := h hx
    rw [Equiv.apply_symm_apply] at h'
    exact h'

/-- The evaluation of the diagrams with the property `Q` at a vertex is a categorical fibration. -/
theorem isCategoricalFibration_eval [S.Quasicategory] (hp : IsCartesianFibration p)
    (hQ : IsClosedUnderCartesianSources p Q) (k : K _⦋0⦌) :
    IsCategoricalFibration (eval K p Q k) := by
  have hp' := hp.innerFibration
  have := quasicategory_of_innerFibration p
  have := (fiberwiseDiagrams.isCartesianFibration_proj (K := K) hp).innerFibration
  have := quasicategory_of_innerFibration (fiberwiseDiagrams.proj K p)
  have := isClosedUnderIsomorphisms_diagramProperty hp hQ
  rw [SimplicialMap.isCategoricalFibration_iff_categoricalFibrations, eval_eq]
  refine categoricalFibrations.comp_mem _ _ (categoricalFibrations_fullSubcategory_ι _) ?_
  exact (categoricalFibrations_iff_quasicategoryIsofibrations _).2
    (fiberwiseDiagrams.quasicategoryIsofibrations_ι_evalAtVertex hp.quasicategoryIsofibrations k)

/-! ### Fibers -/

/-- Let `T` be a simplicial subset of the maps from `K` to the fiber of `p` over `s`. Suppose that
`T` consists of the maps whose vertices have the property `Q` as diagrams in `X`. Then `T` is the
fiber over `s` of the diagrams with the property `Q`. -/
theorem exists_strictFiber_iso (s : S _⦋0⦌) (T : ((ihom K).obj (strictFiber p s)).Subcomplex)
    (hT : ∀ {A : SSet.{u}} (f : A ⟶ (ihom K).obj (strictFiber p s)),
      Subcomplex.range f ≤ T ↔ ∀ a : A _⦋0⦌,
        Q ((functionSpaceVertexEquiv K _).symm (f.app (op ⦋0⦌) a) ≫ pullback.fst _ _)) :
    ∃ e : strictFiber (proj K p Q) s ≅ (T : SSet.{u}),
      e.hom ≫ T.ι ≫ (ihom K).map (pullback.fst p (SSet.const s)) =
        pullback.fst _ _ ≫ (fiberwiseSubdiagrams K p Q).ι ≫ fiberwiseDiagrams.ι K p := by
  let c := leftFibrationCotensorFibreIso p K (SSet.const s)
  have hc : c.hom ≫ (ihom K).map (pullback.fst p (SSet.const s)) =
      pullback.fst _ _ ≫ fiberwiseDiagrams.ι K p := leftFibrationCotensorFibreIso_hom_fst _ _ _
  let j : strictFiber (proj K p Q) s ⟶ strictFiber (fiberwiseDiagrams.proj K p) s :=
    baseChangeMap rfl (SSet.const s)
  have hj : j ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (fiberwiseSubdiagrams K p Q).ι :=
    baseChangeMap_fst _ _
  have : Mono j := (MorphismProperty.monomorphisms SSet.{u}).of_isPullback
    (isPullback_baseChangeMap rfl _)
      (inferInstanceAs (Mono (fiberwiseSubdiagrams K p Q).ι))
  have key {A : SSet.{u}} (f : A ⟶ strictFiber (fiberwiseDiagrams.proj K p) s) (a : A _⦋0⦌) :
      (functionSpaceVertexEquiv K _).symm ((f ≫ c.hom).app (op ⦋0⦌) a) ≫ pullback.fst _ _ =
        (functionSpaceVertexEquiv K X).symm ((fiberwiseDiagrams.ι K p).app (op ⦋0⦌)
          ((pullback.fst (fiberwiseDiagrams.proj K p) (SSet.const s)).app (op ⦋0⦌)
            (f.app (op ⦋0⦌) a))) := by
    rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app, Category.assoc,
      ← uncurry_natural_right, Category.assoc, hc, ← Category.assoc,
      ← LocalEquivalences.functionSpaceVertexEquiv_symm_app]
    rfl
  have hr : Subcomplex.range (j ≫ c.hom) ≤ T := (hT _).2 fun a ↦ by
    rw [key]
    exact prop_baseChangeMap_ι (P := diagramProperty K p Q) a
  obtain ⟨l, hl⟩ : ∃ l : (T : SSet.{u}) ⟶ strictFiber (proj K p Q) s, l ≫ j = T.ι ≫ c.inv :=
    exists_comp_baseChangeMap_ι (P := diagramProperty K p Q) (T.ι ≫ c.inv) fun a ↦ by
      have h := (hT T.ι).1 (by simp) a
      rw [show T.ι = (T.ι ≫ c.inv) ≫ c.hom by simp, key] at h
      exact h
  refine ⟨⟨Subcomplex.lift _ hr, l, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono j, Category.assoc, hl, Subcomplex.lift_ι_assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono T.ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, hl,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  · rw [Subcomplex.lift_ι_assoc, Category.assoc, hc, ← Category.assoc, hj, Category.assoc]

end fiberwiseSubdiagrams

end HigherAlgebra.Quasicategory
