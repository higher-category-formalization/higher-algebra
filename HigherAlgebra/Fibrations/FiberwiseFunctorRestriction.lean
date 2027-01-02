module

public import HigherAlgebra.Fibrations.FiberwiseFunctors
public import HigherAlgebra.Fibrations.InvertedCocartesianEdges
public import HigherAlgebra.Quasicategory.FiberwiseRightAdjoints
public import HigherAlgebra.Quasicategory.FunctorRestriction
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.FunctorCotensors
import HigherAlgebra.Quasicategory.MapsOverBaseChange
import HigherAlgebra.Quasicategory.MapsOverPostcomposition
import HigherAlgebra.Quasicategory.TransportNaturality
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.CartesianSectionColimitComparison
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.FiniteLimitCompletionSelectedFibers
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Fiberwise equivalences of functor categories

Let `Θ : X ⟶ Y` be a map of coCartesian fibrations over an ∞-category `S` that preserves coCartesian
edges, and let `E` be an ∞-category. We consider the functors `X ⟶ E` and `Y ⟶ E` that invert the
coCartesian edges and have given properties on the fibers. If restriction along each map of fibers
`X_s ⟶ Y_s` is an equivalence between the functors with these properties, then restriction along `Θ`
induces an equivalence of the cores.

The functors on `Y` are the sections of the right fibration `fiberwiseFunctors` over `S`. So the
statement follows from the fact that a map of right fibrations is an equivalence if it is one on the
fibers.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.CocartesianSliceExponentials
open HigherToposTheory.FiniteLimitColimit (functorSubcategory restrictFunctors restrictFunctors_ι
  restrictFunctors_ι_assoc)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (rightFibrations vertexFiberMap
  hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences)
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory
  LeanFormalizations.Quasicategories.simplicialSliceMonoidalClosed

/-! ### Restriction along isomorphisms -/

/-- Equivalences of cores of functor categories do not depend on the choice of the sources up to
isomorphism. -/
private theorem weakEquivalences_core_restrictFunctors_iff {A B A' B' E : SSet.{u}} {f : A ⟶ B}
    {f' : A' ⟶ B'} {i : A' ⟶ A} {j : B' ⟶ B} [IsIso i] [IsIso j] (w : f' ≫ j = i ≫ f)
    {P : (B ⟶ E) → Prop} {Q : (A ⟶ E) → Prop} {P' : (B' ⟶ E) → Prop} {Q' : (A' ⟶ E) → Prop}
    (hP : ∀ F, P F ↔ P' (j ≫ F)) (hQ : ∀ F, Q F ↔ Q' (i ≫ F)) (h : ∀ F, P F → Q (f ≫ F))
    (h' : ∀ F, P' F → Q' (f' ≫ F)) :
    simplicialGeometricWeakEquivalences (equivalenceCoreMap (restrictFunctors f h)) ↔
      simplicialGeometricWeakEquivalences (equivalenceCoreMap (restrictFunctors f' h')) := by
  have := isIso_restrictFunctors i hQ
  have := isIso_restrictFunctors j hP
  have hw : restrictFunctors j (fun F ↦ (hP F).1) ≫ restrictFunctors f' h' =
      restrictFunctors f h ≫ restrictFunctors i fun F ↦ (hQ F).1 := by
    rw [← cancel_mono (functorSubcategory A' E Q').ι]
    simp only [Category.assoc, restrictFunctors_ι, restrictFunctors_ι_assoc,
      ← NatTrans.comp_app, ← pre_map, w]
  let e : Arrow.mk (restrictFunctors f h) ≅ Arrow.mk (restrictFunctors f' h') :=
    Arrow.isoMk (asIso (restrictFunctors j fun F ↦ (hP F).1))
      (asIso (restrictFunctors i fun F ↦ (hQ F).1)) hw
  exact simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (equivalenceCoreFunctor.mapArrow.mapIso e)

/-- The functors on `X` that invert the coCartesian edges and have the property `P s` on the fiber
over each vertex `s`. -/
@[expose] def IsFunctorOnFibers {S X E : SSet.{u}} (p : X ⟶ S)
    (P : ∀ s : S _⦋0⦌, (strictFiber p s ⟶ E) → Prop) (F : X ⟶ E) : Prop :=
  InvertsCocartesianEdges p F ∧ ∀ s, P s (pullback.fst p (SSet.const s) ≫ F)

/-! ### The map of right fibrations -/

variable {S X Y E K : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {Θ : X ⟶ Y} (w : Θ ≫ q = p)

/-- Restriction along a map `X ⟶ Y` over `S`, as a map of slice exponentials. -/
private theorem exists_exponential_restriction (E : SSet.{u}) :
    ∃ Φ : exponential q E ⟶ exponential p E, ∀ {K : SSet.{u}} (k : K ⟶ S)
      (g : Over.mk k ⟶ exponential q E),
      transposeEquiv p k E (g ≫ Φ) = baseChangeMap w k ≫ transposeEquiv q k E g := by
  let k₀ := (exponential q E).hom
  let u : Over.mk k₀ ⟶ exponential q E := 𝟙 _
  let Φ : Over.mk k₀ ⟶ exponential p E :=
    (transposeEquiv p k₀ E).symm (baseChangeMap w k₀ ≫ transposeEquiv q k₀ E u)
  refine ⟨Φ, fun {K} k g ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i : K ⟶ (exponential q E).left, i = g.left := ⟨_, rfl⟩
  have hk : i ≫ k₀ = k := hi ▸ Over.w g
  subst hk
  let g' : Over.mk (i ≫ k₀) ⟶ Over.mk k₀ := Over.homMk i rfl
  obtain rfl : g' = g := Over.OverMorphism.ext hi
  have h₁ : transposeEquiv p _ E (g' ≫ Φ) = pullbackRestriction p i k₀ ≫ transposeEquiv p k₀ E Φ :=
    transposeEquiv_precompose _ _ _
  have h₂ : transposeEquiv q _ E (g' ≫ u) = pullbackRestriction q i k₀ ≫ transposeEquiv q k₀ E u :=
    transposeEquiv_precompose _ _ _
  have h₃ : pullbackRestriction p i k₀ ≫ baseChangeMap w k₀ =
      baseChangeMap w (i ≫ k₀) ≫ pullbackRestriction q i k₀ := by
    apply pullback.hom_ext <;> simp
  rw [h₁, show g' = g' ≫ u from (Category.comp_id _).symm, h₂, Equiv.apply_symm_apply,
    ← Category.assoc, h₃, Category.assoc]

variable {P_X : ∀ s : S _⦋0⦌, (strictFiber p s ⟶ E) → Prop}
  {P_Y : ∀ s : S _⦋0⦌, (strictFiber q s ⟶ E) → Prop}

private theorem IsFiberwiseFunctor.baseChange
    (hΘ : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ Θ))
    (h : ∀ s G, P_Y s G → P_X s (baseChangeMap w (SSet.const s) ≫ G)) {k : K ⟶ S}
    {F : pullback q k ⟶ E} (hF : IsFiberwiseFunctor q P_Y k F) :
    IsFiberwiseFunctor p P_X k (baseChangeMap w k ≫ F) where
  inverts e he := by
    rw [← Category.assoc]
    refine hF.inverts _ ?_
    rw [Category.assoc, baseChangeMap_fst, ← Category.assoc]
    exact hΘ _ he
  property v := by
    have hv : fiberToPullback p k v ≫ baseChangeMap w k =
        baseChangeMap w (SSet.const _) ≫ fiberToPullback q k v := by
      apply pullback.hom_ext
      · simp only [Category.assoc, baseChangeMap_fst, fiberToPullback_fst,
          fiberToPullback_fst_assoc]
      · simp only [Category.assoc, baseChangeMap_snd, fiberToPullback_snd, SSet.comp_const]
    rw [← Category.assoc, hv, Category.assoc]
    exact h _ _ (hF.property v)

variable [S.Quasicategory] [E.Quasicategory]

/-- Restriction along `Θ` gives a map over `S` between the simplicial sets of functors on the
fibers. Under the identification of the spaces of maps from `K` over `S`, composition with this map
is the restriction along `X ×[S] K ⟶ Y ×[S] K`. -/
private theorem exists_fiberwiseFunctors_restriction (hp : IsCocartesianFibration p)
    (hq : IsCocartesianFibration q)
    (hΘ : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ Θ))
    (h : ∀ s G, P_Y s G → P_X s (baseChangeMap w (SSet.const s) ≫ G)) :
    ∃ Φ : (fiberwiseFunctors q P_Y : SSet.{u}) ⟶ (fiberwiseFunctors p P_X : SSet.{u}),
      Φ ≫ fiberwiseFunctorsProj p P_X = fiberwiseFunctorsProj q P_Y ∧
      ∀ {K : SSet.{u}} (k : K ⟶ S)
        (Ψ : overMappingSpace (Over.mk k) (Over.mk (fiberwiseFunctorsProj q P_Y)) ⟶
          overMappingSpace (Over.mk k) (Over.mk (fiberwiseFunctorsProj p P_X))),
        Ψ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (ihom K).map Φ →
        (simplicialGeometricWeakEquivalences Ψ ↔
          simplicialGeometricWeakEquivalences (equivalenceCoreMap (restrictFunctors
            (baseChangeMap w k) fun _ ↦ IsFiberwiseFunctor.baseChange w hΘ h (k := k)))) := by
  obtain ⟨Φ', hΦ'⟩ := exists_exponential_restriction w E
  let ι' : Over.mk (fiberwiseFunctorsProj q P_Y) ⟶ exponential q E :=
    Over.homMk (fiberwiseFunctors q P_Y).ι rfl
  have hr : Subcomplex.range (ι' ≫ Φ').left ≤ fiberwiseFunctors p P_X := by
    rw [range_le_fiberwiseFunctors_iff, hΦ']
    refine IsFiberwiseFunctor.baseChange w hΘ h ((range_le_fiberwiseFunctors_iff ι').1 ?_)
    rintro _ _ ⟨x, rfl⟩
    exact x.2
  refine ⟨Subcomplex.lift _ hr, ?_, fun {K} k Ψ hΨ ↦ ?_⟩
  · rw [← Category.assoc, Subcomplex.lift_ι]
    exact Over.w (ι' ≫ Φ')
  obtain ⟨e, he⟩ := exists_iso_equivalenceCore (P := P_Y) hq k
  obtain ⟨e', he'⟩ := exists_iso_equivalenceCore (P := P_X) hp k
  have hfam : familyToExponential Ψ = familyToExponential (𝟙 _) ≫ Φ' := by
    apply Over.OverMorphism.ext
    change uncurry (Ψ ≫ pullback.fst _ _) ≫ _ = (uncurry (𝟙 _ ≫ pullback.fst _ _) ≫ _) ≫ Φ'.left
    rw [hΨ, Category.id_comp]
    refine (congrArg (· ≫ _) (uncurry_natural_right _ _)).trans ?_
    rw [Category.assoc, Category.assoc, Subcomplex.lift_ι]
    rfl
  have hw : Ψ ≫ e'.hom = e.hom ≫ equivalenceCoreMap (restrictFunctors
      (baseChangeMap w k) fun _ ↦ IsFiberwiseFunctor.baseChange w hΘ h (k := k)) := by
    rw [← cancel_mono (equivalenceCore _).ι, ← cancel_mono (functorSubcategory _ E _).ι]
    have h₁ := he' _ Ψ
    have h₂ := he _ (𝟙 _)
    rw [Category.id_comp] at h₂
    simp only [Category.assoc, equivalenceCoreMap_ι_assoc, restrictFunctors_ι]
    rw [h₁, hfam, hΦ', ← Category.assoc (equivalenceCore _).ι, ← Category.assoc e.hom, h₂,
      curry_pre_app]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp [pullbackTensor]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [pullbackTensor]
  exact simplicialGeometricWeakEquivalences.arrow_mk_iso_iff (Arrow.isoMk e e' hw.symm)

omit [S.Quasicategory] [E.Quasicategory] in
/-- On `X` itself, the property `IsFiberwiseFunctor` is the conjunction of the two conditions. -/
private theorem isFiberwiseFunctor_id_iff (F : X ⟶ E) :
    IsFiberwiseFunctor p P_X (𝟙 S) (pullback.fst p (𝟙 S) ≫ F) ↔
      IsFunctorOnFibers p P_X F := by
  have hv (s : S _⦋0⦌) : fiberToPullback p (𝟙 S) s ≫ pullback.fst p (𝟙 S) ≫ F =
      pullback.fst p (SSet.const s) ≫ F := fiberToPullback_fst_assoc _ _ _ _
  refine ⟨fun h ↦ ⟨fun e he ↦ ?_, fun s ↦ hv s ▸ h.property s⟩,
    fun h ↦ ⟨fun e he ↦ ?_, fun s ↦ (hv s).symm ▸ h.2 s⟩⟩
  · have := h.inverts (pullback.lift e (e ≫ p) (by rw [Category.comp_id]))
      (by rwa [pullback.lift_fst])
    rwa [pullback.lift_fst_assoc] at this
  · rw [← Category.assoc]
    exact h.1 _ he

include w in
omit [S.Quasicategory] [E.Quasicategory] in
/-- The composite of a functor of `IsFunctorOnFibers` with a map that preserves coCartesian edges is
such a functor again. -/
theorem IsFunctorOnFibers.comp
    (hΘ : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ Θ))
    (h : ∀ s G, P_Y s G → P_X s (baseChangeMap w (SSet.const s) ≫ G)) {F : Y ⟶ E}
    (hF : IsFunctorOnFibers q P_Y F) : IsFunctorOnFibers p P_X (Θ ≫ F) := by
  have := ((isFiberwiseFunctor_id_iff F).2 hF).baseChange w hΘ h
  rwa [← Category.assoc, baseChangeMap_fst, Category.assoc, isFiberwiseFunctor_id_iff] at this

omit [S.Quasicategory] [E.Quasicategory] in
/-- On the fiber over `s`, the property `IsFiberwiseFunctor` is the given property `P s`. -/
private theorem isFiberwiseFunctor_const_iff (hp : IsCocartesianFibration p) (s : S _⦋0⦌)
    (F : strictFiber p s ⟶ E) : IsFiberwiseFunctor p P_X (SSet.const s : Δ[0] ⟶ S) F ↔ P_X s F := by
  have key (t : S _⦋0⦌) (ht : t = s) (g : strictFiber p t ⟶ strictFiber p s)
      (hg : g ≫ pullback.fst _ _ = pullback.fst _ _) : P_X t (g ≫ F) ↔ P_X s F := by
    subst ht
    rw [show g = 𝟙 _ from pullback.hom_ext (by rw [hg, Category.id_comp])
      (stdSimplex.isTerminalObj₀.hom_ext _ _), Category.id_comp]
  have hs (v : (Δ[0] : SSet.{u}) _⦋0⦌) : (SSet.const s : Δ[0] ⟶ S).app (op ⦋0⦌) v = s := by
    simp
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun e he ↦ ?_, fun v ↦ ?_⟩⟩
  · exact (key _ (hs _) _ (fiberToPullback_fst _ _ _)).1
      (h.property (stdSimplex.obj₀Equiv.symm 0))
  · have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp).1
    have := quasicategory_strictFiber (p := p) s
    have hΔ : (Δ[0] : SSet.{u}).Quasicategory :=
      (SSet.quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
        ⟨SSet.innerFibrations.of_isIso _⟩
    have : InnerFibration (pullback.snd p (SSet.const s : Δ[0] ⟶ S)) :=
      ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1
        (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp)).1
    obtain ⟨d, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
    have h₁ := (isCocartesianEdge_iff_of_isPullback hp
      (IsPullback.of_hasPullback p (SSet.const s : Δ[0] ⟶ S)) _).2 he
    have h₂ := nonempty_invStruct_of_isCocartesianEdge (Edge.mk' d) h₁
      ⟨(Edge.InvStruct.invStructId (stdSimplex.obj₀Equiv.symm 0)).ofEq
        (SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))⟩
    exact UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor
      ((EdgeClass.isEquivalenceEdge_edge_iff (Edge.mk' d)).2
        ((isIso_homMk_iff_nonempty_invStruct _).2 h₂)) F
  · exact (key _ (hs v) _ (fiberToPullback_fst _ _ _)).2 h

/-- If restriction along `Θ` is an equivalence on the fibers, then the property of functors on the
fibers of `X` is stable under transport if the one for `Y` is. -/
private theorem IsStableUnderTransport.of_restrictsEquivalently (hq : IsCocartesianFibration q)
    (hΘ : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ Θ))
    (hP_X : ∀ s {F G : strictFiber p s ⟶ E}, AreHomotopic F G → P_X s F → P_X s G)
    (hfib : ∀ s, RestrictsEquivalently (mapOnFibers w s) (P_Y s) (P_X s))
    (hT : IsStableUnderTransport q P_Y) : IsStableUnderTransport p P_X := by
  intro s t e T H hH F hF
  obtain ⟨G, hG, hGF⟩ := (hfib t).exists_areHomotopic hF
  obtain ⟨T', H', hH'⟩ := exists_isEdgeTransport hq e
  have h₁ := (hH.areHomotopic_comp_baseChangeMap hq w hΘ hH').comp_right G
  rw [Category.assoc, Category.assoc] at h₁
  exact hP_X s (h₁.symm.trans (hGF.comp_left T)) ((hfib s).choose _ (hT e hH' G hG))

/-- Let `Θ` be a map of coCartesian fibrations that preserves coCartesian edges. If restriction
along `Θ` is an equivalence on the fibers between functors with given properties, then restriction
along `Θ` is an equivalence on the cores of the categories of functors that invert the coCartesian
edges and have these properties on the fibers. -/
private theorem weakEquivalences_equivalenceCoreMap_restrictFunctors (hp : IsCocartesianFibration p)
    (hq : IsCocartesianFibration q)
    (hΘ : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ Θ))
    (hP_X : ∀ s {F G : strictFiber p s ⟶ E}, AreHomotopic F G → P_X s F → P_X s G)
    (hP_Y : ∀ s {F G : strictFiber q s ⟶ E}, AreHomotopic F G → P_Y s F → P_Y s G)
    (hfib : ∀ s, RestrictsEquivalently (mapOnFibers w s) (P_Y s) (P_X s))
    (hT : IsStableUnderTransport q P_Y) :
    simplicialGeometricWeakEquivalences (equivalenceCoreMap (restrictFunctors Θ
      fun _ ↦ IsFunctorOnFibers.comp w hΘ fun s ↦ (hfib s).choose)) := by
  have h (s) : ∀ G, P_Y s G → P_X s (baseChangeMap w (SSet.const s) ≫ G) := (hfib s).choose
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_fiberwiseFunctors_restriction w hp hq hΘ h
  have hr_X := rightFibrations_fiberwiseFunctorsProj hp hP_X
    (.of_restrictsEquivalently w hq hΘ hP_X hfib hT)
  have hr_Y := rightFibrations_fiberwiseFunctorsProj hq hP_Y hT
  let φ : Over.mk (fiberwiseFunctorsProj q P_Y) ⟶ Over.mk (fiberwiseFunctorsProj p P_X) :=
    Over.homMk Φ hΦ
  have hφ : RightFibrationPointwiseEquivalence φ := by
    intro v
    obtain ⟨s, rfl⟩ : ∃ s, v = SSet.const s :=
      ⟨SSet.yonedaEquiv v, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
    let k : Δ[0] ⟶ S := SSet.const s
    let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hv₀ : k.app (op ⦋0⦌) v₀ = s := by simp [k]
    have hA (K : SSet.{u}) (f g : K ⟶ Δ[0]) : f = g := stdSimplex.isTerminalObj₀.hom_ext _ _
    obtain ⟨e, he⟩ := exists_overMappingSpace_iso_fiber hA v₀ k (fiberwiseFunctorsProj q P_Y) hv₀
    obtain ⟨e', he'⟩ := exists_overMappingSpace_iso_fiber hA v₀ k (fiberwiseFunctorsProj p P_X) hv₀
    let Ψ : overMappingSpace (Over.mk k) (Over.mk (fiberwiseFunctorsProj q P_Y)) ⟶
        overMappingSpace (Over.mk k) (Over.mk (fiberwiseFunctorsProj p P_X)) :=
      pullback.lift (pullback.fst _ _ ≫ (ihom _).map Φ) (pullback.snd _ _) (by
        rw [Category.assoc, ← Functor.map_comp]
        change _ ≫ (ihom _).map (Φ ≫ fiberwiseFunctorsProj p P_X) = _
        rw [hΦ]
        exact pullback.condition)
    have hΨ : simplicialGeometricWeakEquivalences Ψ := by
      refine (hΦ' k Ψ (pullback.lift_fst _ _ _)).2
        ((weakEquivalences_core_restrictFunctors_iff (i := 𝟙 _) (j := 𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          (fun F ↦ ?_) (fun F ↦ ?_) (h s) _).1 ?_)
      · rw [Category.id_comp]; exact (isFiberwiseFunctor_const_iff hq s F).symm
      · rw [Category.id_comp]; exact (isFiberwiseFunctor_const_iff hp s F).symm
      · have := quasicategory_ihom (strictFiber p s) E
        have := quasicategory_ihom (strictFiber q s) E
        have : (functorSubcategory _ E (P_X s) : SSet.{u}).Quasicategory :=
          fullSubcategory_quasicategory _
        have : (functorSubcategory _ E (P_Y s) : SSet.{u}).Quasicategory :=
          fullSubcategory_quasicategory _
        exact simplicialGeometricWeakEquivalences_of_homotopyInverse
          (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
            (hfib s).choose_spec)
    have hs : Ψ ≫ e'.hom = e.hom ≫ vertexFiberMap _ _ φ.left φ.w (SSet.const s) := by
      apply pullback.hom_ext
      · have h₁ : (e.hom ≫ vertexFiberMap _ _ φ.left φ.w (SSet.const s)) ≫ pullback.fst _ _ =
            (e.hom ≫ pullback.fst _ _) ≫ Φ :=
          (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (isPullback_vertexFiberMap _ _ φ.left
            φ.w (SSet.const s)).w.symm).trans (Category.assoc _ _ _).symm)
        refine Eq.trans ?_ h₁.symm
        rw [Category.assoc, he', he]
        refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
        rw [Category.assoc, Category.assoc]
        exact congrArg (_ ≫ ·) (ihom_map_comp_evalAtVertex v₀ Φ)
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    obtain ⟨c, -⟩ := exists_iso_equivalenceCore (P := P_Y) hq k
    obtain ⟨c', -⟩ := exists_iso_equivalenceCore (P := P_X) hp k
    have hkan {A B C : SSet.{u}} [C.KanComplex] (a : A ≅ B) (b : A ≅ C) : B.KanComplex :=
      CartesianSectionComparison.kanComplex_of_iso (a.symm ≪≫ b)
    have := quasicategory_ihom (pullback q k) E
    have := quasicategory_ihom (pullback p k) E
    have : (functorSubcategory _ E (IsFiberwiseFunctor q P_Y k) : SSet.{u}).Quasicategory :=
      fullSubcategory_quasicategory _
    have : (functorSubcategory _ E (IsFiberwiseFunctor p P_X k) : SSet.{u}).Quasicategory :=
      fullSubcategory_quasicategory _
    have := LeanFormalizations.Quasicategories.kanComplex_equivalenceCore
      (functorSubcategory _ E (IsFiberwiseFunctor q P_Y k) : SSet.{u})
    have := LeanFormalizations.Quasicategories.kanComplex_equivalenceCore
      (functorSubcategory _ E (IsFiberwiseFunctor p P_X k) : SSet.{u})
    refine (@FiniteLimitColimit.homotopyInverse_iff_geometricWeakEquivalence _ _
      (hkan e c) (hkan e' c') _).2 ?_
    exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff (Arrow.isoMk e e' hs.symm)).1 hΨ
  have hcat : categoricalEquivalences Φ :=
    ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence φ hr_Y hr_X).1
      hφ).categoricalEquivalences
  have hfibration {A : SSet.{u}} {r : A ⟶ S} (hr : rightFibrations r) :
      SSet.categoricalFibrations r :=
    (categoricalFibrations_iff_quasicategoryIsofibrations _).2
      (quasicategoryIsofibrations_of_isRightFibration
        ((isRightFibration_iff_rightFibrations _).2 hr))
  have hquasi {A : SSet.{u}} {r : A ⟶ S} (hr : rightFibrations r) : A.Quasicategory :=
    have : InnerFibration r := ((quasicategoryIsofibrations_iff r).1
      ((categoricalFibrations_iff_quasicategoryIsofibrations r).1 (hfibration hr))).1
    quasicategory_of_innerFibration r
  have : (fiberwiseFunctors q P_Y : SSet.{u}).Quasicategory :=
    hquasi hr_Y
  have : (fiberwiseFunctors p P_X : SSet.{u}).Quasicategory :=
    hquasi hr_X
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_categoricalEquivalences_overMappingSpace_comp (a := 𝟙 S) hΦ hcat
    (hfibration hr_Y) (hfibration hr_X)
  have hcore := (hΦ' (𝟙 S) Ψ hΨ).1
    (simplicialGeometricWeakEquivalences_of_categoricalEquivalences hΨ')
  refine (weakEquivalences_core_restrictFunctors_iff (i := pullback.fst p (𝟙 S))
    (j := pullback.fst q (𝟙 S)) (baseChangeMap_fst w _) ?_ ?_ _ _).2 hcore
  · exact fun F ↦ (isFiberwiseFunctor_id_iff F).symm
  · exact fun F ↦ (isFiberwiseFunctor_id_iff F).symm

/-- Let `Θ` be a map of coCartesian fibrations over `S` that preserves coCartesian edges. If `Θ`
restricts equivalently to functors with given properties on each fiber, then it restricts
equivalently to the functors that invert the coCartesian edges and have these properties on the
fibers. -/
theorem restrictsEquivalently_of_fiberwise (hp : IsCocartesianFibration p)
    (hq : IsCocartesianFibration q)
    (hΘ : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ Θ))
    (hP_X : ∀ s {F G : strictFiber p s ⟶ E}, AreHomotopic F G → P_X s F → P_X s G)
    (hP_Y : ∀ s {F G : strictFiber q s ⟶ E}, AreHomotopic F G → P_Y s F → P_Y s G)
    (hfib : ∀ s, RestrictsEquivalently (mapOnFibers w s) (P_Y s) (P_X s))
    (hT : IsStableUnderTransport q P_Y) :
    RestrictsEquivalently Θ (IsFunctorOnFibers q P_Y) (IsFunctorOnFibers p P_X) := by
  have hmap (F) : IsFunctorOnFibers q P_Y F → IsFunctorOnFibers p P_X (Θ ≫ F) :=
    IsFunctorOnFibers.comp w hΘ fun s ↦ (hfib s).choose
  have hsub (A : SSet.{u}) (R : (A ⟶ E) → Prop) :
      (functorSubcategory A E R : SSet.{u}).Quasicategory :=
    have := quasicategory_ihom A E
    fullSubcategory_quasicategory _
  have := hsub Y
  have := hsub X
  have hcond {Z : SSet.{u}} {r : Z ⟶ S} (P : ∀ s : S _⦋0⦌, (strictFiber r s ⟶ E) → Prop)
      (K : SSet.{u}) (F : Z ⟶ (ihom K).obj E) :
      IsFunctorOnFibers r (fun s F ↦ ∀ k : K _⦋0⦌, P s (F ≫ evalAtVertex k E)) F ↔
        ∀ k : K _⦋0⦌, IsFunctorOnFibers r P (F ≫ evalAtVertex k E) := by
    simp only [IsFunctorOnFibers, InvertsCocartesianEdges, isEquivalenceEdge_ihom_iff,
      Category.assoc]
    exact ⟨fun h k ↦ ⟨fun e he ↦ h.1 e he k, fun s ↦ h.2 s k⟩,
      fun h ↦ ⟨fun e he k ↦ (h k).1 e he, fun s k ↦ (h k).2 s⟩⟩
  have test (K : SSet.{u}) : simplicialGeometricWeakEquivalences
      (equivalenceCoreMap ((ihom K).map (restrictFunctors Θ hmap))) := by
    have := quasicategory_ihom K E
    have hW := weakEquivalences_equivalenceCoreMap_restrictFunctors (E := (ihom K).obj E) w hp hq hΘ
      (P_X := fun s F ↦ ∀ k : K _⦋0⦌, P_X s (F ≫ evalAtVertex k E))
      (P_Y := fun s F ↦ ∀ k : K _⦋0⦌, P_Y s (F ≫ evalAtVertex k E))
      (fun s F G hFG hF k ↦ hP_X s (hFG.comp_right _) (hF k))
      (fun s F G hFG hF k ↦ hP_Y s (hFG.comp_right _) (hF k)) (fun s ↦ (hfib s).cotensor K)
      (fun s t e T H hH G hG k ↦ by rw [Category.assoc]; exact hT e hH _ (hG k))
    exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
      (equivalenceCoreFunctor.mapArrow.mapIso (nonempty_restrictFunctorsSwapArrowIso Θ
        (hcond P_Y K) (hcond P_X K) hmap _).some)).1 hW
  exact ⟨hmap, (categoricalEquivalences_iff_coreCotensorTests _).2 ⟨fun _ ↦ test _, fun _ ↦ test _⟩⟩

end

end HigherAlgebra.Fibrations
