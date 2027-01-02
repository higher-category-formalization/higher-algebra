module

public import HigherAlgebra.Fibrations.InvertedCocartesianEdges
public import HigherAlgebra.SimplicialSet.ConePoint
public import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint
import HigherAlgebra.Fibrations.ClassifiedFibers
import HigherAlgebra.Fibrations.FiberMaps
import HigherAlgebra.Limits.ConstantTransformations
import HigherAlgebra.Quasicategory.ColimitPreservingSubcategoryColimits
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherAlgebra.Quasicategory.FiberwiseEquivalence
-- Uses unexposed `uliftRightConeIso`.
import all HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter5.BicartesianClassificationDuality
import HigherToposTheory.Chapter6.CartesianSectionRelativeColimits
-- Uses unexposed `coconeLeg`.
import all HigherToposTheory.Chapter6.CatInfinityLexCocone
import HigherToposTheory.Chapter7.SheafStalks
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Restriction to the base of a colimit cone in `Cat_∞(𝒦)`

Let `q` be a coCartesian fibration over the right cone on `S`, classified by a colimit cone `d` in
`Cat_∞(𝒦)`, and let `E` be a quasicategory with `𝒦`-indexed colimits. There is no cardinal bound on
`𝒦`. We show that restriction to the part over `S` is an equivalence between the following two
quasicategories of functors that invert coCartesian edges
(`restrictsEquivalently_colimitConeBase`): those that preserve `𝒦`-indexed
colimits on the fiber over the cone point, and those that preserve them on all fibers over `S`.

Let `c` be a colimit cone in `Cat_∞` with the same diagram. It comes with a map to `d`, that is,
with a functor on the join of `S` and `Δ¹`. Let `r` be the fibration that this functor classifies.
The functors of the first kind on the fibration `q`, on `r`, and on the part of `r` over `c` are
all determined by their restriction to the fiber over a cofinal vertex. Therefore the universal
property of `d` identifies them with one another. For the colimit cone `c` restriction to the base
is an equivalence, and the parts of `q` and `r` over `S` agree.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open HigherAlgebra.Quasicategory HigherAlgebra.SimplicialSet HigherToposTheory
open HigherToposTheory.CocartesianSliceExponentials (isCocartesianEdge_iff_of_isPullback)
open HigherToposTheory.CocompletionInclusionAdjoint
open HigherToposTheory.FiniteLimitColimit
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (prefixPointJoinStdIso prefixPointJoinStdIso_vertex
  prefixPointJoinStdIso_base quasicategory_simplicialJoin uliftJoinIso_inr uliftJoinStdIso
  uliftJoinStdIso_naturality uliftStdIso)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Fibrations

private instance : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor

/-! ### Colimit preservation on the fibers -/

section Fibers

variable {𝒦 : ObjectProperty SSet.{u}} {X Y S T E : SSet.{u}}

variable [E.Quasicategory]

/-- The restriction of `G` to the fiber of `q` over `b` preserves `𝒦`-indexed colimits. -/
private abbrev PreservesAt (𝒦 : ObjectProperty SSet.{u}) (q : X ⟶ S) (b : S _⦋0⦌) (G : X ⟶ E) :
    Prop :=
  PreservesColimitsIndexedBy 𝒦 (pullback.fst q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ S) ≫ G)

private theorem preservesAt_comp_iff {p : X ⟶ S} {q : Y ⟶ T} (hp : IsCocartesianFibration p)
    (hq : IsCocartesianFibration q) {φ : X ⟶ Y} {g : S ⟶ T} (w : φ ≫ q = p ≫ g) {s : S _⦋0⦌}
    {t : T _⦋0⦌} (h : g.app _ s = t) (he : categoricalEquivalences (fiberMapOfEq w h)) (G : Y ⟶ E) :
    PreservesAt 𝒦 p s (φ ≫ G) ↔ PreservesAt 𝒦 q t G := by
  have := quasicategory_fiber hp s
  have := quasicategory_fiber hq t
  rw [PreservesAt, ← Category.assoc, ← fiberMapOfEq_fst w h, Category.assoc]
  exact preservesColimitsIndexedBy_comp_iff he _

private theorem preservesAt_comp_iff_of_isPullback {p : X ⟶ S} {q : Y ⟶ T}
    (hq : IsCocartesianFibration q) {φ : X ⟶ Y} {g : S ⟶ T} (pb : IsPullback φ p q g) {s : S _⦋0⦌}
    {t : T _⦋0⦌} (h : g.app _ s = t) (G : Y ⟶ E) :
    PreservesAt 𝒦 p s (φ ≫ G) ↔ PreservesAt 𝒦 q t G :=
  have hp := isCocartesianFibration_of_isPullback pb hq
  preservesAt_comp_iff hp hq pb.w h (categoricalEquivalences_fiberMapOfEq (Category.id_comp p)
    (categoricalEquivalences.id_mem _) hp hp pb (Category.id_comp φ) pb.w h) G

private theorem preservesAt_iff_transport {q : X ⟶ S} {b₀ b₁ : S _⦋0⦌} {e : Edge b₀ b₁} {T H}
    (hT : IsEdgeTransport q e T H) {G : X ⟶ E} (hG : InvertsCocartesianEdges q G) :
    PreservesAt 𝒦 q b₀ G ↔ PreservesColimitsIndexedBy 𝒦 (T ≫ pullback.fst q (SSet.const b₁) ≫ G) :=
  have h := areHomotopic_fiber_of_isEdgeTransport hT hG
  ⟨(·.of_areHomotopic h), (·.of_areHomotopic h.symm)⟩

/-- Transport along `e` relates restriction to the fibers over the two ends of `e`. -/
private theorem restrictsEquivalently_of_transport {q : X ⟶ S} {b₀ b₁ : S _⦋0⦌} {e : Edge b₀ b₁}
    {T H} (hT : IsEdgeTransport q e T H) {P : (X ⟶ E) → Prop}
    (hP : ∀ G, P G → InvertsCocartesianEdges q G) {A : SSet.{u}} (a : A ⟶ strictFiber q b₀)
    {R : (A ⟶ E) → Prop} (hR : ∀ {F G}, AreHomotopic F G → R F → R G)
    (h : RestrictsEquivalently ((a ≫ T) ≫ pullback.fst q (SSet.const b₁)) P R) :
    RestrictsEquivalently (a ≫ pullback.fst q (SSet.const b₀)) P R := by
  refine (RestrictsEquivalently.iff_of_homotopy (homotopyOfCylinder (a ▷ Δ[1] ≫ H) ?_ ?_)
    (fun F hF x ↦ ?_) hR).2 h
  · rw [ι₀_comp_assoc, hT.ι₀_comp]
  · rw [ι₁_comp_assoc, hT.ι₁_comp, Category.assoc]
  · change IsEquivalenceEdge ((_ ≫ a ▷ Δ[1] ≫ H) ≫ F)
    rw [← Category.assoc _ (a ▷ _), lift_whiskerRight, SSet.const_comp]
    exact hP F hF _ (hT.isCocartesianEdge _)

/-! Restriction equivalences between functors that invert coCartesian edges and preserve colimits
on certain fibers. -/

/-- Functors that invert coCartesian edges and preserve colimits on the fibers over the given
vertices. -/
private def Good (𝒦 : ObjectProperty SSet.{u}) (q : X ⟶ S) {I : Type*} (b : I → S _⦋0⦌)
    (G : X ⟶ E) : Prop :=
  InvertsCocartesianEdges q G ∧ ∀ i, PreservesAt 𝒦 q (b i) G

private theorem Good.of_areHomotopic {q : X ⟶ S} {I : Type*} {b : I → S _⦋0⦌} {F G : X ⟶ E}
    (h : AreHomotopic F G) (hF : Good 𝒦 q b F) : Good 𝒦 q b G :=
  ⟨fun e he ↦ (isEquivalenceEdge_iff_of_areHomotopic (h.comp_left e)).1 (hF.1 e he),
    fun i ↦ (hF.2 i).of_areHomotopic (h.comp_left _)⟩

omit [E.Quasicategory] in
private theorem good_unit_iff (q : X ⟶ S) (b : S _⦋0⦌) (G : X ⟶ E) :
    Good 𝒦 q (fun _ : Unit ↦ b) G ↔ InvertsCocartesianEdges q G ∧ PreservesAt 𝒦 q b G :=
  and_congr_right fun _ ↦ ⟨fun h ↦ h (), fun h _ ↦ h⟩

private theorem restrictsEquivalently_fiber {q : X ⟶ S} (hq : IsCocartesianFibration q) (v : S _⦋0⦌)
    (hv : IsCofinal (SSet.const v : (Δ[0] : SSet.{u}) ⟶ S)) {P : (X ⟶ E) → Prop}
    {R : (strictFiber q v ⟶ E) → Prop}
    (hP : ∀ G, P G ↔ InvertsCocartesianEdges q G ∧ R (pullback.fst q (SSet.const v) ≫ G)) :
    RestrictsEquivalently (pullback.fst q (SSet.const v)) P R := by
  obtain rfl : P = _ := funext fun G ↦ propext (hP G)
  exact restrictsEquivalently_of_cocartesianFiber (.of_hasPullback q (SSet.const v)) hq hv R

private theorem Good.comp {p : X ⟶ S} {q : Y ⟶ T} (hp : IsCocartesianFibration p)
    (hq : IsCocartesianFibration q) {φ : X ⟶ Y}
    (hφ : ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ φ)) {g : S ⟶ T}
    (w : φ ≫ q = p ≫ g) {I : Type*} {b : I → S _⦋0⦌} {b' : I → T _⦋0⦌}
    (h : ∀ i, g.app _ (b i) = b' i) (he : ∀ i, categoricalEquivalences (fiberMapOfEq w (h i)))
    {G : Y ⟶ E} (hG : Good 𝒦 q b' G) : Good 𝒦 p b (φ ≫ G) :=
  ⟨hG.1.comp hφ, fun i ↦ (preservesAt_comp_iff hp hq w (h i) (he i) G).2 (hG.2 i)⟩

/-- A map of fibrations that is an equivalence on the fibers over two corresponding cofinal
vertices. -/
private theorem restrictsEquivalently_of_cofinal {p : X ⟶ S} {q : Y ⟶ T}
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q) {φ : X ⟶ Y}
    (hφ : ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ φ)) {g : S ⟶ T}
    (w : φ ≫ q = p ≫ g) {v : S _⦋0⦌} {v' : T _⦋0⦌} (h : g.app _ v = v')
    (he : categoricalEquivalences (fiberMapOfEq w h))
    (hv : IsCofinal (SSet.const v : (Δ[0] : SSet.{u}) ⟶ S))
    (hv' : IsCofinal (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ T)) :
    RestrictsEquivalently (E := E) φ (Good 𝒦 q fun _ : Unit ↦ v') (Good 𝒦 p fun _ : Unit ↦ v) := by
  have := quasicategory_fiber hp v
  have := quasicategory_fiber hq v'
  have inv {A : SSet.{u}} {F G : A ⟶ E} (h : AreHomotopic F G)
    (hF : PreservesColimitsIndexedBy 𝒦 F) := hF.of_areHomotopic h
  refine .of_comp_left (restrictsEquivalently_fiber hp _ hv (good_unit_iff p v)) ?_
    fun G hG ↦ hG.comp hp hq hφ w (fun _ ↦ h) fun _ ↦ he
  · rw [← fiberMapOfEq_fst w h]
    exact .comp (restrictsEquivalently_fiber hq _ hv' (good_unit_iff q v'))
      (.of_categoricalEquivalences he (fun G ↦ (preservesColimitsIndexedBy_comp_iff he G).symm) inv)

/-- A map of fibrations over `S` that is an equivalence on all fibers. -/
private theorem restrictsEquivalently_of_fiberEquivalences {p : X ⟶ S} {q : Y ⟶ S}
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q) {φ : X ⟶ Y} (w : φ ≫ q = p)
    (hφ : ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ φ))
    (he : ∀ s, categoricalEquivalences
      (fiberMapOfEq (g := 𝟙 S) (s := s) (t := s) (w.trans (Category.comp_id p).symm) rfl)) :
    RestrictsEquivalently (E := E) φ (Good 𝒦 q id) (Good 𝒦 p id) := by
  have hφe : categoricalEquivalences φ := categoricalEquivalences_of_forall_fiber hp hq w hφ
    fun s ↦ by
      convert he s
      exact pullback.hom_ext (by simp [fiberMapOfEq_fst]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h (G : Y ⟶ E) (hG : Good 𝒦 q id G) : Good 𝒦 p id (φ ≫ G) :=
    hG.comp hp hq hφ _ (fun _ ↦ rfl) he
  refine .of_and (restrictsEquivalently_of_over hp hq w hφe hφ) (fun G ↦ ?_) (fun _ h ↦ h.1)
    Good.of_areHomotopic
  exact ⟨fun hG ↦ ⟨hG.1, h G hG⟩, fun hG ↦ ⟨hG.1, fun s ↦
    (preservesAt_comp_iff hp hq _ rfl (he s) G).1 (hG.2.2 s)⟩⟩

end Fibers

/-! ### Edges of cones and their universe lift -/

section Cones

variable {K X : SSet.{u}}

/-- An edge of a right cone that ends at the cone point is determined by its source. -/
private theorem rightCone_edge_ext {e e' : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K}
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ e = stdSimplex.δ (1 : Fin 2) ≫ e')
    (h : stdSimplex.δ (0 : Fin 2) ≫ e = simplicialRightConePoint.app K)
    (h' : stdSimplex.δ (0 : Fin 2) ≫ e' = simplicialRightConePoint.app K) : e = e' := by
  have inr {e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K}
      (h : stdSimplex.δ (0 : Fin 2) ≫ e = simplicialRightConePoint.app K) :
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (prefixPointJoinStdIso 0).hom ≫ e =
        stdSimplex.isTerminalObj₀.from Δ[0] ≫ simplicialJoinInr K Δ[0] :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e) (prefixPointJoinStdIso_base 0)).trans
      (h.trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)))))
  have inl (e : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K) :
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (prefixPointJoinStdIso 0).hom ≫ e =
        stdSimplex.δ (1 : Fin 2) ≫ e :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) prefixPointJoinStdIso_vertex)
  exact (cancel_epi (prefixPointJoinStdIso 0).hom).1
    (simplicialJoin_hom_rightCone_ext ((inl e).trans (h₀.trans (inl e').symm)) (inr h) (inr h'))

private theorem uliftJoinStdIso_inr (K : SSet.{u}) (n : SimplexCategory) :
    (uliftStdIso.{u, u + 1} n).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialJoinInr K (stdSimplex.obj n)) ≫
        (uliftJoinStdIso.{u, u + 1} K n).hom =
      simplicialJoinInr ((SSet.uliftFunctor.{u + 1, u}).obj K) (stdSimplex.obj n) := by
  refine (Iso.inv_comp_eq _).2 ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (uliftJoinIso_inr.{u, u + 1} K (stdSimplex.obj n))).trans ?_))
  exact LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 _) (uliftStdIso n).hom

private theorem yonedaEquiv_uliftStdIso_inv_comp {Y : SSet.{u + 1}} {n : ℕ}
    (e : (Δ[n] : SSet.{u}) ⟶ K) (χ : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ Y) :
    SSet.yonedaEquiv ((uliftStdIso.{u, u + 1} ⦋n⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map e ≫ χ) =
      χ.app (op ⦋n⦌) (ULift.up (SSet.yonedaEquiv e)) := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

/-- The universe lift of the edge from `s` to the cone point is the edge of the lifted cone. -/
private theorem ulift_coconeLeg (K : SSet.{u}) (s : K _⦋0⦌) :
    (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map
        (coconeLeg (𝟙 (simplicialRightCone K)) (SSet.yonedaEquiv.symm s)) ≫
        (uliftRightConeIso.{u, u + 1} K).hom =
      coconeLeg (𝟙 _) (SSet.yonedaEquiv.symm (ULift.up s)) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let l := coconeLeg (𝟙 (simplicialRightCone K)) (SSet.yonedaEquiv.symm s)
  let i := (uliftRightConeIso.{u, u + 1} K).hom
  have hδ (j : Fin 2) : stdSimplex.δ j ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map l ≫ i =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ L.map (stdSimplex.δ j ≫ l) ≫ i := by
    rw [L.map_comp, Category.assoc]
    rfl
  refine rightCone_edge_ext ((hδ 1).trans ?_) ((hδ 0).trans ?_) ?_
  · rw [coconeLeg_source, coconeLeg_source, Category.comp_id, Category.comp_id, L.map_comp]
    have h : (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ L.map (SSet.yonedaEquiv.symm s) =
        SSet.yonedaEquiv.symm (ULift.up s) :=
      (Equiv.eq_symm_apply _).2 (congrArg ULift.up (Equiv.apply_symm_apply SSet.yonedaEquiv s))
    rw [Category.assoc, ← Category.assoc, h]
    exact congrArg (_ ≫ ·) ((Iso.comp_inv_eq _).1 (uliftRightConeIso_diagram.{u, u + 1} K)).symm
  · rw [coconeLeg_target, Category.comp_id]
    exact uliftJoinStdIso_inr K ⦋0⦌
  · exact (coconeLeg_target _ _).trans (Category.comp_id _)

/-- The edge from a vertex of `K` to the cone point of the right cone on `K`. -/
private noncomputable def coneEdge (s : K _⦋0⦌) :
    Edge ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) s) (simplicialRightConeVertex K) where
  edge := SSet.yonedaEquiv (coconeLeg (𝟙 _) (SSet.yonedaEquiv.symm s))
  src_eq := by
    change (simplicialRightCone K).δ 1 _ = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, coconeLeg_source]
    exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))
  tgt_eq := by
    change (simplicialRightCone K).δ 0 _ = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, coconeLeg_target]
    rfl

/-- The cone vertex of the right cone is a right cone point. So it is cofinal. -/
theorem isRightConePoint_rightConeVertex (K : SSet.{u}) :
    IsRightConePoint (SSet.const (simplicialRightConeVertex K) : (Δ[0] : SSet.{u}) ⟶ _) := by
  have h : SSet.const (simplicialRightConeVertex K) = simplicialRightConePoint.app K :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  rw [h]
  exact isRightConePoint_simplicialJoinInr K

/-- The value of a functor on the cone over `K` at the edge from `s` to the cone point. -/
private theorem classifier_coneEdge
    (c : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ catInfinity.{u})
    (s : K _⦋0⦌) :
    ((uliftRightConeIso.{u, u + 1} K).hom ≫ c).app (op ⦋1⦌) (ULift.up (coneEdge s).edge) =
      SSet.yonedaEquiv (catInfinityEdgeOf (coconeLegFunctor c (ULift.up s))) := by
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (coconeLeg_eq_edgeEquiv c (ULift.up s)))
  have h := congrArg (· ≫ c) (ulift_coconeLeg K s)
  have h' : coconeLeg (𝟙 _) (SSet.yonedaEquiv.symm (ULift.up s)) ≫ c =
      coconeLeg c (SSet.yonedaEquiv.symm (ULift.up s)) := by
    simp only [coconeLeg, Category.assoc]
    exact congrArg ((prefixPointJoinStdIso 0).inv ≫ _ ≫ ·) (Category.id_comp c)
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (h.trans h'))
  exact (yonedaEquiv_uliftStdIso_inv_comp _ _).symm

end Cones

/-! ### Colimit cones in `Cat_∞(𝒦)` -/

section Cone

variable {S Y_cone Y_base E : SSet.{u}} [S.Quasicategory] [E.Quasicategory]
  {𝒦 : ObjectProperty SSet.{u}}
  {q_cone : Y_cone ⟶ simplicialRightCone S} {q_base : Y_base ⟶ S} {i_base : Y_base ⟶ Y_cone}

section Apex

variable {W B S E : SSet.{u}}
  {𝒦 : ObjectProperty SSet.{u}} {r : W ⟶ B}
  {χ : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶ catInfinity.{u}}

variable [S.Quasicategory] [B.Quasicategory] [E.Quasicategory]

/-- Let `c` be the cone obtained by restricting `χ` along `j`. Transport along an edge that starts
at the image of the cone point corresponds to the functor `F` that `χ` assigns to this edge, and the
legs of `c` correspond to transport along the edges of the cone. -/
private theorem restrictsEquivalently_transport (hr : ClassifiesCocartesianFibration r χ)
    {j : simplicialRightCone S ⟶ B}
    {c : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj S) ⟶ catInfinity.{u}}
    (hj : (SSet.uliftFunctor.{u + 1, u}).map j ≫ χ = (uliftRightConeIso.{u, u + 1} S).hom ≫ c)
    {v : B _⦋0⦌} (e : Edge (j.app (op ⦋0⦌) (simplicialRightConeVertex S)) v) {T H}
    (hT : IsEdgeTransport r e T H) {D : SmallQuasicategory.{u}} {F : (coconeApex c).1 ⟶ D.1}
    (he : χ.app (op ⦋1⦌) (ULift.up e.edge) = SSet.yonedaEquiv (catInfinityEdgeOf F))
    (hF : RestrictsEquivalently (E := E) F (PreservesColimitsIndexedBy 𝒦)
      (PreservesColimitsOnLegs 𝒦 c E))
    {t : ∀ s, strictFiber (pullback.snd r j) ((simplicialRightConeDiagram.app S).app (op ⦋0⦌) s) ⟶
      strictFiber (pullback.snd r j) (simplicialRightConeVertex S)}
    {h : ∀ _ : S _⦋0⦌, strictFiber (pullback.snd r j) _ ⊗ Δ[1] ⟶ _}
    (ht : ∀ s, IsEdgeTransport (pullback.snd r j) (coneEdge s) (t s) (h s)) :
    RestrictsEquivalently (E := E) (fiberMapOfEq pullback.condition rfl ≫ T)
      (PreservesColimitsIndexedBy 𝒦) fun G ↦ ∀ s, PreservesColimitsIndexedBy 𝒦 (t s ≫ G) := by
  have pb := IsPullback.of_hasPullback r j
  have := quasicategory_fiber hr.1
  have := quasicategory_fiber (isCocartesianFibration_of_isPullback pb hr.1)
  have : (simplicialRightCone S).Quasicategory := quasicategory_simplicialJoin S Δ[0]
  have hjs (s : S _⦋0⦌) : χ.app (op ⦋1⦌) (ULift.up ((coneEdge s).map j).edge) =
      SSet.yonedaEquiv (catInfinityEdgeOf (coconeLegFunctor c (ULift.up s))) := by
    rw [← classifier_coneEdge c s, ← hj]
    rfl
  obtain ⟨Ψ, hΨ, hΨT⟩ := exists_canonicalFiberEquivalences hr
  choose t' h' ht' using fun s ↦ exists_isEdgeTransport hr.1 ((coneEdge s).map j)
  let m (b) : strictFiber (pullback.snd r j) b ⟶ strictFiber r (j.app _ b) :=
    fiberMapOfEq pullback.condition rfl
  have hm (b) : IsIso (m b) := isIso_fiberMapOfEq pb rfl
  let Φ := Ψ _ _ (vertexEquiv_of_edge e he).1 ≫ inv (m _)
  let Φs (s) := Ψ _ _ (vertexEquiv_of_edge _ (hjs s)).1 ≫ inv (m _)
  have hΦ : categoricalEquivalences Φ :=
    comp_mem _ _ _ (hΨ _ _ _) (categoricalEquivalences.of_isIso _)
  have hΦs (s) : categoricalEquivalences (Φs s) :=
    comp_mem _ _ _ (hΨ _ _ _) (categoricalEquivalences.of_isIso _)
  have hΦm : Φ ≫ m _ = Ψ _ _ (vertexEquiv_of_edge e he).1 := by simp [Φ]
  have hΦsm (s) : Φs s ≫ m _ = Ψ _ _ (vertexEquiv_of_edge _ (hjs s)).1 := by simp [Φs]
  have key (s) : AreHomotopic (Φs s ≫ t s) (coconeLegFunctor c (ULift.up s) ≫ Φ) := by
    have h₁ : AreHomotopic (t s ≫ m _) (m _ ≫ t' s) := areHomotopic_fiberMapOfEq hr.1
      pullback.condition (fun e he ↦
        (isCocartesianEdge_iff_of_isPullback hr.1 pb e).1 he)
      rfl (ht s) (ht' s) rfl rfl
    have h₂ := hΨT _ (ht' s) _ (hjs s) (vertexEquiv_of_edge _ (hjs s)).1
      (vertexEquiv_of_edge e he).1
    have h₃ := h₁.comp_left (Φs s)
    rw [← Category.assoc, ← Category.assoc, hΦsm] at h₃
    have h₄ := (h₃.trans h₂).comp_right (inv (m _))
    simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using h₄
  have hR (G) : (∀ s, PreservesColimitsIndexedBy 𝒦 (t s ≫ G)) ↔
      PreservesColimitsOnLegs 𝒦 c E (Φ ≫ G) := by
    have : ∀ s, (coconeStage c (ULift.up s)).1.Quasicategory := fun s ↦ (coconeStage c _).2
    refine ⟨fun h ⟨s⟩ ↦ ?_, fun h s ↦ ?_⟩
    · have := (preservesColimitsIndexedBy_comp_iff (hΦs s) _).2 (h s)
      rw [← Category.assoc] at this ⊢
      exact this.of_areHomotopic ((key s).comp_right G)
    · have := h (ULift.up s)
      refine (preservesColimitsIndexedBy_comp_iff (hΦs s) _).1 ?_
      rw [← Category.assoc] at this ⊢
      exact this.of_areHomotopic ((key s).symm.comp_right G)
  have hT' : AreHomotopic (F ≫ Ψ _ _ (vertexEquiv_of_edge e he).2) (Φ ≫ m _ ≫ T) := by
    rw [← Category.assoc, hΦm]
    exact (hΨT e hT F he _ _).symm
  have inv {G₁ G₂ : (coconeApex c).1 ⟶ E} (h : AreHomotopic G₁ G₂) :=
    (preservesColimitsOnLegs_iff_of_areHomotopic 𝒦 c (E := ⟨E, inferInstance⟩) h).1
  have : D.1.Quasicategory := D.2
  have h₁ := RestrictsEquivalently.of_areHomotopic hT' inv (.comp
    (.of_categoricalEquivalences (hΨ _ _ _)
      (fun G ↦ (preservesColimitsIndexedBy_comp_iff (hΨ _ _ _) G).symm)
      (fun h hG ↦ hG.of_areHomotopic h)) hF)
  refine .of_comp_left (.of_categoricalEquivalences hΦ hR inv) h₁ fun G hG ↦ (hR _).2 ?_
  obtain ⟨h, -⟩ := h₁
  exact Category.assoc Φ _ G ▸ h G hG

/-- Let the restriction of `χ` along `j` be the cone `c`, and let `χ` assign the functor `F` to an
edge from the image of the cone point to a cofinal vertex `v`. Restriction to the part over the cone
identifies the functors that preserve colimits on the fiber over `v` with the functors that preserve
colimits on the fibers over the base of the cone. -/
private theorem restrictsEquivalently_cone (hr : ClassifiesCocartesianFibration r χ)
    {j : simplicialRightCone S ⟶ B}
    {c : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj S) ⟶ catInfinity.{u}}
    (hj : (SSet.uliftFunctor.{u + 1, u}).map j ≫ χ = (uliftRightConeIso.{u, u + 1} S).hom ≫ c)
    {v : B _⦋0⦌} (e : Edge (j.app (op ⦋0⦌) (simplicialRightConeVertex S)) v)
    (hv : IsCofinal (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B))
    {D : SmallQuasicategory.{u}} {F : (coconeApex c).1 ⟶ D.1}
    (he : χ.app (op ⦋1⦌) (ULift.up e.edge) = SSet.yonedaEquiv (catInfinityEdgeOf F))
    (hF : RestrictsEquivalently (E := E) F (PreservesColimitsIndexedBy 𝒦)
      (PreservesColimitsOnLegs 𝒦 c E)) :
    RestrictsEquivalently (E := E) (pullback.fst r j) (Good 𝒦 r fun _ : Unit ↦ v)
      (Good 𝒦 (pullback.snd r j) ((simplicialRightConeDiagram.app S).app (op ⦋0⦌))) := by
  have pb := IsPullback.of_hasPullback r j
  have hq := isCocartesianFibration_of_isPullback pb hr.1
  have : (simplicialRightCone S).Quasicategory := quasicategory_simplicialJoin S Δ[0]
  obtain ⟨T, H, hT⟩ := exists_isEdgeTransport hr.1 e
  choose t h ht using fun s : S _⦋0⦌ ↦ exists_isEdgeTransport hq (coneEdge s)
  have h₁ := restrictsEquivalently_of_transport hT (fun G hG ↦ hG.1) _
    (fun h hF s ↦ (hF s).of_areHomotopic (h.comp_left _))
    ((restrictsEquivalently_fiber hr.1 v hv (good_unit_iff r v)).comp
      (restrictsEquivalently_transport hr hj e hT he hF ht))
  rw [fiberMapOfEq_fst] at h₁
  refine .of_comp_left (restrictsEquivalently_fiber
    (R := fun G ↦ ∀ s, PreservesColimitsIndexedBy 𝒦 (t s ≫ G)) hq _
    (isRightConePoint_rightConeVertex S).isCofinal fun G ↦ and_congr_right fun hG ↦
      forall_congr' fun s ↦ preservesAt_iff_transport (ht s) hG) h₁ fun G hG ↦ ?_
  have hG' := hG.1.comp fun e ↦ (isCocartesianEdge_iff_of_isPullback hr.1 pb e).1
  refine ⟨hG', fun s ↦ (preservesAt_iff_transport (ht s) hG').2 ?_⟩
  have := h₁.choose G hG s
  rwa [Category.assoc] at this

end Apex

omit [S.Quasicategory] in
private theorem restrictsEquivalently_base {W₀ W₁ : SSet.{u}} {p : W₀ ⟶ simplicialRightCone S}
    {q : W₁ ⟶ S} {i : W₁ ⟶ W₀} (pb : IsPullback i q p (simplicialRightConeDiagram.app S))
    {c : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj S) ⟶ catInfinity.{u}}
    (hc : IsColimitDiagram c)
    (hp : ClassifiesCocartesianFibration p ((uliftRightConeIso.{u, u + 1} S).hom ≫ c)) :
    RestrictsEquivalently (E := E) i
      (Good 𝒦 p ((simplicialRightConeDiagram.app S).app (op ⦋0⦌))) (Good 𝒦 q id) := by
  have h (G : W₀ ⟶ E) (hG : InvertsCocartesianEdges p G) :
      Good 𝒦 p ((simplicialRightConeDiagram.app S).app (op ⦋0⦌)) G ↔ Good 𝒦 q id (i ≫ G) :=
    ⟨fun hG ↦ ⟨hG.1.comp fun e ↦ (isCocartesianEdge_iff_of_isPullback hp.1 pb e).1, fun s ↦
      (preservesAt_comp_iff_of_isPullback hp.1 pb rfl G).2 (hG.2 s)⟩,
    fun hG' ↦ ⟨hG, fun s ↦ (preservesAt_comp_iff_of_isPullback hp.1 pb rfl G).1 (hG'.2 s)⟩⟩
  exact .of_and (restrictsEquivalently_of_colimitCone pb hc hp)
    (fun G ↦ ⟨fun hG ↦ ⟨hG.1, (h G hG.1).1 hG⟩, fun hG ↦ (h G hG.1).2 hG.2⟩) (fun _ h ↦ h.1)
    Good.of_areHomotopic

/-- The comparison for a fibration `r` that contains a colimit cone `c` and the fibration `q_cone`
over two cones in the base with a common diagram, and an edge between the two cone points. -/
private theorem restrictsEquivalently_of_interval {W B : SSet.{u}} [B.Quasicategory]
    (hpb_base : IsPullback i_base q_base q_cone (simplicialRightConeDiagram.app S))
    {colimBarK : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj S) ⟶
      catInfinityColimit.{u} 𝒦}
    (hclass : ClassifiesCocartesianFibration q_cone
      ((uliftRightConeIso.{u, u + 1} S).hom ≫ colimBarK ≫ catInfinityColimitToCatInfinity 𝒦))
    {r : W ⟶ B} {χ : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶ catInfinity.{u}}
    (hr : ClassifiesCocartesianFibration r χ) {j₀ j₁ : simplicialRightCone S ⟶ B}
    (hjS : simplicialRightConeDiagram.app S ≫ j₁ = simplicialRightConeDiagram.app S ≫ j₀)
    {c : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj S) ⟶ catInfinity.{u}}
    (hc : IsColimitDiagram c)
    (hj₀ : (SSet.uliftFunctor.{u + 1, u}).map j₀ ≫ χ = (uliftRightConeIso.{u, u + 1} S).hom ≫ c)
    (hj₁ : (SSet.uliftFunctor.{u + 1, u}).map j₁ ≫ χ =
      (uliftRightConeIso.{u, u + 1} S).hom ≫ colimBarK ≫ catInfinityColimitToCatInfinity 𝒦)
    (e : Edge (j₀.app (op ⦋0⦌) (simplicialRightConeVertex S))
      (j₁.app (op ⦋0⦌) (simplicialRightConeVertex S)))
    (hv : IsCofinal (SSet.const (j₁.app (op ⦋0⦌) (simplicialRightConeVertex S)) :
      (Δ[0] : SSet.{u}) ⟶ B)) {D : SmallQuasicategory.{u}} {F : (coconeApex c).1 ⟶ D.1}
    (he : χ.app (op ⦋1⦌) (ULift.up e.edge) = SSet.yonedaEquiv (catInfinityEdgeOf F))
    (hF : RestrictsEquivalently (E := E) F (PreservesColimitsIndexedBy 𝒦)
      (PreservesColimitsOnLegs 𝒦 c E)) :
    RestrictsEquivalently (E := E) i_base (Good 𝒦 q_cone fun _ : Unit ↦ simplicialRightConeVertex S)
      (Good 𝒦 q_base id) := by
  have pb₀ := IsPullback.of_hasPullback r j₀
  have pb₁ := IsPullback.of_hasPullback r j₁
  have hr₀ := (congrArg (ClassifiesCocartesianFibration _) hj₀).mp (hr.of_isPullback pb₀)
  have hr₁ := (congrArg (ClassifiesCocartesianFibration _) hj₁).mp (hr.of_isPullback pb₁)
  have h₀ := restrictsEquivalently_cone (𝒦 := 𝒦) (E := E) hr hj₀ e hv he hF
  have pbS := IsPullback.of_hasPullback (pullback.snd r j₀) (simplicialRightConeDiagram.app S)
  have h₁ := h₀.comp (restrictsEquivalently_base pbS hc hr₀)
  -- The given fibration `q_cone` is the base change of `r` along the second end of the interval.
  obtain ⟨f, hf, hfe, hfc⟩ :=
    exists_equivalence_over_of_op (hclass.cartesianFibrationsEquivalent_op hr₁)
  let φ := f ≫ pullback.fst r j₁
  have w : φ ≫ r = q_cone ≫ j₁ := by rw [Category.assoc, pb₁.w, ← Category.assoc, hf]
  have hφ (a) (ha : IsCocartesianEdge q_cone a) : IsCocartesianEdge r (a ≫ φ) := by
    rw [← Category.assoc]
    exact (isCocartesianEdge_iff_of_isPullback hr.1 pb₁ _).1 (hfc a ha)
  have hφe (b) : categoricalEquivalences (fiberMapOfEq w (s := b) rfl) :=
    categoricalEquivalences_fiberMapOfEq hf hfe hr₁.1 hclass.1 pb₁ rfl w rfl
  have h₂ := restrictsEquivalently_of_cofinal (𝒦 := 𝒦) (E := E) hclass.1 hr.1 hφ w rfl
    (hφe _) (isRightConePoint_rightConeVertex S).isCofinal hv
  -- The parts of `r` and `q_cone` over `S` are equivalent.
  have pb := pbS.paste_horiz pb₀
  have wψ : (i_base ≫ φ) ≫ r = q_base ≫ simplicialRightConeDiagram.app S ≫ j₀ := by
    rw [Category.assoc, w, ← Category.assoc, hpb_base.w, Category.assoc, hjS]
  let ψ := pb.lift (i_base ≫ φ) q_base wψ
  have hψ : ψ ≫ pullback.fst _ _ ≫ pullback.fst r j₀ = i_base ≫ φ := pb.lift_fst _ _ _
  have hψS : ψ ≫ pullback.snd _ _ = q_base := pb.lift_snd _ _ _
  have hq := isCocartesianFibration_of_isPullback hpb_base hclass.1
  have h₃ := restrictsEquivalently_of_fiberEquivalences (𝒦 := 𝒦) (E := E) hq
    (isCocartesianFibration_of_isPullback pbS hr₀.1) hψS (fun a ha ↦ ?_) fun s ↦ ?_
  · have h₄ := h₁.comp h₃
    rw [hψ] at h₄
    exact h₂.of_comp_right h₄ Good.of_areHomotopic
  · refine (isCocartesianEdge_iff_of_isPullback hr.1 pb _).2 ?_
    rw [Category.assoc, hψ, ← Category.assoc]
    exact hφ _ ((isCocartesianEdge_iff_of_isPullback hclass.1 hpb_base a).1 ha)
  · have := isIso_fiberMapOfEq pb (s := s) rfl
    have := isIso_fiberMapOfEq hpb_base (s := s) rfl
    refine categoricalEquivalences.of_postcomp _ (fiberMapOfEq pb.w rfl)
      (categoricalEquivalences.of_isIso _) ?_
    have : fiberMapOfEq (g := 𝟙 S) (s := s) (t := s) (hψS.trans (Category.comp_id _).symm) rfl ≫
        fiberMapOfEq pb.w rfl = fiberMapOfEq hpb_base.w rfl ≫ fiberMapOfEq w
          (ConcreteCategory.congr_hom (NatTrans.congr_app hjS (op ⦋0⦌)) s) := by
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      simp only [Category.assoc, fiberMapOfEq_fst, fiberMapOfEq_fst_assoc]
      exact congrArg (_ ≫ ·) hψ
    rw [this]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_fiberMapOfEq hf hfe hr₁.1 hclass.1 pb₁ rfl w _)

/-- Let `q_cone` be classified by the colimit cone `colimBarK` in `Cat_∞(𝒦)`, and let `E` be a
quasicategory with `𝒦`-indexed colimits. The inclusion of the part over `S` restricts equivalently
to the functors that invert coCartesian edges, where the functors on `Y_cone` preserve `𝒦`-indexed
colimits on the fiber over the cone point and the functors on `Y_base` preserve them on all
fibers. -/
theorem restrictsEquivalently_colimitConeBase (hE : AdmitsColimitsIndexedBy 𝒦 E)
    (hpb_base : IsPullback i_base q_base q_cone (simplicialRightConeDiagram.app S))
    {colimBarK : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj S) ⟶
      catInfinityColimit.{u} 𝒦}
    (hcolim : IsColimitDiagram colimBarK)
    (hclass : ClassifiesCocartesianFibration q_cone
      ((uliftRightConeIso.{u, u + 1} S).hom ≫ colimBarK ≫ catInfinityColimitToCatInfinity 𝒦)) :
    RestrictsEquivalently (E := E) i_base
      (fun F ↦ InvertsCocartesianEdges q_cone F ∧ PreservesColimitsIndexedBy 𝒦
        (pullback.fst q_cone
          (SSet.const (simplicialRightConeVertex S) : (Δ[0] : SSet.{u}) ⟶ _) ≫ F))
      fun F ↦ InvertsCocartesianEdges q_base F ∧ ∀ s : S _⦋0⦌, PreservesColimitsIndexedBy 𝒦
        (pullback.fst q_base (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ F) := by
  have : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj S) := fun _ ↦ small_ulift _
  have : (simplicialJoin S (Δ[1] : SSet.{u})).Quasicategory :=
    quasicategory_simplicialJoin S Δ[1]
  obtain ⟨c, F, t, hc, ht₀, ht₁, htF, hF⟩ :=
    exists_ambientColimit_and_restrictsEquivalently colimBarK hcolim
  -- The fibration `r` over `S ⋆ Δ¹` is classified by the interval from `c` to the given cone.
  obtain ⟨W, r, hr⟩ := exists_small_classifiesCocartesianFibration
    ((uliftJoinStdIso.{u, u + 1} S ⦋1⦌).hom ≫ t)
  let j (i : Fin 2) := joinIntervalConeInclusion S i
  have hj (i : Fin 2) : (SSet.uliftFunctor.{u + 1, u}).map (j i) ≫
      (uliftJoinStdIso.{u, u + 1} S ⦋1⦌).hom ≫ t =
        (uliftRightConeIso.{u, u + 1} S).hom ≫ joinIntervalConeInclusion _ i ≫ t :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t)
      (uliftJoinStdIso_naturality S (SimplexCategory.δ i.rev))).trans (Category.assoc _ _ _))
  let v (i : Fin 2) := (j i).app (op ⦋0⦌) (simplicialRightConeVertex S)
  have hv (i : Fin 2) : simplicialRightConePoint.app S ≫ j i =
      stdSimplex.δ i.rev ≫ simplicialJoinInr S Δ[1] :=
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 S) (stdSimplex.δ i.rev)
  let e : Edge (v 0) (v 1) :=
    { edge := SSet.yonedaEquiv (simplicialJoinInr S Δ[1])
      src_eq := by
        change (simplicialJoin S (Δ[1] : SSet.{u})).δ 1 _ = _
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        exact (congrArg SSet.yonedaEquiv (hv 0)).symm.trans (SSet.yonedaEquiv_comp _ _)
      tgt_eq := by
        change (simplicialJoin S (Δ[1] : SSet.{u})).δ 0 _ = _
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        exact (congrArg SSet.yonedaEquiv (hv 1)).symm.trans (SSet.yonedaEquiv_comp _ _) }
  have he : ((uliftJoinStdIso.{u, u + 1} S ⦋1⦌).hom ≫ t).app (op ⦋1⦌) (ULift.up e.edge) =
      SSet.yonedaEquiv (catInfinityEdgeOf F) := by
    refine (yonedaEquiv_uliftStdIso_inv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    exact (congrArg (· ≫ t) (uliftJoinStdIso_inr S ⦋1⦌)).trans htF
  have hv₁ : IsCofinal (SSet.const (v 1) : (Δ[0] : SSet.{u}) ⟶ simplicialJoin S Δ[1]) := by
    have := (isRightConePoint_rightConeVertex S).isCofinal.comp
      (isCofinal_of_isRightAnodyne (completedEnd_rightAnodyne S))
    rwa [SSet.const_comp] at this
  have h := restrictsEquivalently_of_interval (𝒦 := 𝒦) (E := E)
    (B := simplicialJoin S (Δ[1] : SSet.{u})) hpb_base hclass hr
    ((joinIntervalConeInclusion_base S 1).trans (joinIntervalConeInclusion_base S 0).symm) hc
    ((hj 0).trans (congrArg (_ ≫ ·) ht₀)) ((hj 1).trans (congrArg (_ ≫ ·) ht₁)) e hv₁ he
    (hF E hE)
  rw [funext fun G ↦ propext (good_unit_iff (𝒦 := 𝒦) q_cone (simplicialRightConeVertex S) G)] at h
  exact h

end Cone

end HigherAlgebra.Fibrations
