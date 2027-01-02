module

public import HigherAlgebra.Operad.DirectSum
public import HigherAlgebra.Operad.OperadFibration
public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherAlgebra.Operad.BifunctorEdges
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.OperadFibrationPullback
import HigherAlgebra.Operad.OperadFibrationCriterion
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.SectionEquivalences
import HigherAlgebra.Quasicategory.TransportNaturality
import HigherAlgebra.Quasicategory.TransportObjects
-- The private lemma `exists_base_change` is used here for a fibration that is not coCartesian.
import all HigherAlgebra.Quasicategory.TransportRelativeLimits
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter7.CoproductHomotopyDimension

/-!
# Transport along inert edges in a fibration of ∞-operads

Let `q : D ⟶ O` be a fibration of ∞-operads. It has coCartesian lifts of inert edges, so there are
transports between the fibers of `q` along inert edges. For a direct sum `X` of objects `Xi i`,
the transports along the edges `X ⟶ Xi i` give an equivalence from the fiber over `X` to the product
of the fibers over the `Xi i`. It follows that a map to the fiber over `X` is determined up to
homotopy by its transports. We apply this to the maps of fibers that are given by a map of ∞-operads
`E ×_O C ⟶ D` over `O` and an object of `E` (`areHomotopic_comp_of_isDirectSum`).

Some lemmas are adapted from partial work by ochachacha.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits
  MonoidalCategory Opposite SSet
open HigherToposTheory (AreHomotopic IsCocartesianFibration
  isCocartesianFibration_iff_exists_isCocartesianEdge isCocartesianEdge_of_isPullback
  isIso_homMk_iff_nonempty_invStruct quasicategory_pi_of_factors simplicialLeftCone)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories
  (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {O C D E : SSet.{u}} [O.Quasicategory] [C.Quasicategory] [D.Quasicategory]
  [E.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {p : C ⟶ O} {q : D ⟶ O} {qE : E ⟶ O}

omit [O.Quasicategory] [D.Quasicategory] in
private theorem innerFibration_of_isOperadFibration {s : D ⟶ FinitePointed.nerve.{u}}
    (hq : IsOperadFibration s r q) : InnerFibration q :=
  HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2

/-- The base change of a fibration of ∞-operads along a diagram of inert edges is a coCartesian
fibration. -/
private theorem isCocartesianFibration_of_isInertEdge (hD : HasInertLifts (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) {A : SSet.{u}} (d : A ⟶ O)
    (hd : ∀ e : (Δ[1] : SSet.{u}) ⟶ A, IsInertEdge r (e ≫ d)) :
    IsCocartesianFibration (pullback.fst d q) := by
  have := innerFibration_of_isOperadFibration hq
  have sq := (IsPullback.of_hasPullback d q).flip
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge _).2 ⟨(innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations q)), fun e x hx ↦ ?_⟩
  let y := SSet.yonedaEquiv (x ≫ pullback.snd d q)
  have hy : x ≫ pullback.snd d q = SSet.const y := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  let a : Edge (q.app (op ⦋0⦌) y) _ := Edge.mk (SSet.yonedaEquiv (e ≫ d)) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% hx.symm, pullback.condition, reassoc_of% hy,
      SSet.const_comp, SSet.yonedaEquiv_const]) rfl
  have ha : SSet.yonedaEquiv.symm a.edge = e ≫ d := Equiv.symm_apply_apply _ _
  obtain ⟨z, l, hl, hl'⟩ := hq.exists_inertLift hD y a (by rw [ha]; exact hd e)
  have hlq : SSet.yonedaEquiv.symm l.edge ≫ q = e ≫ d := by
    rw [SSet.yonedaEquiv_symm_comp, hl', ha]
  refine ⟨pullback.lift e _ hlq.symm, pullback.hom_ext ?_ ?_, pullback.lift_fst _ _ _,
    isCocartesianEdge_of_isPullback sq _ ?_⟩
  · rw [Category.assoc, pullback.lift_fst, hx]
  · rw [Category.assoc, pullback.lift_snd, l.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, hy]
  · rw [pullback.lift_snd]
    exact ((hq.isInertEdge_iff _).1 hl).1

/-- Two families of coCartesian edges over an inert edge with the same sources have homotopic
targets. -/
private theorem areHomotopic_of_isInertEdge (hD : HasInertLifts (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) {X Y : O _⦋0⦌} {g : Edge X Y}
    (hg : IsInertEdge r (SSet.yonedaEquiv.symm g.edge)) {A : SSet.{u}} {F F' : A ⟶ strictFiber q Y}
    {H H' : A ⊗ Δ[1] ⟶ D} (h₀ : ι₀ ≫ H = ι₀ ≫ H') (h₁ : ι₁ ≫ H = F ≫ pullback.fst _ _)
    (h₁' : ι₁ ≫ H' = F' ≫ pullback.fst _ _) (h : H ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge)
    (h' : H' ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge)
    (hH : ∀ c, HigherToposTheory.IsCocartesianEdge q (lift (SSet.const c) (𝟙 _) ≫ H))
    (hH' : ∀ c, HigherToposTheory.IsCocartesianEdge q (lift (SSet.const c) (𝟙 _) ≫ H')) :
    AreHomotopic F F' := by
  have := innerFibration_of_isOperadFibration hq
  have sq := (IsPullback.of_hasPullback (SSet.yonedaEquiv.symm g.edge) q).flip
  have hd (e : (Δ[1] : SSet.{u}) ⟶ Δ[1]) : IsInertEdge r (e ≫ SSet.yonedaEquiv.symm g.edge) := by
    obtain rfl | ⟨i, rfl⟩ := HigherToposTheory.stdSimplex_one_edge_eq_id_or_const e
    · rwa [Category.id_comp]
    · rw [SSet.const_comp]
      exact isInertEdge_const r _
  have hg₁ : SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ SSet.yonedaEquiv.symm g.edge =
      (SSet.const Y : Δ[0] ⟶ O) := by
    rw [← stdSimplex.δ_zero_eq_const]
    exact g.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero Y)
  have qY : (strictFiber q Y).Quasicategory := quasicategory_strictFiber Y
  -- The targets define maps to the fiber of the base change, and this fiber maps to that of `q`.
  let κ : strictFiber (pullback.fst (SSet.yonedaEquiv.symm g.edge) q)
      (stdSimplex.obj₀Equiv.symm 1) ⟶ strictFiber q Y :=
    pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _) (pullback.snd _ _) (by
      rw [Category.assoc, ← pullback.condition, pullback.condition_assoc, hg₁])
  have hκ {H : A ⊗ Δ[1] ⟶ D} (h : H ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge)
      {F : A ⟶ strictFiber q Y} (h₁ : ι₁ ≫ H = F ≫ pullback.fst _ _) :
      ∃ G, ι₁ ≫ pullback.lift _ _ h.symm = G ≫ pullback.fst _ _ ∧ G ≫ κ = F := by
    refine ⟨pullback.lift (ι₁ ≫ pullback.lift _ _ h.symm) (stdSimplex.isTerminalObj₀.from _) ?_,
      (pullback.lift_fst _ _ _).symm, pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    · rw [Category.assoc, pullback.lift_fst, ι₁_snd, SSet.comp_const]
    · simp only [κ, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
        h₁]
  obtain ⟨G, hG, rfl⟩ := hκ h h₁
  obtain ⟨G', hG', rfl⟩ := hκ h' h₁'
  have hc {H : A ⊗ Δ[1] ⟶ D} (h : H ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge)
      (hH : ∀ c, HigherToposTheory.IsCocartesianEdge q (lift (SSet.const c) (𝟙 _) ≫ H)) (c) :
      HigherToposTheory.IsCocartesianEdge (pullback.fst _ q)
        (lift (SSet.const c) (𝟙 _) ≫ pullback.lift _ _ h.symm) :=
    isCocartesianEdge_of_isPullback sq _ (by
      rw [Category.assoc, pullback.lift_snd]
      exact hH c)
  exact (areHomotopic_of_isCocartesianEdge (isCocartesianFibration_of_isInertEdge hD hq _ hd)
    (pullback.hom_ext (by simp) (by simpa using h₀)) hG hG' (by simp) (hc h hH)
    (hc h' hH')).comp_right κ

private theorem isCocartesianLift_comp_of_operad {O D : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    {q : D ⟶ O} {M N : FinitePointed.{u}} {f : M ⟶ N} {s t : O _⦋0⦌} {g : Edge s t}
    (hg : IsCocartesianLift r g f) {x y : D _⦋0⦌} {e : Edge x y}
    (he : q.app (op ⦋1⦌) e.edge = g.edge)
    (hc : HigherToposTheory.IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)) :
    IsCocartesianLift (q ≫ r) e f :=
  ⟨(congrArg (r.app (op ⦋1⦌)) he).trans hg.1, Operads.isCocartesianEdge_comp q r _ hc (by
    rw [SSet.yonedaEquiv_symm_comp, he]; exact hg.2)⟩

/-- Let `q : D ⟶ O` be a fibration of ∞-operads and `X = ⊕ X_i` a direct sum in `O` witnessed by
inert edges `gX i : X ⟶ X_i`. Then every map `D_X ⟶ ∏ D_{X_i}` whose components are edge
transports along `gX i` is a categorical equivalence. -/
private theorem categoricalEquivalences_lift_of_isOperadFibration {O D : SSet.{u}} [O.Quasicategory]
    [D.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {q : D ⟶ O}
    (hO : IsInfinityOperad r) (hD : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q)
    {N : FinitePointed.{u}} {X : O _⦋0⦌} {Xi : ULift.{u} (Fin N.arity) → O _⦋0⦌}
    {gX : ∀ i, Edge X (Xi i)} (hgX : IsDirectSum r Xi X gX)
    {RD : ∀ i, strictFiber q X ⟶ strictFiber q (Xi i)}
    (hRD : ∀ i, ∃ H, IsEdgeTransport q (gX i) (RD i) H) :
    categoricalEquivalences (Pi.lift RD) := by
  have : InnerFibration q :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have : InnerFibration r := (HigherToposTheory.innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have qf := quasicategory_strictFiber (p := q)
  have : (∏ᶜ fun i ↦ strictFiber q (Xi i)).Quasicategory :=
    quasicategory_pi_of_factors fun _ ↦ inferInstance
  choose H hH using hRD
  have hH' (i) : IsEdgeTransport q (gX i) (Pi.lift RD ≫ Pi.π _ i) (H i) := by
    rw [Limits.Pi.lift_comp_π]; exact hH i
  refine (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).2 ⟨?_, ?_⟩
  · -- Essential surjectivity via `essSurj_mapHomotopyCategory_of_isEdgeTransport`.
    refine essSurj_mapHomotopyCategory_of_isEdgeTransport hH' fun z hz ↦ ?_
    obtain rfl : (fun i ↦ q.app (op ⦋0⦌) (z i)) = Xi := funext hz
    obtain ⟨y₀, d, hy₀, hd⟩ := hD.2.2 N z fun i ↦ (hgX.2 i).1.target
    have hd_in (i) : IsInertEdge (q ≫ r) (SSet.yonedaEquiv.symm (d i).edge) :=
      isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ N i, hd i⟩
    have hd_q (i) : HigherToposTheory.IsCocartesianEdge q (SSet.yonedaEquiv.symm (d i).edge) :=
      ((hq.isInertEdge_iff _).1 (hd_in i)).1
    have hd_r (i) : IsCocartesianLift r ((d i).map q) (FinitePointed.ρ N i) := by
      refine ⟨(hd i).1, ?_⟩
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      exact (hq.1.2 _ (hd_in i)).2
    have hy₀' : IsDirectSum r _ (q.app (op ⦋0⦌) y₀) fun i ↦ (d i).map q := ⟨hy₀, hd_r⟩
    obtain ⟨u, hu, -, τ, -⟩ := hy₀'.exists_invStruct hO.2.1 hgX
    have hu_eq : HigherToposTheory.IsEquivalenceEdge (SSet.yonedaEquiv.symm u.edge) :=
      (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff u).2
        ((isIso_homMk_iff_nonempty_invStruct u).2 hu)
    obtain ⟨y, v, hv_eq, hv⟩ := ((isOperadFibration_iff_exists_edge hq.1).1 hq).2 y₀ X u hu_eq
    have : IsIso (HomotopyCategory.homMk v) :=
      (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff v).1 hv_eq
    have hvc : HigherToposTheory.IsCocartesianEdge q (SSet.yonedaEquiv.symm v.edge) :=
      isCocartesianEdge_of_isIso_homMk q v
    choose e he σ using fun i ↦ exists_edge_of_compStruct hvc (d i) (τ i).some hv rfl
    refine ⟨y, e, ?_, fun i ↦ ⟨he i, (isCocartesianEdge_iff_of_compStruct (σ i).some hvc).2
      (hd_q i)⟩⟩
    exact (v.map q).tgt_eq.symm.trans ((congrArg (O.δ 0) hv).trans u.tgt_eq)
  · -- Fully faithfulness via relative limit diagram + `TransportRelativeLimits.exists_base_change`.
    intro x y
    choose e he he' hec using fun i ↦ (hH' i).exists_edge y
    obtain ⟨c, ⟨hc, hl⟩, -⟩ := existsUnique_discreteCone
      ((pullback.fst q (SSet.const X)).app (op ⦋0⦌) y)
      (fun i ↦ SSet.yonedaEquiv.symm (e i).edge)
      fun i ↦ (e i).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
    have hy : q.app (op ⦋0⦌) ((pullback.fst q (SSet.const X)).app (op ⦋0⦌) y) = X :=
      strictFiber_over y
    have hO_rel : IsRelativeLimitDiagram r (c ≫ q) :=
      (isRelativeLimitDiagram_iff_isMappingSpaceProduct (x := X) (e := gX)
        (by rw [← Category.assoc, hc, SSet.const_comp, hy])
        (fun i ↦ by rw [← Category.assoc, hl, SSet.yonedaEquiv_symm_comp, he'])
        (fun i ↦ (hgX.2 i).1) hgX.1).2 fun a M f ha ↦ hO.2.1 M N f a X ha hgX.1 Xi gX hgX.2
    have hD_rel : IsRelativeLimitDiagram (q ≫ r) c :=
      (isRelativeLimitDiagram_iff_isMappingSpaceProduct (p := q ≫ r) hc hl
        (fun i ↦ (congrArg (r.app (op ⦋1⦌)) (he' i)).trans (hgX.2 i).1)
        ((congrArg (r.app (op ⦋0⦌)) hy).trans hgX.1)).2 fun a M f ha ↦
          hD.2.1 M N f a _ ha ((congrArg (r.app (op ⦋0⦌)) hy).trans hgX.1) _ e fun i ↦
            isCocartesianLift_comp_of_operad (hgX.2 i) (he' i) (hec i)
    have hq_rel : IsRelativeLimitDiagram q c :=
      (isRelativeLimitDiagram_iff_comp q r hO_rel).2 hD_rel
    let iIso : simplicialLeftCone (nerve (Discrete (ULift.{u} (Fin N.arity)))) ≅
        nerve (Join (ULift.{u} (Fin 1)) (Discrete (ULift.{u} (Fin N.arity)))) :=
      HigherToposTheory.simplicialJoinBifunctor.mapIso
        (Iso.prod (stdSimplex.isoNerve 0) (Iso.refl _)) ≪≫
          (LeanFormalizations.Quasicategories.nerveJoinIso _ _).symm
    let b := iIso.inv ≫ c ≫ q
    have w : c ≫ q = iIso.hom ≫ b := (Iso.hom_inv_id_assoc _ _).symm
    have : (pullback q b).Quasicategory :=
      have : InnerFibration (pullback.snd q b) := (innerFibration_iff _).2
        (innerFibrations.of_isPullback (IsPullback.of_hasPullback q b) (mem_innerFibrations q))
      quasicategory_of_innerFibration (pullback.snd q b)
    obtain ⟨M₀, R₀, r₀, y', z₀, e₀, k, s, hk, -, -, h₁, h₂⟩ :=
      HigherAlgebra.Quasicategory.exists_base_change hH' y hc (fun i ↦ (hl i).trans (he i)) b
        (pullback.lift _ _ w) (pullback.lift_fst _ _ _)
    exact (h₂ x).1 (h₁.1
      (HigherAlgebra.Quasicategory.isRelativeLimitDiagram_of_isPullback
        (IsPullback.of_hasPullback q b) (by rwa [pullback.lift_fst])) _ _ (𝟙 M₀)
        (ConcreteCategory.congr_hom (congr_app hk.w (op ⦋0⦌)) x))

/-- Let `β : E ×_O C ⟶ D` be a map of ∞-operads over `O`. An object `v` of `E` over `X` and `β`
give a map `F` from the fiber of `C` over `X` to the fiber of `D`, and `v'` over `Y` gives `F'`.
For an inert edge `v ⟶ v'` over `g`, these maps commute up to homotopy with transport along `g`. -/
private theorem areHomotopic_comp_edgeTransport (hO : IsInfinityOperad r)
    (hp : IsCocartesianFibration p)
    (hC : IsInfinityOperad (p ≫ r)) (hD : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hE : IsInfinityOperad (qE ≫ r))
    (hqE : IsOperadFibration (qE ≫ r) r qE) {β : pullback qE p ⟶ D}
    (hβ : β ≫ q = pullback.snd qE p ≫ p)
    (hβ' : ∀ e, IsInertEdge (pullback.snd qE p ≫ p ≫ r) e → IsInertEdge (q ≫ r) (e ≫ β))
    {X Y : O _⦋0⦌} {g : Edge X Y} (hg : IsInertEdge r (SSet.yonedaEquiv.symm g.edge))
    {v v' : E _⦋0⦌} {e : Edge v v'} (he : qE.app (op ⦋1⦌) e.edge = g.edge)
    (he' : HigherToposTheory.IsCocartesianEdge (qE ≫ r) (SSet.yonedaEquiv.symm e.edge))
    {FC : strictFiber p X ⟶ strictFiber p Y} (hFC : ∃ H, IsEdgeTransport p g FC H)
    {RD : strictFiber q X ⟶ strictFiber q Y} (hRD : ∃ H, IsEdgeTransport q g RD H)
    {F : strictFiber p X ⟶ strictFiber q X} {F' : strictFiber p Y ⟶ strictFiber q Y} {w w'}
    (hF : F ≫ pullback.fst _ _ = pullback.lift (SSet.const v) (pullback.fst _ _) w ≫ β)
    (hF' : F' ≫ pullback.fst _ _ = pullback.lift (SSet.const v') (pullback.fst _ _) w' ≫ β) :
    AreHomotopic (F ≫ RD) (FC ≫ F') := by
  obtain ⟨HC, hC'⟩ := hFC
  obtain ⟨HD, hD'⟩ := hRD
  have heg : SSet.yonedaEquiv.symm e.edge ≫ qE = SSet.yonedaEquiv.symm g.edge := by
    rw [SSet.yonedaEquiv_symm_comp, he]
  have hc {A : SSet.{u}} (i : Fin 2) : (SSet.const (stdSimplex.obj₀Equiv.symm i) : A ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ i.rev := by
    fin_cases i
    · exact (SSet.comp_const _ _).symm.trans (congrArg _ stdSimplex.δ_one_eq_const.symm)
    · exact (SSet.comp_const _ _).symm.trans (congrArg _ stdSimplex.δ_zero_eq_const.symm)
  have hw : (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) ≫ qE = HC ≫ p := by
    rw [Category.assoc, heg, hC'.comp_eq]
  refine areHomotopic_of_isInertEdge hD.1 hq hg (H := F ▷ _ ≫ HD)
    (H' := pullback.lift _ _ hw ≫ β) ?_ ?_ ?_ ?_ ?_ (fun c ↦ ?_) fun c ↦ ?_
  · rw [ι₀_comp_assoc, hD'.ι₀_comp, hF, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ι₀_snd_assoc, hc, Category.assoc]
      exact ((congrArg (_ ≫ ·) (e.δ_one_yonedaEquiv_symm.trans
        (SSet.yonedaEquiv_symm_zero _))).trans (SSet.comp_const _ _)).symm
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hC'.ι₀_comp]
  · rw [ι₁_comp_assoc, hD'.ι₁_comp, Category.assoc]
  · rw [Category.assoc, hF', ← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, ι₁_snd_assoc, hc,
        Category.assoc, SSet.comp_const]
      exact (congrArg (_ ≫ ·) (e.δ_zero_yonedaEquiv_symm.trans
        (SSet.yonedaEquiv_symm_zero _))).trans (SSet.comp_const _ _)
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, hC'.ι₁_comp]
  · rw [Category.assoc, hD'.comp_eq, whiskerRight_snd_assoc]
  · rw [Category.assoc, hβ, pullback.lift_snd_assoc, hC'.comp_eq]
  · rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    exact hD'.isCocartesianEdge _
  · obtain ⟨_, -, -, hi⟩ := isOperadFibration_of_isPullback (IsPullback.of_hasPullback qE p) hO hC
      (hO.1.isOperadFibration_of_isCocartesianFibration hp).1 hE hqE
    rw [← Category.assoc]
    refine ((hq.isInertEdge_iff _).1 (hβ' _ ((hi _).2 ⟨?_, ?_⟩))).1
    · rw [Category.assoc, pullback.lift_fst, lift_snd_assoc, Category.id_comp]
      exact ⟨by rw [reassoc_of% heg]; exact hg.1, he'⟩
    · rw [Category.assoc, pullback.lift_snd]
      refine (hO.1.isInertEdge_comp_iff hp).2 ⟨?_, hC'.isCocartesianEdge c⟩
      rwa [Category.assoc, hC'.comp_eq, lift_snd_assoc, Category.id_comp]

/-- Let `X` be the direct sum of objects `Xi i`. A map from the product of the fibers over the
`Xi i` to the fiber over `X` is an equivalence if its composite with the transports is homotopic
to the identity. -/
theorem categoricalEquivalences_of_areHomotopic_lift (hO : IsInfinityOperad r)
    (hp : IsCocartesianFibration p) (hC : IsInfinityOperad (p ≫ r)) {N : FinitePointed.{u}}
    {X : O _⦋0⦌} {Xi : ULift.{u} (Fin N.arity) → O _⦋0⦌} {g : ∀ i, Edge X (Xi i)}
    (hg : IsDirectSum r Xi X g) {FC : ∀ i, strictFiber p X ⟶ strictFiber p (Xi i)}
    (hFC : ∀ i, ∃ H, IsEdgeTransport p (g i) (FC i) H)
    {eC : (∏ᶜ fun i ↦ strictFiber p (Xi i)) ⟶ strictFiber p X}
    (heC : AreHomotopic (eC ≫ Pi.lift FC) (𝟙 _)) : categoricalEquivalences eC := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have := quasicategory_pi_of_factors fun i ↦ quasicategory_strictFiber (p := p) (Xi i)
  exact categoricalEquivalences.of_postcomp _ _ (hO.categoricalEquivalences_lift hp hC hg hFC)
    ((HigherToposTheory.categoricalEquivalences_iff_of_areHomotopic heC).2
      (categoricalEquivalences.id_mem _))

/-- A map of ∞-operads to the base change of a fibration of ∞-operads `q` has a second component
that preserves inert edges. -/
theorem isInertEdge_comp_snd (hO : IsInfinityOperad r) (hp : IsCocartesianFibration p)
    (hC : IsInfinityOperad (p ≫ r)) (hD : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) {Z : SSet.{u}} {z : Z ⟶ FinitePointed.nerve.{u}}
    {α : Z ⟶ pullback p q} (hα : IsOperadMap z (pullback.fst p q ≫ p ≫ r) α)
    (e : (Δ[1] : SSet.{u}) ⟶ Z) (he : IsInertEdge z e) :
    IsInertEdge (q ≫ r) (e ≫ α ≫ pullback.snd p q) := by
  obtain ⟨-, -, -, hi⟩ := isOperadFibration_of_isPullback (IsPullback.of_hasPullback p q).flip hO hC
    (hO.1.isOperadFibration_of_isCocartesianFibration hp).1 hD hq
  simpa only [Category.assoc] using ((hi _).1 (hα.2 e he)).1

omit [O.Quasicategory] [C.Quasicategory] [D.Quasicategory] [E.Quasicategory] in
/-- A map to a product is determined up to homotopy by its components. -/
private theorem areHomotopic_of_forall {J : Type u} {A B : SSet.{u}} {A' B' : J → SSet.{u}}
    [B.Quasicategory] (hB : ∀ i, (B' i).Quasicategory) {FC : ∀ i, A ⟶ A' i} {RD : ∀ i, B ⟶ B' i}
    (hRD : categoricalEquivalences (Pi.lift RD)) {F : A ⟶ B} {F' G' : ∀ i, A' i ⟶ B' i}
    (h : ∀ i, AreHomotopic (F ≫ RD i) (FC i ≫ F' i)) (hG' : ∀ i, AreHomotopic (F' i) (G' i))
    {eC : (∏ᶜ A') ⟶ A} (heC : AreHomotopic (eC ≫ Pi.lift FC) (𝟙 _)) {G : (∏ᶜ A') ⟶ B}
    (hG : AreHomotopic (G ≫ Pi.lift RD) (Pi.lift fun i ↦ Pi.π _ i ≫ G' i)) :
    AreHomotopic (eC ≫ F) G := by
  have := quasicategory_pi_of_factors hB
  refine areHomotopic_of_comp_categoricalEquivalences hRD
    (.trans ((HigherToposTheory.areHomotopic_pi_iff hB).2 fun i ↦ ?_) hG.symm)
  have h' := heC.comp_right (Pi.π _ i ≫ F' i)
  simp only [Category.assoc, Category.id_comp, Pi.lift_comp_π_assoc, Pi.lift_comp_π] at h' ⊢
  exact ((h i).comp_left eC).trans (h'.trans ((hG' i).comp_left _))

/-- Let `X` be the direct sum of objects `Xi i`, and let `v ⟶ v' i` be inert edges of `E` over the
edges `X ⟶ Xi i`. Let `F` and `F' i` be the maps of fibers that are given by these objects and a map
of ∞-operads `β : E ×_O C ⟶ D`. If `eC` is inverse to the transports of `C`, and if the transports
of `D` send `G` to the product of the `F' i`, then `eC ≫ F` is homotopic to `G`. -/
theorem areHomotopic_comp_of_isDirectSum (hO : IsInfinityOperad r) (hp : IsCocartesianFibration p)
    (hC : IsInfinityOperad (p ≫ r)) (hD : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hE : IsInfinityOperad (qE ≫ r))
    (hqE : IsOperadFibration (qE ≫ r) r qE) {β : pullback qE p ⟶ D}
    (hβ : β ≫ q = pullback.snd qE p ≫ p)
    (hβ' : ∀ e, IsInertEdge (pullback.snd qE p ≫ p ≫ r) e → IsInertEdge (q ≫ r) (e ≫ β))
    {N : FinitePointed.{u}} {X : O _⦋0⦌} {Xi : ULift.{u} (Fin N.arity) → O _⦋0⦌}
    {g : ∀ i, Edge X (Xi i)} (hg : IsDirectSum r Xi X g) {v : E _⦋0⦌}
    {v' : ULift.{u} (Fin N.arity) → E _⦋0⦌} {e : ∀ i, Edge v (v' i)}
    (he : ∀ i, qE.app (op ⦋1⦌) (e i).edge = (g i).edge ∧
      HigherToposTheory.IsCocartesianEdge (qE ≫ r) (SSet.yonedaEquiv.symm (e i).edge))
    {FC : ∀ i, strictFiber p X ⟶ strictFiber p (Xi i)}
    (hFC : ∀ i, ∃ H, IsEdgeTransport p (g i) (FC i) H)
    {RD : ∀ i, strictFiber q X ⟶ strictFiber q (Xi i)}
    (hRD : ∀ i, ∃ H, IsEdgeTransport q (g i) (RD i) H)
    {F : strictFiber p X ⟶ strictFiber q X}
    {F' G' : ∀ i, strictFiber p (Xi i) ⟶ strictFiber q (Xi i)}
    {w} (hF : F ≫ pullback.fst _ _ = pullback.lift (SSet.const v) (pullback.fst _ _) w ≫ β)
    {w' : ∀ i, SSet.const (v' i) ≫ qE = pullback.fst p (SSet.const (Xi i)) ≫ p}
    (hF' : ∀ i, F' i ≫ pullback.fst _ _ =
      pullback.lift (SSet.const (v' i)) (pullback.fst _ _) (w' i) ≫ β)
    (hG' : ∀ i, AreHomotopic (F' i) (G' i))
    {eC : (∏ᶜ fun i ↦ strictFiber p (Xi i)) ⟶ strictFiber p X}
    (heC : AreHomotopic (eC ≫ Pi.lift FC) (𝟙 _))
    {G : (∏ᶜ fun i ↦ strictFiber p (Xi i)) ⟶ strictFiber q X}
    (hG : AreHomotopic (G ≫ Pi.lift RD) (Pi.lift fun i ↦ Pi.π _ i ≫ G' i)) :
    AreHomotopic (eC ≫ F) G := by
  have := innerFibration_of_isOperadFibration hq
  have := quasicategory_strictFiber (p := q) X
  exact areHomotopic_of_forall (fun i ↦ quasicategory_strictFiber (Xi i))
    (categoricalEquivalences_lift_of_isOperadFibration hO hD hq hg hRD)
    (fun i ↦ areHomotopic_comp_edgeTransport hO hp hC hD hq hE hqE hβ hβ'
      (isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ N i, hg.2 i⟩) (he i).1 (he i).2 (hFC i)
      (hRD i) hF (hF' i)) hG' heC hG

end HigherAlgebra.Operad
