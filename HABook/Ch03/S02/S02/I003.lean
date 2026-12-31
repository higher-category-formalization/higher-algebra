module

public import HASpec.Ch03.S02.S02.I003

import HABook.Ch03.S02.S02.I001
import all HABook.Ch03.S02.S02.I009
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Operad.RelativeAlgebras
import HigherAlgebra.Quasicategory.MapsOverColocalization
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalentVertices
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherToposTheory (IsCartesianEdge IsCocartesianEdge IsCocartesianFibration IsRelativeColimit
  baseChangeMap baseChangeMap_fst baseChangeMap_snd evalAtVertex
  innerFibration_baseChangeMap
  isRelativeColimit_pullback_iff isRelativeColimitDiagram_of_isPullback oppositeLimitConeDiagram
  quasicategory_op simplicialLeftCone simplicialLeftConeDiagram simplicialRightCone
  overMappingSpace overMappingSpaceVertexEquiv
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories
  (innerFibrations_iff_op_innerFibrations opEdgeMap opEdgeMap_comp)
open scoped Simplicial

universe u

namespace HABook

private theorem relativeColimitDiagram_iff_isRelativeColimit {K C D : SSet.{u}}
    (p : C ⟶ D) (c : simplicialRightCone K ⟶ C) :
    HigherToposTheory.IsRelativeColimitDiagram p c ↔ IsRelativeColimit p c :=
  (HigherToposTheory.isRelativeColimitDiagram_iff_shared p c).trans
    (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_shared _ c p).symm

/-- The dual of HTT Corollary 4.3.1.15 on the actual strict fiber over `x`. -/
private theorem isRelativeLimitDiagram_strictFiber_iff {K C D O : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [O.Quasicategory]
    {p : C ⟶ D} [InnerFibration p] {q : C ⟶ O} {r : D ⟶ O} (w : p ≫ r = q)
    (hq : IsCocartesianFibration q) (hr : IsCocartesianFibration r)
    (pres : ∀ e : (Δ[1] : SSet.{u}) ⟶ C, IsCocartesianEdge q e → IsCocartesianEdge r (e ≫ p))
    (x : O _⦋0⦌) (c : simplicialLeftCone K ⟶ pullback q (SSet.const x : Δ[0] ⟶ O)) :
    IsRelativeLimitDiagram (baseChangeMap w (SSet.const x)) c ↔
      IsRelativeLimitDiagram p (c ≫ pullback.fst q (SSet.const x)) := by
  let s : (Δ[0] : SSet.{u}) ⟶ O := SSet.const x
  let pₓ := baseChangeMap w s
  let wOp : opFunctor.map p ≫ opFunctor.map r = opFunctor.map q :=
    (opFunctor.map_comp p r).symm.trans (congrArg opFunctor.map w)
  let pOpₓ := baseChangeMap wOp (opFunctor.map s)
  let : opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let pbC := (IsPullback.of_hasPullback q s).map opFunctor
  let pbD := (IsPullback.of_hasPullback r s).map opFunctor
  let eC := pbC.isoPullback
  let eD := pbD.isoPullback
  have square : opFunctor.map pₓ ≫ eD.hom = eC.hom ≫ pOpₓ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pOpₓ, eD, eC, IsPullback.isoPullback_hom_fst,
        ← Functor.map_comp, pₓ, baseChangeMap_fst]
      rw [← Category.assoc, IsPullback.isoPullback_hom_fst, ← Functor.map_comp]
    · simp only [Category.assoc, pOpₓ, eD, eC, IsPullback.isoPullback_hom_snd,
        baseChangeMap_snd, ← Functor.map_comp, pₓ, baseChangeMap_snd]
  have oppositeInner {A B : SSet.{u}} (f : A ⟶ B) [InnerFibration f] :
      InnerFibration (opFunctor.map f) :=
    ⟨(innerFibrations_iff_op_innerFibrations f).1 (mem_innerFibrations f)⟩
  let : InnerFibration (opFunctor.map p) := oppositeInner p
  let : InnerFibration pₓ := innerFibration_baseChangeMap w s
  let : InnerFibration (opFunctor.map pₓ) := oppositeInner pₓ
  let : InnerFibration pOpₓ := innerFibration_baseChangeMap wOp (opFunctor.map s)
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : O.op.Quasicategory := quasicategory_op
  let : (Δ[0] : SSet.{u}).op.Quasicategory := quasicategory_op
  have preserves (a : (Δ[1] : SSet.{u}) ⟶ C.op) (ha : IsCartesianEdge (opFunctor.map q) a) :
      IsCartesianEdge (opFunctor.map r) (a ≫ opFunctor.map p) := by
    let ff : opFunctor.{u}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
    let e : (Δ[1] : SSet.{u}) ⟶ C := ff.preimage ((stdSimplex.opIso ⦋1⦌).hom ≫ a)
    have he : opEdgeMap e = a := by
      dsimp only [opEdgeMap, e]
      rw [ff.map_preimage, Iso.inv_hom_id_assoc]
    rw [← he] at ha ⊢
    rw [← opEdgeMap_comp]
    exact pres e ha
  let cOp : HigherToposTheory.simplicialJoin K.op (Δ[0] : SSet.{u}) ⟶
      opFunctor.obj (pullback q s) := oppositeLimitConeDiagram c
  have compare : HigherToposTheory.IsRelativeColimitDiagram (opFunctor.map pₓ) cOp ↔
      HigherToposTheory.IsRelativeColimitDiagram pOpₓ (cOp ≫ eC.hom) := by
    constructor
    · intro h
      have invSquare : pOpₓ ≫ eD.inv = eC.inv ≫ opFunctor.map pₓ := by
        rw [← cancel_mono eD.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Category.assoc, square, Iso.inv_hom_id_assoc]
      apply isRelativeColimitDiagram_of_isPullback
        (IsPullback.of_horiz_isIso ⟨invSquare.symm⟩) (cOp ≫ eC.hom)
      rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · exact isRelativeColimitDiagram_of_isPullback (IsPullback.of_horiz_isIso ⟨square.symm⟩) cOp
  have projection : (cOp ≫ eC.hom) ≫ pullback.fst _ _ =
      oppositeLimitConeDiagram (c ≫ pullback.fst q s) := by
    rw [Category.assoc, IsPullback.isoPullback_hom_fst]
    simp only [cOp, oppositeLimitConeDiagram, Functor.map_comp]
    exact Category.assoc _ _ _
  have h := isRelativeColimit_pullback_iff wOp hq hr preserves (opFunctor.map s) (cOp ≫ eC.hom)
  rw [projection] at h
  exact (HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_iff_relativeColimits _ _).trans
    (compare.trans ((relativeColimitDiagram_iff_isRelativeColimit _ _).trans
      (h.trans ((HigherToposTheory.PointwiseKanExtension.isRelativeColimitDiagram_iff_relativeColimits
        _ _).trans (relativeColimitDiagram_iff_isRelativeColimit _ _)).symm)))

/-- Higher Algebra, Corollary 3.2.2.3. Evaluation in the strict fibers detects
relative limits of algebras over the base operad. -/
public theorem relativeAlgebraRelativeLimits : HASpec.relativeAlgebraRelativeLimits.{u} := by
  unfold HASpec.relativeAlgebraRelativeLimits
  intro inert ρ isInfinityOperad inertEdge isOperadMap isOperadFibration isOperadCocartesianFibration Fun map AlgOver fiber one
    O C D _ _ _ r a b p (hr : IsInfinityOperad r)
    (ha : IsCocartesianFibration a ∧ IsInfinityOperad (a ≫ r))
    (hb : IsCocartesianFibration b ∧ IsInfinityOperad (b ≫ r)) w
    (hp : IsOperadFibration (a ≫ r) (b ≫ r) p) preserve pX
  subst a
  change (x : O _⦋0⦌) →
    pullback (p ≫ b) (SSet.const x : Δ[0] ⟶ O) ⟶ pullback b (SSet.const x) at pX
  let AC : SSet.{u} := mapsOverSubcomplex r (p ≫ b ≫ r) (IsOperadMap r (p ≫ b ≫ r))
  let AD : SSet.{u} := mapsOverSubcomplex r (b ≫ r) (IsOperadMap r (b ≫ r))
  let AO : SSet.{u} := mapsOverSubcomplex r r (IsOperadMap r r)
  let RC : SSet.{u} := mapsOverSubcomplex (𝟙 O) (p ≫ b) (IsOperadMap r (p ≫ b ≫ r))
  let RD : SSet.{u} := mapsOverSubcomplex (𝟙 O) b (IsOperadMap r (b ≫ r))
  have hpc : IsOperadFibration (p ≫ b ≫ r) (b ≫ r) p := by
    rw [← Category.assoc]
    exact hp
  have hC : IsInfinityOperad (p ≫ b ≫ r) := by
    rw [← Category.assoc]
    exact ha.2
  obtain ⟨π, hπ, limits⟩ := HABook.algebraRelativeLimits O C D r
    (p ≫ b ≫ r) (b ≫ r) p hr hC hb.2 hpc
  change AC ⟶ AD at π
  let absC : AC ⟶ (ihom O).obj C := mapsOverInclusion r (p ≫ b ≫ r) (IsOperadMap r (p ≫ b ≫ r))
  let absD : AD ⟶ (ihom O).obj D := mapsOverInclusion r (b ≫ r) (IsOperadMap r (b ≫ r))
  let absO : AO ⟶ (ihom O).obj O := mapsOverInclusion r r (IsOperadMap r r)
  let relC : RC ⟶ (ihom O).obj C := mapsOverInclusion (𝟙 O) (p ≫ b) (IsOperadMap r (p ≫ b ≫ r))
  let relD : RD ⟶ (ihom O).obj D := mapsOverInclusion (𝟙 O) b (IsOperadMap r (b ≫ r))
  change π ≫ absD = absC ≫ (ihom O).map p at hπ
  have fa := hr.1.isOperadFibration_of_isCocartesianFibration ha.1
  have fb := hr.1.isOperadFibration_of_isCocartesianFibration hb.1
  have identity : IsOperadMap (𝟙 O ≫ r) r (𝟙 O) := by
    rw [Category.id_comp]
    exact IsOperadMap.id r
  have fibersC := fa.exists_isCategoricalFibration_isPullback identity
  have fibersD := fb.exists_isCategoricalFibration_isPullback identity
  obtain ⟨σC, hσC, _, tC, htC, jC, hjC, sqC⟩ := fibersC
  obtain ⟨σD, hσD, _, tD, htD, jD, hjD, sqD⟩ := fibersD
  change AC ⟶ AO at σC
  change AD ⟶ AO at σD
  change RC ⟶ AC at jC
  change RD ⟶ AD at jD
  change AO _⦋0⦌ at tC tD
  change σC ≫ absO = absC ≫ (ihom O).map (p ≫ b) at hσC
  change σD ≫ absO = absD ≫ (ihom O).map b at hσD
  change IsPullback jC (stdSimplex.isTerminalObj₀.from RC) σC (SSet.const tC) at sqC
  change IsPullback jD (stdSimplex.isTerminalObj₀.from RD) σD (SSet.const tD) at sqD
  change jC ≫ absC = relC at hjC
  change jD ≫ absD = relD at hjD
  -- Both fibers lie over the vertex of the identity algebra of `O`.
  have ht : tC = tD := Subtype.ext ((overMappingSpaceVertexEquiv _ _).injective
    (Over.OverMorphism.ext (htC.trans htD.symm)))
  subst tC
  have postcomp : π ≫ σD = σC := by
    apply (cancel_mono absO).1
    rw [Category.assoc, hσD, ← Category.assoc, hπ, Category.assoc,
      ← Functor.map_comp, hσC]
  -- The two fibers over this vertex form the pullback of the comparison over `N(Fin∗)`.
  let q : RC ⟶ RD := sqD.lift (jC ≫ π) (stdSimplex.isTerminalObj₀.from _)
    (by rw [Category.assoc, postcomp]; exact sqC.w)
  have hq : q ≫ jD = jC ≫ π := sqD.lift_fst _ _ _
  have sq : IsPullback jC q π jD := IsPullback.of_bot
    (by
      rw [stdSimplex.isTerminalObj₀.hom_ext (q ≫ stdSimplex.isTerminalObj₀.from _)
        (stdSimplex.isTerminalObj₀.from _), postcomp]
      exact sqC)
    hq.symm sqD
  have hqIncl : q ≫ relD = relC ≫ (ihom O).map p := by
    rw [← hjD, ← Category.assoc, hq, Category.assoc, hπ, ← Category.assoc, hjC]
  choose evC hEvC using fun x : O _⦋0⦌ ↦
    exists_comp_fst_eq_mapsOverEvaluation (a := 𝟙 O) (p := p ≫ b)
      (Q := IsOperadMap r (p ≫ b ≫ r)) (v := x) (T := x) rfl
  choose evD hEvD using fun x : O _⦋0⦌ ↦
    exists_comp_fst_eq_mapsOverEvaluation (a := 𝟙 O) (p := b)
      (Q := IsOperadMap r (b ≫ r)) (v := x) (T := x) rfl
  have evalC (x : O _⦋0⦌) :
      jC ≫ absC ≫ evalAtVertex x C = evC x ≫ pullback.fst (p ≫ b) (SSet.const x) := by
    rw [← Category.assoc, hjC]
    exact (hEvC x).symm
  have evalD (x : O _⦋0⦌) :
      jD ≫ absD ≫ evalAtVertex x D = evD x ≫ pullback.fst b (SSet.const x) := by
    rw [← Category.assoc, hjD]
    exact (hEvD x).symm
  have hpX (x : O _⦋0⦌) : pX x ≫ pullback.fst b (SSet.const x) =
      pullback.fst (p ≫ b) (SSet.const x) ≫ p := baseChangeMap_fst rfl (SSet.const x)
  let : InnerFibration p := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hp.2
  have : ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk r) (Over.mk (p ≫ b ≫ r))).HomotopyCategory ↦
        IsOperadMap r (p ≫ b ≫ r) (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left :=
    isClosedUnderIsomorphisms_operadMapProperty
  let : InnerFibration π := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration
    (isCategoricalFibration_mapsOverSubcomplex (r := b ≫ r) (π := π) hpc.2 hπ)
  let : InnerFibration q := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations π))
  have : RC.Quasicategory :=
    fa.quasicategory_relativeAlgebraSubcomplex
  refine ⟨q, evC, evD, hqIncl, hEvC, hEvD, ?_⟩
  intro K f g hfg point
  change K ⟶ RC at f
  change simplicialLeftCone K ⟶ RD at g
  change simplicialLeftConeDiagram.app K ≫ g = f ≫ q at hfg
  have compatible : simplicialLeftConeDiagram.app K ≫ (g ≫ jD) = (f ≫ jC) ≫ π := by
    rw [← Category.assoc, hfg, Category.assoc, hq, ← Category.assoc]
  have pointAbs (x : O _⦋0⦌) (hx : r.app (op ⦋0⦌) x = one) :
      ∃ d : simplicialLeftCone K ⟶ C,
        simplicialLeftConeDiagram.app K ≫ d = (f ≫ jC) ≫ absC ≫ evalAtVertex x C ∧
        d ≫ p = (g ≫ jD) ≫ absD ≫ evalAtVertex x D ∧ IsRelativeLimitDiagram p d := by
    obtain ⟨h, hh, hbase, hlim⟩ := point x hx
    change simplicialLeftCone K ⟶ pullback (p ≫ b) (SSet.const x : Δ[0] ⟶ O) at h
    change simplicialLeftConeDiagram.app K ≫ h = f ≫ evC x at hh
    change h ≫ pX x = g ≫ evD x at hbase
    refine ⟨h ≫ pullback.fst (p ≫ b) (SSet.const x), ?_, ?_,
      (isRelativeLimitDiagram_strictFiber_iff rfl ha.1 hb.1 preserve x h).1 hlim⟩
    · rw [← Category.assoc, hh, Category.assoc, ← evalC, ← Category.assoc]
    · rw [Category.assoc, ← hpX, ← Category.assoc, hbase, Category.assoc,
        ← evalD, ← Category.assoc]
  obtain ⟨⟨d, hd, hdp, hdlim⟩, detect⟩ :=
    limits K (f ≫ jC) (g ≫ jD) compatible pointAbs
  let c := sq.lift d g hdp
  have cj : c ≫ jC = d := sq.lift_fst _ _ _
  have cq : c ≫ q = g := sq.lift_snd _ _ _
  have cf : simplicialLeftConeDiagram.app K ≫ c = f :=
    sq.hom_ext (by rw [Category.assoc, cj]; exact hd) (by rw [Category.assoc, cq]; exact hfg)
  have clim : IsRelativeLimitDiagram q c := isRelativeLimitDiagram_of_isPullback sq (cj.symm ▸ hdlim)
  refine ⟨⟨c, cf, cq, clim⟩, ?_⟩
  intro t htK htq
  change simplicialLeftCone K ⟶ RC at t
  change simplicialLeftConeDiagram.app K ≫ t = f at htK
  change t ≫ q = g at htq
  have tK : simplicialLeftConeDiagram.app K ≫ (t ≫ jC) = f ≫ jC := by
    rw [← Category.assoc, htK]
  have tD : (t ≫ jC) ≫ π = g ≫ jD := by
    rw [Category.assoc, ← hq, ← Category.assoc, htq]
  constructor
  · intro tlim x hx
    have hc := (detect d hd hdp).1 hdlim x hx
    have hc' : IsRelativeLimitDiagram p (c ≫ evC x ≫ pullback.fst (p ≫ b) (SSet.const x)) := by
      rw [← evalC, ← Category.assoc, cj]
      exact hc
    -- A limiting extension is homotopic to the one constructed from the fiberwise limits.
    have homotopy := relativeLimits_areHomotopic q clim tlim
      (cf.trans htK.symm) (cq.trans htq.symm)
    have ht := relativeLimit_of_homotopic p hc'
      (homotopy.comp_right (evC x ≫ pullback.fst (p ≫ b) (SSet.const x)))
    apply (isRelativeLimitDiagram_strictFiber_iff rfl ha.1 hb.1 preserve x (t ≫ evC x)).2
    rwa [Category.assoc]
  · intro pointwise
    apply isRelativeLimitDiagram_of_isPullback sq
    apply (detect (t ≫ jC) tK tD).2
    intro x hx
    have h := (isRelativeLimitDiagram_strictFiber_iff rfl ha.1 hb.1 preserve x
      (t ≫ evC x)).1 (pointwise x hx)
    rwa [Category.assoc, ← evalC, ← Category.assoc] at h

end HABook
