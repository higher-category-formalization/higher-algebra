module

public import HASpec.Ch03.S04.S01.I011
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import HigherToposTheory.Chapter4.SmoothMaps
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.PointUndercategoryInitial

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

noncomputable section

namespace HABook

variable {C D E : SSet.{u}} {p : C ⟶ E} {q : D ⟶ E} {F : C ⟶ D}

private abbrev comma (F : C ⟶ D) (d : (Δ[0] : SSet.{u}) ⟶ D) :=
  pullback F (simplicialUndercategoryProjection d)

private abbrev commaProjection (F : C ⟶ D) (q : D ⟶ E) (d : Δ[0] ⟶ D) :
    comma F d ⟶ simplicialUndercategory (d ≫ q) :=
  pullback.snd _ _ ≫ simplicialUndercategoryPostcomp d q

private theorem commaProjection_projection (w : F ≫ q = p) (d : Δ[0] ⟶ D) :
    commaProjection F q d ≫ simplicialUndercategoryProjection (d ≫ q) =
      pullback.fst _ _ ≫ p := by
  rw [commaProjection, Category.assoc, simplicialUndercategoryChange_projection,
    ← pullback.condition_assoc, w]

private abbrev emptyFace := (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι

private abbrev cosliceComparison (d : (Δ[0] : SSet.{u}) ⟶ D) (q : D ⟶ E) :=
  simplicialUndercategoryRelativeComparison emptyFace d q

private abbrev targetProjection (d : (Δ[0] : SSet.{u}) ⟶ D) (q : D ⟶ E) :
    relativeSimplicialUndercategory emptyFace d q ⟶ D :=
  pullback.fst _ _ ≫ simplicialUndercategoryProjection (emptyFace ≫ d)

private theorem cosliceComparison_projection (d : (Δ[0] : SSet.{u}) ⟶ D) (q : D ⟶ E) :
    cosliceComparison d q ≫ targetProjection d q = simplicialUndercategoryProjection d := by
  rw [targetProjection, ← Category.assoc, cosliceComparison,
    simplicialUndercategoryRelativeComparison_fst, simplicialUndercategoryChange_projection,
    Category.comp_id]

private theorem cosliceComparison_base (d : (Δ[0] : SSet.{u}) ⟶ D) (q : D ⟶ E) :
    cosliceComparison d q ≫ pullback.snd _ _ = simplicialUndercategoryPostcomp d q :=
  simplicialUndercategoryRelativeComparison_snd _ _ _

/-- Combine the lift in C with the lift of the joined horn in D (HA 3.4.1.10). -/
private theorem liftComma {A B : SSet.{u}} {i : A ⟶ B} (w : F ≫ q = p) (d : Δ[0] ⟶ D)
    {a : A ⟶ comma F d} {b : B ⟶ simplicialUndercategory (d ≫ q)}
    (sq : CommSq a i (commaProjection F q d) b)
    (g : B ⟶ C) (hg₀ : i ≫ g = a ≫ pullback.fst _ _)
    (hg₁ : g ≫ p = b ≫ simplicialUndercategoryProjection (d ≫ q))
    (fill : ∀ (t : B ⟶ relativeSimplicialUndercategory emptyFace d q),
      t ≫ targetProjection d q = g ≫ F →
      (s : CommSq (a ≫ pullback.snd _ _) i (cosliceComparison d q) t) → s.HasLift) :
    ∃ z : B ⟶ comma F d, i ≫ z = a ∧ z ≫ commaProjection F q d = b ∧
      z ≫ pullback.fst _ _ = g := by
  have hEmpty : IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  let π := simplicialUndercategoryProjection (emptyFace ≫ d)
  let π' := simplicialUndercategoryProjection (emptyFace ≫ d ≫ q)
  let : IsIso π := isIso_simplicialUndercategoryProjection_of_isInitial hEmpty _
  let : IsIso π' := isIso_simplicialUndercategoryProjection_of_isInitial hEmpty _
  let t : B ⟶ relativeSimplicialUndercategory emptyFace d q :=
    pullback.lift ((g ≫ F) ≫ inv π) b (by
      apply (cancel_mono π').1
      rw [Category.assoc _ _ π', Category.assoc b, simplicialUndercategoryChange_projection,
        simplicialUndercategoryChange_projection, Category.comp_id]
      change ((g ≫ F) ≫ inv π) ≫ π ≫ q = b ≫ _
      rw [Category.assoc (g ≫ F), IsIso.inv_hom_id_assoc, Category.assoc g, w, hg₁])
  have ht : t ≫ targetProjection d q = g ≫ F := by
    rw [targetProjection, pullback.lift_fst_assoc]
    change ((g ≫ F) ≫ inv π) ≫ π = g ≫ F
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hs : CommSq (a ≫ pullback.snd _ _) i (cosliceComparison d q) t := ⟨by
    apply pullback.hom_ext
    · apply (cancel_mono π).1
      change ((a ≫ pullback.snd _ _) ≫ cosliceComparison d q) ≫ targetProjection d q =
        (i ≫ t) ≫ targetProjection d q
      rw [Category.assoc _ (cosliceComparison d q), cosliceComparison_projection,
        Category.assoc a, ← pullback.condition, Category.assoc i, ht,
        ← Category.assoc i, hg₀, Category.assoc a]
    · rw [Category.assoc _ (cosliceComparison d q), cosliceComparison_base,
        Category.assoc i, pullback.lift_snd]
      exact sq.w⟩
  obtain ⟨m⟩ := (fill t ht hs).exists_lift
  have hm : m.l ≫ simplicialUndercategoryProjection d = g ≫ F := by
    calc
      m.l ≫ simplicialUndercategoryProjection d =
          m.l ≫ cosliceComparison d q ≫ targetProjection d q :=
        congrArg (m.l ≫ ·) (cosliceComparison_projection d q).symm
      _ = g ≫ F := by rw [← Category.assoc, m.fac_right, ht]
  refine ⟨pullback.lift g m.l hm.symm, ?_, ?_, pullback.lift_fst _ _ _⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hg₀]
    · rw [Category.assoc, pullback.lift_snd, m.fac_left]
  · rw [commaProjection, pullback.lift_snd_assoc]
    calc
      m.l ≫ simplicialUndercategoryPostcomp d q =
          m.l ≫ cosliceComparison d q ≫ pullback.snd _ _ :=
        congrArg (m.l ≫ ·) (cosliceComparison_base d q).symm
      _ = b := by rw [← Category.assoc, m.fac_right, pullback.lift_snd]

private theorem liftCosliceLastHorn (d : Δ[0] ⟶ D) (q : D ⟶ E) (n : ℕ)
    {a : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ simplicialUndercategory d}
    {t : Δ[n + 1] ⟶ relativeSimplicialUndercategory emptyFace d q}
    (sq : CommSq a (horn (n + 1) (Fin.last (n + 1))).ι (cosliceComparison d q) t)
    (ht : IsCartesianEdge q (MarkedSSet.finalEdge n ≫ t ≫ targetProjection d q)) :
    sq.HasLift := by
  apply JoinLiftingProblem.hasLift_of_ofUndercategory sq
  apply JoinLiftingProblem.hasLift_of_isCartesianEdge
  rw [JoinLiftingProblem.inr_ofUndercategory_left, ← targetProjection]
  exact ht

private theorem commaProjection_cartesianEdge (w : F ≫ q = p) (d : Δ[0] ⟶ D)
    (hF : ∀ e : Δ[1] ⟶ C, IsCartesianEdge p e → IsCartesianEdge q (e ≫ F))
    (e : Δ[1] ⟶ comma F d) (he : IsCartesianEdge p (e ≫ pullback.fst _ _)) :
    IsCartesianEdge (commaProjection F q d) e := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n a b sq ha
  let j := (horn (0 + n + 2) (Fin.last (0 + n + 2)) : (Δ[0 + n + 2] : SSet.{u}).Subcomplex).ι
  have sqC : CommSq (a ≫ pullback.fst _ _) j p
      (b ≫ simplicialUndercategoryProjection (d ≫ q)) := ⟨by
    rw [Category.assoc, ← commaProjection_projection w d, ← Category.assoc, sq.w,
      Category.assoc]⟩
  obtain ⟨g⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p _).1 he n sqC (by
    rw [← Category.assoc, ha])).exists_lift
  obtain ⟨z, hz₀, hz₁, _⟩ := liftComma w d sq g.l g.fac_left g.fac_right (fun t ht s ↦ by
    apply liftCosliceLastHorn d q (0 + n + 1) s
    have hFinal : MarkedSSet.finalEdge (0 + n + 1) ≫ g.l = e ≫ pullback.fst _ _ := by
      have hEdge : MarkedSSet.finalEdge (0 + n + 1) =
          LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫ j :=
        (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion n).symm
      rw [hEdge, Category.assoc, g.fac_left, ← Category.assoc, ha]
    rw [ht, ← Category.assoc, hFinal]
    exact hF _ he)
  exact CommSq.HasLift.mk' ⟨z, hz₀, hz₁⟩

private theorem lastHornOne_inclusion :
    (horn 1 (1 : Fin 2) : (Δ[1] : SSet.{u}).Subcomplex).ι =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
  apply horn.hom_ext
  intro j hj
  have hj₀ : j = 0 := by
    fin_cases j
    · rfl
    · exact (hj rfl).elim
  subst j
  have h : horn.ι (1 : Fin 2) 0 hj ≫ (horn 1 (1 : Fin 2) :
      (Δ[1] : SSet.{u}).Subcomplex).ι =
      horn.ι (1 : Fin 2) 0 hj ≫ stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0 := by
    rw [horn.ι_ι, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (horn.ι (1 : Fin 2) 0 hj ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]),
      Category.id_comp]
  simpa only [SSet.yonedaEquiv_comp, horn.yonedaEquiv_ι] using congrArg SSet.yonedaEquiv h

/-- The instance of HA 3.4.1.10(1) used in the cofinality criterion. -/
private theorem commaProjection_isCartesianFibration (w : F ≫ q = p) (d : Δ[0] ⟶ D)
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (hF : ∀ e : Δ[1] ⟶ C, IsCartesianEdge p e → IsCartesianEdge q (e ≫ F)) :
    IsCartesianFibration (commaProjection F q d) := by
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration q := hq.innerFibration
  constructor
  · constructor
    intro A B j hj
    obtain ⟨i, hi, hlast⟩ := hj
    refine ⟨fun {a b} sq ↦ ?_⟩
    have sqC : CommSq (a ≫ pullback.fst _ _) _ p
        (b ≫ simplicialUndercategoryProjection (d ≫ q)) := ⟨by
      rw [Category.assoc, ← commaProjection_projection w d, ← Category.assoc, sq.w,
        Category.assoc]⟩
    obtain ⟨g⟩ := ((mem_innerFibrations p _ (.intro i hi hlast)).sq_hasLift sqC).exists_lift
    obtain ⟨z, hz₀, hz₁, _⟩ := liftComma w d sq g.l g.fac_left g.fac_right (fun _ _ s ↦
      (isLeftFibration_simplicialUndercategoryRelativeComparison emptyFace d q
        _ i hlast).sq_hasLift s)
    exact CommSq.HasLift.mk' ⟨z, hz₀, hz₁⟩
  · intro b a hab
    obtain ⟨g, hg₀, hg₁, hg⟩ := hp.2 (b ≫ simplicialUndercategoryProjection (d ≫ q))
      (a ≫ pullback.fst _ _) (by
        rw [Category.assoc, ← commaProjection_projection w d, ← Category.assoc, hab,
          Category.assoc])
    let v : (Λ[1, (1 : Fin 2)] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    have hs : CommSq (v ≫ a) (horn 1 (1 : Fin 2) : (Δ[1] : SSet.{u}).Subcomplex).ι
        (commaProjection F q d) b := ⟨by
      rw [Category.assoc, hab, lastHornOne_inclusion, Category.assoc]⟩
    obtain ⟨z, hz₀, hz₁, hz₂⟩ := liftComma w d hs g (by
      rw [lastHornOne_inclusion, Category.assoc, hg₀, Category.assoc]) hg₁ (fun t ht s ↦ by
      apply liftCosliceLastHorn d q 0 s
      have hEdge : MarkedSSet.finalEdge.{u} 0 = 𝟙 _ := by
        rw [MarkedSSet.finalEdge, ← stdSimplex.map_id]
        congr 1
        decide
      rw [hEdge, Category.id_comp, ht]
      exact hF _ hg)
    refine ⟨z, ?_, hz₁, commaProjection_cartesianEdge w d hF z (hz₂.symm ▸ hg)⟩
    have hδ := congrArg (horn.ι (1 : Fin 2) 0 (by decide) ≫ ·) hz₀
    rw [← Category.assoc, horn.ι_ι, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext
        (horn.ι (1 : Fin 2) 0 (by decide) ≫ v) (𝟙 Δ[0]), Category.id_comp] at hδ
    exact hδ


open FiberwiseKanMap

private def cosliceIdentity {base : (Δ[0] : SSet.{u}) ⟶ E}
    {s : E _⦋0⦌} (h : base = point s) : Δ[0] ⟶ simplicialUndercategory base :=
  (simplicialUndercategoryHomEquiv base Δ[0]).symm
    ⟨SSet.const s, (SSet.comp_const _ _).trans h.symm⟩

private theorem cosliceIdentity_probe {base : (Δ[0] : SSet.{u}) ⟶ E}
    {s : E _⦋0⦌} (h : base = point s) {T : SSet.{u}} (a : T ⟶ Δ[0]) :
    (simplicialUndercategoryHomEquiv base T (a ≫ cosliceIdentity h)).val = SSet.const s := by
  rw [simplicialUndercategoryHomEquiv_naturality]
  unfold cosliceIdentity
  rw [Equiv.apply_symm_apply, SSet.comp_const]

private def fiberCommaIn (w : F ≫ q = p) (s : E _⦋0⦌) (y : Δ[0] ⟶ Fiber q s) :
    comma (fiberMap w s) y ⟶ comma F (y ≫ fiberIn q s) :=
  pullback.lift (pullback.fst _ _ ≫ fiberIn p s)
    (pullback.snd _ _ ≫ simplicialUndercategoryPostcomp y (fiberIn q s)) (by
      rw [Category.assoc, Category.assoc, simplicialUndercategoryChange_projection,
        ← pullback.condition_assoc, fiberMap_fst])

private theorem fiberCommaIn_fst (w : F ≫ q = p) (s : E _⦋0⦌) (y : Δ[0] ⟶ Fiber q s) :
    fiberCommaIn w s y ≫ pullback.fst F (simplicialUndercategoryProjection (y ≫ fiberIn q s)) =
      pullback.fst (fiberMap w s) (simplicialUndercategoryProjection y) ≫ fiberIn p s :=
  pullback.lift_fst _ _ _

private theorem fiberCommaIn_snd (w : F ≫ q = p) (s : E _⦋0⦌) (y : Δ[0] ⟶ Fiber q s) :
    fiberCommaIn w s y ≫ pullback.snd F (simplicialUndercategoryProjection (y ≫ fiberIn q s)) =
      pullback.snd (fiberMap w s) (simplicialUndercategoryProjection y) ≫
        simplicialUndercategoryPostcomp y (fiberIn q s) :=
  pullback.lift_snd _ _ _

private theorem fiberCommaIn_base (w : F ≫ q = p) (s : E _⦋0⦌) (y : Δ[0] ⟶ Fiber q s) :
    fiberCommaIn w s y ≫ commaProjection F q (y ≫ fiberIn q s) =
      stdSimplex.isTerminalObj₀.from _ ≫ cosliceIdentity (fiberPoint_base s y) := by
  apply (simplicialUndercategoryHomEquiv _ _).injective
  apply Subtype.ext
  rw [cosliceIdentity_probe, commaProjection, ← Category.assoc (fiberCommaIn w s y),
    fiberCommaIn_snd, simplicialUndercategoryHomEquiv_postcomp,
    simplicialUndercategoryHomEquiv_postcomp, Category.assoc _ (fiberIn q s) q,
    pullback.condition, SSet.comp_const, SSet.comp_const]

/-- The comma object of the strict fiber map is the strict fiber over the identity of the coslice. -/
private theorem fiberComma_isPullback (w : F ≫ q = p) (s : E _⦋0⦌) (y : Δ[0] ⟶ Fiber q s) :
    IsPullback (fiberCommaIn w s y) (stdSimplex.isTerminalObj₀.from _)
      (commaProjection F q (y ≫ fiberIn q s)) (cosliceIdentity (fiberPoint_base s y)) := by
  let d := y ≫ fiberIn q s
  let j := fiberMap w s
  let φ := commaProjection F q d
  let k := cosliceIdentity (fiberPoint_base s y)
  let : Mono (point s) := stdSimplex.isTerminalObj₀.mono_from _
  let : Mono (fiberIn q s) := inferInstanceAs (Mono (pullback.fst q (point s)))
  let : Mono (fiberIn p s) := inferInstanceAs (Mono (pullback.fst p (point s)))
  let lift (c : PullbackCone φ k) : c.pt ⟶ comma j y := by
    let a := c.fst ≫ pullback.fst F (simplicialUndercategoryProjection d)
    let b := c.fst ≫ pullback.snd F (simplicialUndercategoryProjection d)
    let β := (simplicialUndercategoryHomEquiv d c.pt b).val
    have hβ : β ≫ q = SSet.const s := by
      have hb : b ≫ simplicialUndercategoryPostcomp d q = c.fst ≫ φ :=
        Category.assoc _ _ _
      rw [← simplicialUndercategoryHomEquiv_postcomp, hb, c.condition, cosliceIdentity_probe]
    let β₀ : simplicialJoin (Δ[0] : SSet.{u}) c.pt ⟶ Fiber q s :=
      pullback.lift β (stdSimplex.isTerminalObj₀.from _) (hβ.trans (SSet.comp_const _ _).symm)
    have hβ₀ : simplicialJoinInl Δ[0] c.pt ≫ β₀ = y := by
      apply (cancel_mono (fiberIn q s)).1
      rw [Category.assoc, pullback.lift_fst]
      exact (simplicialUndercategoryHomEquiv d c.pt b).property
    have hβ₁ : (simplicialJoinInr Δ[0] c.pt ≫ β₀) ≫ fiberIn q s = a ≫ F := by
      rw [Category.assoc (simplicialJoinInr Δ[0] c.pt) β₀, pullback.lift_fst]
      change simplicialJoinInr Δ[0] c.pt ≫
        (simplicialUndercategoryHomEquiv d c.pt b).val = _
      rw [← simplicialUndercategoryProjection_homEquiv]
      change (c.fst ≫ pullback.snd _ _) ≫ _ = (c.fst ≫ pullback.fst _ _) ≫ F
      rw [Category.assoc c.fst, ← pullback.condition, ← Category.assoc c.fst]
    have ha : a ≫ p = stdSimplex.isTerminalObj₀.from _ ≫ point s := by
      calc
        a ≫ p = (a ≫ F) ≫ q := by rw [Category.assoc a F q, w]
        _ = ((simplicialJoinInr Δ[0] c.pt ≫ β₀) ≫ fiberIn q s) ≫ q :=
          congrArg (· ≫ q) hβ₁.symm
        _ = _ := by
          rw [Category.assoc (simplicialJoinInr Δ[0] c.pt) β₀, pullback.lift_fst,
            Category.assoc (simplicialJoinInr Δ[0] c.pt) β q, hβ,
            SSet.comp_const, SSet.comp_const]
    let a₀ : c.pt ⟶ Fiber p s := pullback.lift a (stdSimplex.isTerminalObj₀.from _) ha
    refine pullback.lift a₀ ((simplicialUndercategoryHomEquiv y c.pt).symm ⟨β₀, hβ₀⟩) ?_
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    apply (cancel_mono (fiberIn q s)).1
    rw [hβ₁, Category.assoc a₀ j, show j ≫ fiberIn q s = _ from fiberMap_fst w s,
      pullback.lift_fst_assoc]
  have hLift (c : PullbackCone φ k) : lift c ≫ fiberCommaIn w s y = c.fst := by
    apply pullback.hom_ext
    · rw [Category.assoc (lift c) (fiberCommaIn w s y), fiberCommaIn_fst,
        ← Category.assoc (lift c) (pullback.fst j (simplicialUndercategoryProjection y))]
      dsimp only [lift]
      rw [pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc (lift c) (fiberCommaIn w s y), fiberCommaIn_snd,
        ← Category.assoc (lift c) (pullback.snd j (simplicialUndercategoryProjection y))]
      apply (simplicialUndercategoryHomEquiv d c.pt).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_postcomp]
      dsimp only [lift]
      rw [pullback.lift_snd, Equiv.apply_symm_apply, pullback.lift_fst]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (fiberCommaIn_base w s y)
    lift hLift (fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
  intro c a ha _
  have h : a ≫ fiberCommaIn w s y = lift c ≫ fiberCommaIn w s y := ha.trans (hLift c).symm
  apply pullback.hom_ext
  · apply (cancel_mono (fiberIn p s)).1
    have h' := congrArg (· ≫ pullback.fst F (simplicialUndercategoryProjection d)) h
    rw [Category.assoc a (fiberCommaIn w s y), Category.assoc (lift c) (fiberCommaIn w s y),
      fiberCommaIn_fst, ← Category.assoc a (pullback.fst j (simplicialUndercategoryProjection y)),
      ← Category.assoc (lift c) (pullback.fst j (simplicialUndercategoryProjection y))] at h'
    exact h'
  · apply (simplicialUndercategoryHomEquiv y c.pt).injective
    apply Subtype.ext
    apply (cancel_mono (fiberIn q s)).1
    rw [← simplicialUndercategoryHomEquiv_postcomp, ← simplicialUndercategoryHomEquiv_postcomp,
      Category.assoc a (pullback.snd j (simplicialUndercategoryProjection y)),
      Category.assoc (lift c) (pullback.snd j (simplicialUndercategoryProjection y))]
    have h' := congrArg (· ≫ pullback.snd F (simplicialUndercategoryProjection d)) h
    rw [Category.assoc a (fiberCommaIn w s y), Category.assoc (lift c) (fiberCommaIn w s y),
      fiberCommaIn_snd] at h'
    exact congrArg (fun f ↦ (simplicialUndercategoryHomEquiv d c.pt f).val) h'

private def identityFiberIso (w : F ≫ q = p) (s : E _⦋0⦌) (y : Δ[0] ⟶ Fiber q s) :
    comma (fiberMap w s) y ≅
      pullback (commaProjection F q (y ≫ fiberIn q s)) (cosliceIdentity (fiberPoint_base s y)) :=
  (fiberComma_isPullback w s y).isoPullback

private theorem identityFiber_isWeaklyContractible (w : F ≫ q = p) (s : E _⦋0⦌)
    [Quasicategory (Fiber q s)] (y : Δ[0] ⟶ Fiber q s) (h : IsCofinal (fiberMap w s)) :
    IsWeaklyContractible
      (pullback (commaProjection F q (y ≫ fiberIn q s)) (cosliceIdentity (fiberPoint_base s y))) := by
  have hy : SSet.const (SSet.yonedaEquiv y) = y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  have hComma := (isCofinal_iff_isWeaklyContractible_pullback (fiberMap w s)).1 h
    (SSet.yonedaEquiv y)
  rw [hy] at hComma
  exact (isWeaklyContractible_iff_of_iso (identityFiberIso w s y)).1 hComma

private theorem cosliceIdentity_isLeftCofinal [E.Quasicategory] {base : (Δ[0] : SSet.{u}) ⟶ E}
    {s : E _⦋0⦌} (h : base = point s) :
    LeanFormalizations.Quasicategories.IsLeftCofinal (cosliceIdentity h) := by
  subst base
  let e := simplicialUndercategoryIsoShared (point s)
  let i := cosliceIdentity (rfl : point s = point s)
  let j : (Δ[0] : SSet.{u}) ⟶ _ :=
    SSet.const (LeanFormalizations.Quasicategories.pointUndercategoryIdentity s)
  have hId : i ≫ e.hom = j := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (i ≫ e.hom) =
      SSet.yonedaEquiv (SSet.const (LeanFormalizations.Quasicategories.pointUndercategoryIdentity s))
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    apply Under.UnderMorphism.ext
    rw [simplicialUndercategoryIsoShared_hom_app_right,
      ← simplicialUndercategoryHomEquiv_stdSimplex_right, pointUndercategoryIdentity_right]
    change ((simplicialUndercategoryHomEquiv (point s) Δ[0])
      ((simplicialUndercategoryHomEquiv (point s) Δ[0]).symm _)).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  let arrowIso : Arrow.mk i ≅ Arrow.mk j := Arrow.isoMk (Iso.refl _) e (by
    change 𝟙 _ ≫ j = i ≫ e.hom
    rw [Category.id_comp, hId])
  have hAnodyne := LeanFormalizations.Quasicategories.IsInitial.leftAnodyneExtensions_point
    (LeanFormalizations.Quasicategories.isInitial_pointUndercategoryIdentity s)
  exact LeanFormalizations.Quasicategories.isLeftCofinal_of_leftAnodyne
    ((LeanFormalizations.Quasicategories.leftFibrations.llp.arrow_mk_iso_iff arrowIso).2 hAnodyne)

/-- Higher Algebra, Lemma 3.4.1.11. Fiberwise left cofinality implies left cofinality
for a map of Cartesian fibrations that preserves Cartesian edges. -/
public theorem leftCofinalOfFiberwiseLeftCofinal : HASpec.LeftCofinalOfFiberwiseLeftCofinal.{u} := by
  intro C D E _ _ _ p q F w hp hq hF hFib
  apply (isCofinal_iff_isWeaklyContractible_pullback F).2
  intro d
  let s := q.app (op ⦋0⦌) d
  let d₀ : (Δ[0] : SSet.{u}) ⟶ D := SSet.const d
  have hd : d₀ ≫ q = point s := SSet.const_comp d q
  let y : Δ[0] ⟶ Fiber q s := pullback.lift d₀ (𝟙 _) (hd.trans (Category.id_comp _).symm)
  have hy : y ≫ fiberIn q s = d₀ := pullback.lift_fst _ _ _
  let φ := commaProjection F q (y ≫ fiberIn q s)
  let k := cosliceIdentity (fiberPoint_base s y)
  have hφ : IsCartesianFibration φ :=
    commaProjection_isCartesianFibration w (y ≫ fiberIn q s) hp hq hF
  let : InnerFibration (pullback.snd q (point s)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q (point s)) hq).innerFibration
  let : (Fiber q s).Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd q (point s))
  have hFiber : IsWeaklyContractible (pullback φ k) :=
    identityFiber_isWeaklyContractible w s y (hFib s)
  have hLeft := IsLeftCofinal.of_isPullback_isCartesianFibration
    (IsPullback.of_hasPullback φ k).flip (cosliceIdentity_isLeftCofinal (fiberPoint_base s y)) hφ
  have hWeak : simplicialGeometricWeakEquivalences (pullback.fst φ k) :=
    (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).1
      (simplicialGeometricWeakEquivalences_of_isCofinal ((isLeftCofinal_iff_isCofinal_opFunctor _).1 hLeft))
  exact (congrArg (fun a ↦ IsWeaklyContractible (comma F a)) hy).mp
    ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hWeak).1 hFiber)

end HABook
