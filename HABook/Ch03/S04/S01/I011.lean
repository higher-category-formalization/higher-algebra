module

public import HASpec.Ch03.S04.S01.I011
import HigherToposTheory.Chapter4.RelativeColimitBaseChange

open CategoryTheory Limits Opposite SSet HigherToposTheory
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

#print axioms commaProjection_isCartesianFibration

end HABook
