module

public import HigherAlgebra.Operad.StrictConcatenation
public import HigherToposTheory.Chapter4.RelativeColimitMappingFibers
import all HigherToposTheory.Chapter2.HomotopySubcategories
import HigherToposTheory.Chapter2.NerveInnerFibrations
import all HigherAlgebra.FactorizationSystems.Nerve
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.FinitePointed.Active

/-!
# Active subcomplexes and relative cone comparisons

The active subcomplex is the preimage of the nerve of active arity maps.
A relative undercategory comparison with selected targets can be computed
by restricting the full comparison to those same targets.
-/

open CategoryTheory CartesianMonoidalCategory HigherToposTheory
  Limits MorphismProperty Opposite SSet
open HigherAlgebra.Quasicategory (nerveEdge_comp_nerveMap)
open scoped Simplicial

universe u

noncomputable section

namespace HigherAlgebra.Operad.ActiveFiberComparison

open StrictConcatenation (actSub)

private def activeArity : MorphismProperty FinitePointed.{u} :=
  fun _ _ f ↦ f.toFun ⁻¹' {none} = {none}

private instance activeArity_multiplicative : activeArity.{u}.IsMultiplicative where
  id_mem _ := rfl
  comp_mem f g hf hg := FinitePointed.active_comp _ _ _ f g hf hg

private abbrev activeNerve : SSet.{u} :=
  nerve (WideSubcategory activeArity.{u})

private abbrev activeNerveIncl : activeNerve.{u} ⟶ FinitePointed.nerve.{u} :=
  nerveMap (wideSubcategoryInclusion activeArity.{u})

private abbrev activeNerveRange : FinitePointed.nerve.{u}.Subcomplex :=
  SSet.Subcomplex.range activeNerveIncl.{u}

private theorem mem_activeNerveRange_iff {n : SimplexCategoryᵒᵖ}
    (s : FinitePointed.nerve.{u}.obj n) :
    s ∈ activeNerveRange.obj n ↔
      ∀ α : ⦋1⦌ ⟶ n.unop, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
        SSet.yonedaEquiv.symm (FinitePointed.nerve.map α.op s) = nerveEdge f ∧ activeArity f := by
  constructor
  · rintro ⟨v, rfl⟩ α
    obtain ⟨M, N, f, hf⟩ := ComposableArrows.mk₁_surjective (activeNerve.{u}.map α.op v)
    refine ⟨M.obj, N.obj, (wideSubcategoryInclusion activeArity).map f, ?_, f.property⟩
    rw [← NatTrans.naturality_apply, hf]
    exact (SSet.yonedaEquiv_symm_comp _ _).symm.trans
      (nerveEdge_comp_nerveMap (wideSubcategoryInclusion activeArity) f)
  · intro h
    have hall {a b : Fin (n.unop.len + 1)} (f : a ⟶ b) : activeArity (s.map f) := by
      have hα := h (edgeOfOrdinalArrow f)
      rw [nerve_map_edgeOfOrdinalArrow s f] at hα
      exact (HigherAlgebra.FactorizationSystems.exists_nerveEdge_iff (W := activeArity)).1 hα
    let v : activeNerve.{u}.obj n :=
      { obj a := ⟨s.obj a⟩
        map f := ⟨s.map f, hall f⟩
        map_id a := WideSubcategory.hom_ext activeArity (s.map_id a)
        map_comp f g := WideSubcategory.hom_ext activeArity (s.map_comp f g) }
    refine ⟨v, ?_⟩
    change v ⋙ wideSubcategoryInclusion activeArity = s
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ ?_
    simp [v]
    exact (Category.id_comp _).symm

/-- Membership in the active subcomplex is tested on its edges. -/
public theorem mem_activeSub_iff {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    {n : SimplexCategoryᵒᵖ} (s : X.obj n) :
    s ∈ (actSub p).obj n ↔
      ∀ α : ⦋1⦌ ⟶ n.unop, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
        SSet.yonedaEquiv.symm (X.map α.op s) ≫ p = nerveEdge f ∧
          f.toFun ⁻¹' {none} = {none} :=
  Iff.rfl

private theorem actSub_eq_preimage {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
    actSub p = activeNerveRange.preimage p := by
  ext n s
  change s ∈ (actSub p).obj n ↔ p.app n s ∈ activeNerveRange.obj n
  rw [mem_activeSub_iff, mem_activeNerveRange_iff]
  apply forall_congr'
  intro α
  rw [SSet.yonedaEquiv_symm_comp, NatTrans.naturality_apply]
  rfl

/-- The map on active subcomplexes is the pullback of the active inclusion. -/
public theorem isPullback_activeSub {X Y : SSet.{u}}
    (p : Y ⟶ FinitePointed.nerve.{u}) (q : X ⟶ Y)
    (g : (actSub (q ≫ p) : SSet.{u}) ⟶ (actSub p : SSet.{u}))
    (w : g ≫ (actSub p).ι = (actSub (q ≫ p)).ι ≫ q) :
    IsPullback (actSub (q ≫ p)).ι g q (actSub p).ι := by
  have pullbackOfPreimage (R : Y.Subcomplex) (T : X.Subcomplex) (h : T = R.preimage q)
      (g : (T : SSet.{u}) ⟶ (R : SSet.{u})) (w : g ≫ R.ι = T.ι ≫ q) :
      IsPullback T.ι g q R.ι := by
    subst T
    have hg : g = R.fromPreimage q := (cancel_mono R.ι).1
      (w.trans (R.fromPreimage_ι q).symm)
    rw [hg]
    exact (R.isPullback_fromPreimage q).flip
  apply pullbackOfPreimage (actSub p) (actSub (q ≫ p)) _ g w
  rw [actSub_eq_preimage (q ≫ p), actSub_eq_preimage p]
  rfl

/-- The inclusion of the active subcomplex is an inner fibration. -/
public theorem innerFibration_activeSub {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) :
    InnerFibration (actSub p).ι := by
  rw [actSub_eq_preimage]
  let F := wideSubcategoryInclusion activeArity.{u}
  let : Mono activeNerveIncl.{u} :=
    LeanFormalizations.Quasicategories.nerveMap_mono_of_injective F fun a b h ↦ by
      cases a
      cases b
      cases h
      rfl
  let e := asIso (SSet.Subcomplex.toRange activeNerveIncl.{u})
  have hR : SSet.innerFibrations activeNerveRange.{u}.ι :=
    (SSet.innerFibrations.arrow_mk_iso_iff
      (Arrow.isoMk e (Iso.refl _) (by
        change SSet.Subcomplex.toRange activeNerveIncl.{u} ≫ activeNerveRange.ι =
          activeNerveIncl ≫ 𝟙 _
        rw [Category.comp_id, SSet.Subcomplex.toRange_ι]) :
        Arrow.mk activeNerveIncl.{u} ≅ Arrow.mk activeNerveRange.ι)).1
      ((SSet.innerFibration_iff _).1 (innerFibration_nerveMap F))
  exact (SSet.innerFibration_iff _).2
    (SSet.innerFibrations.of_isPullback (activeNerveRange.isPullback_fromPreimage p) hR)

/-- Restricting along a family of targets gives a pullback square. -/
public theorem isPullback_overPullbackMap {X Y Z V : SSet.{u}} {p : X ⟶ Z} {q : Y ⟶ Z}
    (f : X ⟶ Y) (h : f ≫ q = p) (v : V ⟶ Z) :
    let g := pullback.map p v q v f (𝟙 V) (𝟙 Z) (by simp [h]) (by simp)
    IsPullback (pullback.fst p v) g f (pullback.fst q v) := by
  intro g
  have outer : IsPullback (g ≫ pullback.snd q v) (pullback.fst p v) v (f ≫ q) := by
    simpa [g, h] using (IsPullback.of_hasPullback p v).flip
  exact (IsPullback.of_right outer (by simp [g]) (IsPullback.of_hasPullback q v).flip).flip

/-- The relative undercategory comparison restricted to targets in the family `v`. -/
public abbrev restrictedComparison {A B X Y V : SSet.{u}} (i : A ⟶ B) (d : B ⟶ X)
    (q : X ⟶ Y) (v : V ⟶ X) :
    pullback (simplicialUndercategoryProjection d) v ⟶
      pullback (relativeSimplicialUndercategoryProjection i d q) v :=
  pullback.map _ _ _ _ (simplicialUndercategoryRelativeComparison i d q) (𝟙 V) (𝟙 X)
    (by simp [simplicialUndercategoryRelativeComparison_projection]) (by simp)

/-- The comparison between undercategories with selected targets is a trivial Kan
fibration exactly when the restricted relative comparison is. -/
public theorem trivialKanFibrations_targets_iff {A B X Y V W : SSet.{u}}
    {v : V ⟶ X} {w : W ⟶ Y} {q : X ⟶ Y} (m : V ⟶ W) (hm : m ≫ w = v ≫ q)
    (i : A ⟶ B) (d : B ⟶ X) :
    let underRestrict {A B X : SSet.{u}} (i : A ⟶ B) (d : B ⟶ X) :=
      simplicialUndercategoryChange d i (𝟙 X) (by simp)
    let underTargets {A X V : SSet.{u}} (v : V ⟶ X) (d : A ⟶ X) :=
      pullback v (simplicialUndercategoryProjection d)
    let restrictTargets {A B X V : SSet.{u}} (v : V ⟶ X) (i : A ⟶ B) (d : B ⟶ X) :
        underTargets v d ⟶ underTargets v (i ≫ d) :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ underRestrict i d)
        (by rw [Category.assoc, simplicialUndercategoryChange_projection, Category.comp_id,
          pullback.condition])
    let postTargetsAlong {B : SSet.{u}} (d : B ⟶ X) (e : B ⟶ Y) (he : d ≫ q = e) :
        underTargets v d ⟶ underTargets w e :=
      pullback.lift (pullback.fst _ _ ≫ m)
        (pullback.snd _ _ ≫ simplicialUndercategoryChange d (𝟙 B) q (by simpa using he))
        (by rw [Category.assoc, Category.assoc, hm, simplicialUndercategoryChange_projection,
          ← Category.assoc, pullback.condition, Category.assoc])
    let postTargets := postTargetsAlong d (d ≫ q) rfl
    let targets_square :
        restrictTargets v i d ≫
          postTargetsAlong (i ≫ d) (i ≫ d ≫ q) (Category.assoc _ _ _) =
        postTargets ≫ restrictTargets w i (d ≫ q) := by
      apply pullback.hom_ext
      · simp [restrictTargets, postTargets, postTargetsAlong, Category.assoc]
      · simp only [Category.assoc, restrictTargets, postTargets, postTargetsAlong, pullback.lift_snd,
          pullback.lift_snd_assoc, underRestrict, simplicialUndercategoryChange_comp,
          Category.id_comp, Category.comp_id]
    trivialKanFibrations (pullback.lift (restrictTargets v i d) postTargets targets_square) ↔
      trivialKanFibrations (restrictedComparison i d q v) := by
  intro underRestrict underTargets restrictTargets postTargetsAlong postTargets targets_square
  let f := postTargetsAlong (i ≫ d) (i ≫ d ≫ q) (Category.assoc _ _ _)
  let g := restrictTargets w i (d ≫ q)
  let R := relativeSimplicialUndercategory i d q
  let P := pullback f g
  let π := relativeSimplicialUndercategoryProjection i d q
  let ψ : underTargets v d ⟶ P :=
    pullback.lift (restrictTargets v i d) postTargets targets_square
  let a : P ⟶ V := pullback.fst f g ≫ pullback.fst _ _
  have aO : a ≫ m = pullback.snd f g ≫ pullback.fst _ _ := by
    have eq := congrArg (· ≫ pullback.fst w (simplicialUndercategoryProjection (i ≫ d ≫ q)))
      (pullback.condition (f := f) (g := g))
    simpa [a, f, g, postTargets, postTargetsAlong, restrictTargets, Category.assoc] using eq
  let b : P ⟶ R := pullback.lift (pullback.fst f g ≫ pullback.snd _ _)
    (pullback.snd f g ≫ pullback.snd _ _) (by
      have eq := congrArg (· ≫ pullback.snd w (simplicialUndercategoryProjection (i ≫ d ≫ q)))
        (pullback.condition (f := f) (g := g))
      simpa only [f, g, postTargets, postTargetsAlong, restrictTargets, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc] using eq)
  have hb : b ≫ π = a ≫ v := by
    dsimp only [b, π, relativeSimplicialUndercategoryProjection, a]
    simp only [Category.assoc, pullback.lift_fst_assoc]
    rw [← pullback.condition]
  have square : IsPullback b a π v := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ hb) fun s ↦ ?_)
    have hx : s.snd ≫ v = (s.fst ≫ pullback.fst _ _) ≫ simplicialUndercategoryProjection (i ≫ d) :=
      s.condition.symm
    let u : s.pt ⟶ underTargets v (i ≫ d) :=
      pullback.lift s.snd (s.fst ≫ pullback.fst _ _) hx
    have hy : (s.snd ≫ m) ≫ w = (s.fst ≫ pullback.snd _ _) ≫
        simplicialUndercategoryProjection (d ≫ q) := by
      have eq := congrArg (· ≫ simplicialUndercategoryProjection (i ≫ d ≫ q))
        (pullback.condition (f := simplicialUndercategoryChange (r := i ≫ d ≫ q)
          (i ≫ d) (𝟙 A) q (by simp))
          (g := underRestrict i (d ≫ q)))
      simp only [Category.assoc, underRestrict, simplicialUndercategoryChange_projection,
        Category.comp_id] at eq
      rw [Category.assoc, hm, ← Category.assoc, hx, Category.assoc]
      simpa only [Category.assoc] using congrArg (s.fst ≫ ·) eq
    let z : s.pt ⟶ underTargets w (d ≫ q) :=
      pullback.lift (s.snd ≫ m) (s.fst ≫ pullback.snd _ _) hy
    have huz : u ≫ f = z ≫ g := by
      apply pullback.hom_ext
      · simp [u, z, f, g, postTargetsAlong, restrictTargets, Category.assoc]
      · simp only [u, z, f, g, postTargetsAlong, restrictTargets, Category.assoc,
          pullback.lift_snd, pullback.lift_snd_assoc]
        exact congrArg (s.fst ≫ ·) (pullback.condition (f :=
          simplicialUndercategoryChange (r := i ≫ d ≫ q) (i ≫ d) (𝟙 A) q (by simp))
          (g := underRestrict i (d ≫ q)))
    let l := pullback.lift u z huz
    have hla : l ≫ a = s.snd := by simp [l, a, u]
    have hlb : l ≫ b = s.fst := by
      apply pullback.hom_ext <;> simp [l, b, u, z, Category.assoc]
    refine ⟨l, hlb, hla, fun {l'} hb' ha' ↦ ?_⟩
    change s.pt ⟶ P at l'
    dsimp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hb' ha'
    have hbX := congrArg (· ≫ pullback.fst _ _) hb'
    have hbY := congrArg (· ≫ pullback.snd _ _) hb'
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa [l, u, a, Category.assoc] using ha'
      · simpa [l, u, b, Category.assoc] using hbX
    · apply pullback.hom_ext
      · rw [Category.assoc, ← aO, ← Category.assoc, ha', Category.assoc]
        simp [l, z]
      · simpa [l, z, b, Category.assoc] using hbY
  let src := (pullbackSymmetry v (simplicialUndercategoryProjection d))
  have e : Arrow.mk ψ ≅ Arrow.mk (restrictedComparison i d q v) := by
    refine Arrow.isoMk src square.isoPullback ?_
    change src.hom ≫ restrictedComparison i d q v = ψ ≫ square.isoPullback.hom
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, square.isoPullback_hom_fst]
      apply pullback.hom_ext
      · simp [Category.assoc, b, ψ, restrictTargets, src,
          restrictedComparison, pullback.map, underRestrict,
          simplicialUndercategoryRelativeComparison_fst]
      · simp [Category.assoc, b, ψ, postTargets, postTargetsAlong, src,
          restrictedComparison, pullback.map,
          simplicialUndercategoryRelativeComparison_snd]
    · rw [Category.assoc, Category.assoc, square.isoPullback_hom_snd]
      simp [a, ψ, restrictTargets, src, restrictedComparison, pullback.map]
  exact (trivialKanFibrations.arrow_mk_iso_iff e)

end HigherAlgebra.Operad.ActiveFiberComparison
