module

public import HigherAlgebra.Quasicategory.RelativeLimit
import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter4.RelativeColimits

/-!
# Restriction of cones along a map of diagrams

Let `d : B ⟶ X` be a diagram, `k : A ⟶ B` a map and `p : X ⟶ S`. We say that `k` is initial for `d`
relative to `p` (`IsRelativelyInitial p k d`) if cones over `d` are the same as cones over `k ≫ d`,
relative to `p`. This means that the comparison map from the overcategory of `d` to the fiber
product of the overcategories of `k ≫ d` and `d ≫ p` is a trivial fibration.

A cone is a limit relative to `p` if and only if the inclusion of its diagram is initial for it
(`isRelativeLimitDiagram_iff_isRelativelyInitial`). So all operations on relative limits become
operations on this one condition.

* Left anodyne maps are initial for all diagrams (`isRelativelyInitial_of_leftAnodyneExtensions`).
* Initial maps can be composed (`IsRelativelyInitial.comp`) and cancelled
  (`IsRelativelyInitial.of_comp_left`).
* They are stable under pushouts and coproducts (`IsRelativelyInitial.of_isPushout`,
  `IsRelativelyInitial.of_cofan`).

The main consequence is `isRelativeLimitDiagram_map_iff`: if a monomorphism `k : A ⟶ B` is initial
for the diagram of a cone on `B`, then the cone is a relative limit if and only if its restriction
to `A` is one.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open HigherToposTheory (IsCartesianEdge JoinLiftingProblem simplicialJoin simplicialJoinBifunctor
  simplicialJoinInl simplicialJoinInl_naturality simplicialJoinInr simplicialJoinInr_naturality
  simplicialLeftCone
  simplicialLeftConeDiagram simplicialLeftConeFunctor simplicialLeftConePoint
  simplicialOvercategoryRelativeComparison simplicialUndercategory simplicialUndercategoryHomEquiv
  simplicialUndercategoryHomEquiv_naturality trivialKanFibrations relativeSimplicialOvercategory
  simplicialOvercategoryHomEquiv simplicialOvercategoryHomEquiv_change
  simplicialOvercategoryHomEquiv_naturality simplicialOvercategoryHomEquiv_postcomp
  simplicialOvercategoryHomEquiv_restrict simplicialOvercategoryPostcomp
  simplicialOvercategoryRelativeComparison_fst simplicialOvercategoryRelativeComparison_snd
  simplicialOvercategoryChange simplicialOvercategoryRestrict simplicialOvercategory)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (isIso_simplicialJoinInr_initial leftAnodyneExtensions)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A B C D X S : SSet.{u}}

/-- The map `k : A ⟶ B` is initial for the diagram `d : B ⟶ X` relative to `p : X ⟶ S`: the
comparison map from the overcategory of `d` to the fiber product of the overcategories of `k ≫ d`
and of `d ≫ p` is a trivial fibration. -/
@[expose] def IsRelativelyInitial (p : X ⟶ S) (k : A ⟶ B) (d : B ⟶ X) : Prop :=
  trivialKanFibrations (simplicialOvercategoryRelativeComparison k d p)

/-- A cone is a relative limit if and only if the inclusion of its diagram is initial for it. -/
theorem isRelativeLimitDiagram_iff_isRelativelyInitial (p : X ⟶ S) (c : simplicialLeftCone B ⟶ X) :
    IsRelativeLimitDiagram p c ↔ IsRelativelyInitial p (simplicialLeftConeDiagram.app B) c :=
  isRelativeLimitDiagram_iff p c

/-- An edge is Cartesian if and only if the inclusion of its target is initial for it. -/
theorem isCartesianEdge_iff_isRelativelyInitial (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCartesianEdge p e ↔ IsRelativelyInitial p (stdSimplex.δ 0) e :=
  Iff.rfl

/-! ### Initial maps and lifting problems -/

/-- A joined lifting problem whose restriction to `B` is the diagram `d` has a solution if `k` is
initial for `d`. -/
theorem IsRelativelyInitial.hasLift {p : X ⟶ S} {k : A ⟶ B} {d : B ⟶ X}
    (h : IsRelativelyInitial p k d) {U V : SSet.{u}} (j : U ⟶ V) [Mono j]
    (P : JoinLiftingProblem j k p) (hd : simplicialJoinInr U B ≫ P.left = d) : P.HasLift := by
  rw [IsRelativelyInitial, HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at h
  have hr : simplicialJoinInr V A ≫ P.right = k ≫ d := by
    have h₁ := congrArg (simplicialJoinInr U A ≫ ·) P.w
    rwa [← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
      simplicialJoinInr_naturality, Category.id_comp, Category.assoc, hd] at h₁
  have hb : simplicialJoinInr V B ≫ P.base = d ≫ p := by
    have h₁ := congrArg (simplicialJoinInr U B ≫ ·) P.w_left
    rwa [← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      hd] at h₁
  let x := (simplicialOvercategoryHomEquiv d _).symm ⟨P.left, hd⟩
  let y₁ := (simplicialOvercategoryHomEquiv (k ≫ d) _).symm ⟨P.right, hr⟩
  let y₂ := (simplicialOvercategoryHomEquiv (d ≫ p) _).symm ⟨P.base, hb⟩
  have ex : (simplicialOvercategoryHomEquiv d _ x).val = P.left :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have e₁ : (simplicialOvercategoryHomEquiv (k ≫ d) _ y₁).val = P.right :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have e₂ : (simplicialOvercategoryHomEquiv (d ≫ p) _ y₂).val = P.base :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  let y : V ⟶ relativeSimplicialOvercategory k d p := pullback.lift y₁ y₂ (by
    apply (simplicialOvercategoryHomEquiv (k ≫ d ≫ p) _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_restrict, e₁, e₂,
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact P.w_right.symm)
  have sq : CommSq x j (simplicialOvercategoryRelativeComparison k d p) y := ⟨by
    apply pullback.hom_ext
    · rw [Category.assoc, simplicialOvercategoryRelativeComparison_fst, Category.assoc,
        pullback.lift_fst]
      apply (simplicialOvercategoryHomEquiv (k ≫ d) _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_naturality, ex,
        e₁]
      exact P.w.symm
    · rw [Category.assoc, simplicialOvercategoryRelativeComparison_snd, Category.assoc,
        pullback.lift_snd]
      apply (simplicialOvercategoryHomEquiv (d ≫ p) _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_naturality, ex,
        e₂]
      exact P.w_left.symm⟩
  have : sq.HasLift := (h j (monomorphisms.infer_property j)).sq_hasLift sq
  have h₁ : sq.lift ≫ simplicialOvercategoryRestrict (p := d) (r := k ≫ d) k rfl = y₁ := by
    rw [← simplicialOvercategoryRelativeComparison_fst (q := p), sq.fac_right_assoc,
      pullback.lift_fst]
  have h₂ : sq.lift ≫ simplicialOvercategoryPostcomp d p = y₂ := by
    rw [← simplicialOvercategoryRelativeComparison_snd (k := k), sq.fac_right_assoc,
      pullback.lift_snd]
  refine ⟨(simplicialOvercategoryHomEquiv d _ sq.lift).val, ?_, ?_, ?_⟩
  · have := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv d _ z).val) sq.fac_left
    rwa [simplicialOvercategoryHomEquiv_naturality, ex] at this
  · rw [← simplicialOvercategoryHomEquiv_restrict (p := d) (r := k ≫ d) k rfl, h₁, e₁]
  · rw [← simplicialOvercategoryHomEquiv_postcomp, h₂, e₂]

/-- If all joined lifting problems for boundaries of simplices whose restriction to `B` is the
diagram `d` have a solution, then `k` is initial for `d`. -/
private theorem isRelativelyInitial_of_hasLift {p : X ⟶ S} {k : A ⟶ B} {d : B ⟶ X}
    (h : ∀ {U V : SSet.{u}} (j : U ⟶ V) [Mono j] (P : JoinLiftingProblem j k p),
      simplicialJoinInr U B ≫ P.left = d → P.HasLift) : IsRelativelyInitial p k d := by
  refine (HigherToposTheory.trivialKanFibrations_iff _).2 fun m ↦ ?_
  exact ⟨fun {x y} sq ↦ JoinLiftingProblem.hasLift_of_ofOvercategory sq
    (h _ _ (JoinLiftingProblem.inr_ofOvercategory_left sq))⟩

/-- Every map is initial for every diagram relative to the identity. -/
private theorem isRelativelyInitial_id (k : A ⟶ B) (d : B ⟶ X) : IsRelativelyInitial (𝟙 X) k d :=
  isRelativelyInitial_of_hasLift fun _ _ P _ ↦
    ⟨P.base, by rw [P.w_left, Category.comp_id], by rw [P.w_right, Category.comp_id],
      Category.comp_id _⟩

/-- Every cone is a limit relative to the identity. -/
theorem isRelativeLimitDiagram_id (c : simplicialLeftCone B ⟶ X) : IsRelativeLimitDiagram (𝟙 X) c :=
  (isRelativeLimitDiagram_iff_isRelativelyInitial _ _).2 (isRelativelyInitial_id _ _)

/-- A left anodyne map is initial for all diagrams relative to an inner fibration. -/
theorem isRelativelyInitial_of_leftAnodyneExtensions (p : X ⟶ S) [InnerFibration p] {k : A ⟶ B}
    (hk : leftAnodyneExtensions k) (d : B ⟶ X) : IsRelativelyInitial p k d :=
  HigherToposTheory.trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_leftAnodyne k
    ((HigherToposTheory.isLeftAnodyne_iff_leftAnodyneExtensions k).2 hk) d p

/-! ### Composition and cancellation -/

private theorem map_map {U V W : SSet.{u}} (i : U ⟶ V) (j : V ⟶ W) (k : A ⟶ B) (l : B ⟶ C) :
    simplicialJoinBifunctor.map (i ×ₘ k) ≫ simplicialJoinBifunctor.map (j ×ₘ l) =
      simplicialJoinBifunctor.map ((i ≫ j) ×ₘ (k ≫ l)) :=
  (simplicialJoinBifunctor.map_comp _ _).symm

/-- Initial maps can be composed. -/
theorem IsRelativelyInitial.comp {p : X ⟶ S} {k : A ⟶ B} {l : B ⟶ C} {d : C ⟶ X}
    (hk : IsRelativelyInitial p k (l ≫ d)) (hl : IsRelativelyInitial p l d) :
    IsRelativelyInitial p (k ≫ l) d := by
  refine isRelativelyInitial_of_hasLift fun {U V} j _ P hd ↦ ?_
  let P₁ : JoinLiftingProblem j k p :=
    { left := simplicialJoinBifunctor.map (𝟙 U ×ₘ l) ≫ P.left
      right := P.right
      base := simplicialJoinBifunctor.map (𝟙 V ×ₘ l) ≫ P.base
      w := by rw [P.w, ← Category.assoc, map_map, Category.comp_id]
      w_left := by
        rw [Category.assoc, ← P.w_left, ← Category.assoc, ← Category.assoc, map_map, map_map]
        simp only [Category.comp_id, Category.id_comp]
      w_right := by rw [← P.w_right, ← Category.assoc, map_map, Category.comp_id] }
  obtain ⟨m, hm₁, hm₂, hm₃⟩ := hk.hasLift j P₁ (by
    change simplicialJoinInr U B ≫ simplicialJoinBifunctor.map (𝟙 U ×ₘ l) ≫ P.left = l ≫ d
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hd])
  let P₂ : JoinLiftingProblem j l p := ⟨P.left, m, P.base, hm₁, P.w_left, hm₃.symm⟩
  obtain ⟨n, hn₁, hn₂, hn₃⟩ := hl.hasLift j P₂ hd
  change _ ≫ n = m at hn₂
  refine ⟨n, hn₁, ?_, hn₃⟩
  rw [← hm₂, ← hn₂, ← Category.assoc, map_map, Category.comp_id]

/-- Let `l` be initial for `d`. A map on `V ⋆ B` that extends the restriction of `d` along `l`
extends to a map on `V ⋆ C` that extends `d` and lies over a given map to `S`. -/
private theorem IsRelativelyInitial.exists_extension {p : X ⟶ S} {l : B ⟶ C} {d : C ⟶ X}
    (hl : IsRelativelyInitial p l d) {V : SSet.{u}} (b : simplicialJoin V B ⟶ X)
    (s : simplicialJoin V C ⟶ S) (hb : simplicialJoinInr V B ≫ b = l ≫ d)
    (hs : simplicialJoinInr V C ≫ s = d ≫ p)
    (hbs : simplicialJoinBifunctor.map (𝟙 V ×ₘ l) ≫ s = b ≫ p) :
    ∃ m : simplicialJoin V C ⟶ X, simplicialJoinInr V C ≫ m = d ∧
      simplicialJoinBifunctor.map (𝟙 V ×ₘ l) ≫ m = b ∧ m ≫ p = s := by
  let i : (⊥_ SSet.{u}) ⟶ V := initial.to _
  have : Mono i := inferInstanceAs (Mono (initial.to _))
  have hi (K : SSet.{u}) : IsIso (simplicialJoinInr (⊥_ SSet.{u}) K) :=
    isIso_simplicialJoinInr_initial K
  have hn (K : SSet.{u}) : simplicialJoinInr (⊥_ SSet.{u}) K ≫
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 K) = simplicialJoinInr V K :=
    (simplicialJoinInr_naturality i (𝟙 K)).trans (Category.id_comp _)
  let P : JoinLiftingProblem i l p :=
    { left := inv (simplicialJoinInr (⊥_ SSet.{u}) C) ≫ d
      right := b
      base := s
      w := by
        rw [← cancel_epi (simplicialJoinInr (⊥_ SSet.{u}) B), ← Category.assoc, hn, hb,
          ← Category.assoc, simplicialJoinInr_naturality, Category.assoc, IsIso.hom_inv_id_assoc]
      w_left := by
        rw [← cancel_epi (simplicialJoinInr (⊥_ SSet.{u}) C), ← Category.assoc, hn, hs,
          Category.assoc, IsIso.hom_inv_id_assoc]
      w_right := hbs }
  obtain ⟨m, hm₁, hm₂, hm₃⟩ := hl.hasLift i P (IsIso.hom_inv_id_assoc _ _)
  refine ⟨m, ?_, hm₂, hm₃⟩
  rw [← hn, Category.assoc, hm₁]
  exact IsIso.hom_inv_id_assoc _ _

/-- If `l` is initial for `d` relative to `p`, and also for `d ≫ p` relative to a point, then an
initial map `k ≫ l` for `d` gives an initial map `k` for `l ≫ d`. -/
private theorem IsRelativelyInitial.of_comp_right {p : X ⟶ S} {k : A ⟶ B} {l : B ⟶ C} {d : C ⟶ X}
    (hkl : IsRelativelyInitial p (k ≫ l) d) (hl : IsRelativelyInitial p l d)
    (hl' : IsRelativelyInitial (stdSimplex.isTerminalObj₀.from S) l (d ≫ p)) :
    IsRelativelyInitial p k (l ≫ d) := by
  refine isRelativelyInitial_of_hasLift fun {U V} j _ P hd ↦ ?_
  have hb : simplicialJoinInr V B ≫ P.base = l ≫ d ≫ p := by
    rw [← Category.assoc, ← hd, Category.assoc, ← P.w_left, ← Category.assoc,
      simplicialJoinInr_naturality, Category.id_comp]
  obtain ⟨s, hs₁, hs₂, -⟩ := hl'.exists_extension P.base (stdSimplex.isTerminalObj₀.from _) hb
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨m, hm₁, hm₂, hm₃⟩ := hl.exists_extension P.left
    (simplicialJoinBifunctor.map (j ×ₘ 𝟙 C) ≫ s) hd (by
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, hs₁]) (by
      rw [← P.w_left, ← hs₂, ← Category.assoc, ← Category.assoc, map_map, map_map]
      simp only [Category.comp_id, Category.id_comp])
  let P' : JoinLiftingProblem j (k ≫ l) p :=
    { left := m
      right := P.right
      base := s
      w := by rw [P.w, ← hm₂, ← Category.assoc, map_map, Category.comp_id]
      w_left := hm₃.symm
      w_right := by rw [← P.w_right, ← hs₂, ← Category.assoc, map_map, Category.comp_id] }
  obtain ⟨n, hn₁, hn₂, hn₃⟩ := hkl.hasLift j P' hm₁
  change _ ≫ n = m at hn₁
  refine ⟨simplicialJoinBifunctor.map (𝟙 V ×ₘ l) ≫ n, ?_, ?_, ?_⟩
  · rw [← hm₂, ← hn₁, ← Category.assoc, ← Category.assoc, map_map, map_map]
    simp only [Category.comp_id, Category.id_comp]
  · rw [← Category.assoc, map_map, Category.comp_id]
    exact hn₂
  · rw [Category.assoc, hn₃]
    exact hs₂

/-- If the first factor of a composite of trivial fibrations is a right fibration and the second
factor is a trivial fibration, then the first factor is a trivial fibration. -/
private theorem trivialKanFibrations_of_isRightFibration_of_comp {Y Z W : SSet.{u}} {f : Y ⟶ Z}
    {g : Z ⟶ W} (hf : HigherToposTheory.IsRightFibration f) (hg : trivialKanFibrations g)
    (hfg : trivialKanFibrations (f ≫ g)) : trivialKanFibrations f := by
  have hop {K L : SSet.{u}} (l : K ⟶ L) :
      trivialKanFibrations (SSet.opFunctor.map l) ↔ trivialKanFibrations l := by
    have key {K L : SSet.{u}} (l : K ⟶ L) (hl : trivialKanFibrations (SSet.opFunctor.map l)) :
        trivialKanFibrations l := by
      rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hl ⊢
      intro I J i hi
      have : Mono i := hi
      exact (SSet.opEquivalence.{u}.functor.hasLiftingProperty_iff_of_isEquivalence i l).1
        (hl _ (inferInstanceAs (Mono (SSet.opEquivalence.{u}.functor.map i))))
    refine ⟨key l, fun hl ↦ key _ ?_⟩
    exact (trivialKanFibrations.arrow_mk_iso_iff (Arrow.isoMk
      (SSet.opFunctorCompOpFunctorIso.app K) (SSet.opFunctorCompOpFunctorIso.app L)
      (SSet.opFunctorCompOpFunctorIso.hom.naturality l).symm)).2 hl
  refine (hop f).1 (HigherToposTheory.trivialKanFibrations_of_isLeftFibration_of_comp_right
    (HigherToposTheory.isLeftFibration_op_of_isRightFibration hf) ((hop g).2 hg) ?_)
  rw [← Functor.map_comp]
  exact (hop _).2 hfg

/-- Consider a commutative square with a comparison map that is a trivial fibration. After base
change of its target side along `t`, the induced map is a trivial fibration. -/
private theorem trivialKanFibrations_lift_of_baseChange {E₁ E₂ B₁ B₂ T : SSet.{u}} {x : E₁ ⟶ E₂}
    {y₁ : E₁ ⟶ B₁} {y₂ : E₂ ⟶ B₂} {z : B₁ ⟶ B₂} (w : x ≫ y₂ = y₁ ≫ z)
    (h : trivialKanFibrations (pullback.lift x y₁ w)) (t : T ⟶ B₁) :
    trivialKanFibrations (pullback.lift (pullback.fst y₁ t ≫ x) (pullback.snd y₁ t)
      (by rw [Category.assoc, w, pullback.condition_assoc]) :
        pullback y₁ t ⟶ pullback y₂ (t ≫ z)) := by
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at h ⊢
  let v : pullback y₂ (t ≫ z) ⟶ pullback y₂ z :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ t)
      (by rw [pullback.condition, Category.assoc])
  have hv : IsPullback v (pullback.snd y₂ (t ≫ z)) (pullback.snd y₂ z) t := by
    refine IsPullback.of_right (h₁₂ := pullback.fst y₂ z) (h₂₂ := z) (v₁₃ := y₂) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst]
    exact IsPullback.of_hasPullback _ _
  refine (monomorphisms SSet.{u}).rlp.of_isPullback (f' := pullback.fst y₁ t) (f := v) ?_ h
  refine IsPullback.of_bot (h₃₁ := t) (v₂₁ := pullback.snd y₂ (t ≫ z)) (v₂₂ := pullback.snd y₂ z)
    ?_ ?_ hv
  · rw [pullback.lift_snd, pullback.lift_snd]
    exact IsPullback.of_hasPullback _ _
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, v]
    · simp only [Category.assoc, pullback.lift_snd, v, pullback.lift_snd_assoc, pullback.condition]

private theorem trivialKanFibrations_of_baseChange {E₁ E₂ B₁ B₂ T Y : SSet.{u}} {x : E₁ ⟶ E₂}
    {y₁ : E₁ ⟶ B₁} {y₂ : E₂ ⟶ B₂} {z : B₁ ⟶ B₂} (w : x ≫ y₂ = y₁ ≫ z)
    (h : trivialKanFibrations (pullback.lift x y₁ w)) {t : T ⟶ B₁} {f : Y ⟶ pullback y₁ t}
    (hf : HigherToposTheory.IsRightFibration f) {a : Y ⟶ E₂} {b : Y ⟶ T}
    (ha : (f ≫ pullback.fst _ _) ≫ x = a) (hb : f ≫ pullback.snd _ _ = b)
    (w' : a ≫ y₂ = b ≫ t ≫ z) (h' : trivialKanFibrations (pullback.lift a b w')) :
    trivialKanFibrations f := by
  refine trivialKanFibrations_of_isRightFibration_of_comp hf
    (trivialKanFibrations_lift_of_baseChange w h t) ?_
  subst ha hb
  convert h' using 1
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, Category.assoc]
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]

private theorem trivialKanFibrations_lift_restrict {p : X ⟶ S} {k : A ⟶ B} {d : B ⟶ X}
    (hk : IsRelativelyInitial p k d) {r : A ⟶ X} (hr : k ≫ d = r) {s : B ⟶ S} (hs : 𝟙 B ≫ d ≫ p = s)
    {r' : A ⟶ S} (hr' : 𝟙 A ≫ r ≫ p = r') (hr'' : k ≫ s = r')
    {t : simplicialOvercategory s ⟶ simplicialOvercategory r'}
    (ht : t = simplicialOvercategoryRestrict k hr'')
    (w : (simplicialOvercategoryRestrict k hr : simplicialOvercategory d ⟶ _) ≫
        simplicialOvercategoryChange r (𝟙 A) p hr' =
          simplicialOvercategoryChange d (𝟙 B) p hs ≫ t) :
    trivialKanFibrations (pullback.lift _ _ w) := by
  obtain rfl : d ≫ p = s := by rw [← hs, Category.id_comp]
  subst hr hr'' ht
  have h : pullback.lift _ _ w = simplicialOvercategoryRelativeComparison k d p := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact (simplicialOvercategoryRelativeComparison_fst _ _ _).symm
    · rw [pullback.lift_snd]
      exact (simplicialOvercategoryRelativeComparison_snd _ _ _).symm
  rw [h]
  exact hk

private theorem restrict_change {p : X ⟶ S} {k : A ⟶ B} {d : B ⟶ X} {r : A ⟶ X} (hr : k ≫ d = r)
    {s : B ⟶ S} (hs : 𝟙 B ≫ d ≫ p = s) {r' : A ⟶ S} (hr' : 𝟙 A ≫ r ≫ p = r') (hr'' : k ≫ s = r') :
    (simplicialOvercategoryRestrict k hr : simplicialOvercategory d ⟶ _) ≫
        simplicialOvercategoryChange r (𝟙 A) p hr' =
      simplicialOvercategoryChange d (𝟙 B) p hs ≫ simplicialOvercategoryRestrict k hr'' := by
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  have h₁ := simplicialOvercategoryHomEquiv_restrict k hr (𝟙 _)
  have h₂ := simplicialOvercategoryHomEquiv_change d (𝟙 B) p hs (𝟙 _)
  rw [Category.id_comp] at h₁ h₂
  rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_restrict, h₁, h₂,
    HigherToposTheory.simplicialJoin_map_id, HigherToposTheory.simplicialJoin_map_id,
    Category.id_comp, Category.id_comp, Category.assoc]

/-- If `k` is initial for `l ≫ d` and `k ≫ l` is initial for `d`, then the monomorphism `l` is
initial for `d`. -/
theorem IsRelativelyInitial.of_comp_left {p : X ⟶ S} [InnerFibration p] {k : A ⟶ B} {l : B ⟶ C}
    [Mono l] {d : C ⟶ X} (hkl : IsRelativelyInitial p (k ≫ l) d)
    (hk : IsRelativelyInitial p k (l ≫ d)) : IsRelativelyInitial p l d := by
  have w := restrict_change (p := p) (k := k) (d := l ≫ d) (r := (k ≫ l) ≫ d)
    (Category.assoc _ _ _).symm (s := l ≫ d ≫ p) (by rw [Category.id_comp, Category.assoc])
    (r' := (k ≫ l) ≫ d ≫ p) (by rw [Category.id_comp, Category.assoc])
    (Category.assoc _ _ _).symm
  have ht : (simplicialOvercategoryRestrict (p := d ≫ p) l rfl ≫ simplicialOvercategoryRestrict k
      (Category.assoc _ _ _).symm : _ ⟶ simplicialOvercategory ((k ≫ l) ≫ d ≫ p)) =
        simplicialOvercategoryRestrict (k ≫ l) rfl := by
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    have h₂ := simplicialOvercategoryHomEquiv_restrict (p := d ≫ p) l rfl (𝟙 _)
    have h₃ := simplicialOvercategoryHomEquiv_restrict (p := d ≫ p) (k ≫ l) rfl (𝟙 _)
    rw [Category.id_comp] at h₂ h₃
    rw [simplicialOvercategoryHomEquiv_restrict, h₂, h₃, ← Category.assoc, map_map,
      Category.comp_id]
  have ht' : (simplicialOvercategoryRestrict (p := d) l rfl ≫ simplicialOvercategoryRestrict k
      (Category.assoc _ _ _).symm : _ ⟶ simplicialOvercategory ((k ≫ l) ≫ d)) =
        simplicialOvercategoryRestrict (k ≫ l) rfl := by
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    have h₂ := simplicialOvercategoryHomEquiv_restrict (p := d) l rfl (𝟙 _)
    have h₃ := simplicialOvercategoryHomEquiv_restrict (p := d) (k ≫ l) rfl (𝟙 _)
    rw [Category.id_comp] at h₂ h₃
    rw [simplicialOvercategoryHomEquiv_restrict, h₂, h₃, ← Category.assoc, map_map,
      Category.comp_id]
  have w' := restrict_change (p := p) (k := k ≫ l) (d := d) (r := (k ≫ l) ≫ d) rfl
    (s := d ≫ p) (Category.id_comp _) (r' := (k ≫ l) ≫ d ≫ p)
    (by rw [Category.id_comp, Category.assoc]) rfl
  rw [← ht] at w'
  refine trivialKanFibrations_of_baseChange w
    (trivialKanFibrations_lift_restrict hk _ _ _ _ rfl w)
    (HigherToposTheory.isRightFibration_simplicialOvercategoryRelativeComparison l d p) ?_
    (simplicialOvercategoryRelativeComparison_snd _ _ _) w'
    (trivialKanFibrations_lift_restrict hkl _ _ _ rfl ht w')
  exact (congrArg (· ≫ _) (simplicialOvercategoryRelativeComparison_fst _ _ _)).trans ht'

/-! ### Pushouts and coproducts -/

private theorem join_hom_ext {ι : Type*} {F : ι → SSet.{u}} {b : ∀ i, F i ⟶ B}
    (hb : ∀ {Y : SSet.{u}} (f g : B ⟶ Y), (∀ i, b i ≫ f = b i ≫ g) → f = g) {U : SSet.{u}}
    {f g : simplicialJoin U B ⟶ X} (h₀ : simplicialJoinInl U B ≫ f = simplicialJoinInl U B ≫ g)
    (h : ∀ i, simplicialJoinBifunctor.map (𝟙 U ×ₘ b i) ≫ f =
      simplicialJoinBifunctor.map (𝟙 U ×ₘ b i) ≫ g) : f = g := by
  let E := simplicialUndercategoryHomEquiv (simplicialJoinInl U B ≫ g)
  have key : (E B).symm ⟨f, h₀⟩ = (E B).symm ⟨g, rfl⟩ := hb _ _ fun i ↦ (E _).injective <|
    Subtype.ext <| by
      rw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_naturality,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact h i
  exact congrArg Subtype.val ((E B).symm.injective key)

private theorem inl_map (V : SSet.{u}) (k : A ⟶ B) : simplicialJoinInl V A ≫
    simplicialJoinBifunctor.map (𝟙 V ×ₘ k) = simplicialJoinInl V B :=
  (simplicialJoinInl_naturality (𝟙 V) k).trans (Category.id_comp _)

/-- Let `B` be glued from pieces `F i`, and let `G i ⟶ F i` be initial for the restrictions of `d`.
Let `k : A ⟶ B` be a map such that the maps `G i ⟶ B` factor through `A`. If solutions of lifting
problems on the pieces can be glued, then `k` is initial for `d`. -/
private theorem isRelativelyInitial_of_pieces {ι : Type u} {F G : ι → SSet.{u}} {b : ∀ i, F i ⟶ B}
    {a : ∀ i, G i ⟶ A} {k : A ⟶ B} {k' : ∀ i, G i ⟶ F i} (w : ∀ i, k' i ≫ b i = a i ≫ k)
    {p : X ⟶ S} {d : B ⟶ X} (h : ∀ i, IsRelativelyInitial p (k' i) (b i ≫ d))
    (hb : ∀ {Y : SSet.{u}} (f g : B ⟶ Y), (∀ i, b i ≫ f = b i ≫ g) → k ≫ f = k ≫ g → f = g)
    (hg : ∀ {Y : SSet.{u}} (f : ∀ i, F i ⟶ Y) (f₀ : A ⟶ Y), (∀ i, k' i ≫ f i = a i ≫ f₀) →
      ∃ g : B ⟶ Y, (∀ i, b i ≫ g = f i) ∧ k ≫ g = f₀) : IsRelativelyInitial p k d := by
  refine isRelativelyInitial_of_hasLift fun {U V} j _ P hd ↦ ?_
  let P' (i : ι) : JoinLiftingProblem j (k' i) p :=
    { left := simplicialJoinBifunctor.map (𝟙 U ×ₘ b i) ≫ P.left
      right := simplicialJoinBifunctor.map (𝟙 V ×ₘ a i) ≫ P.right
      base := simplicialJoinBifunctor.map (𝟙 V ×ₘ b i) ≫ P.base
      w := by
        have h₁ := congrArg (simplicialJoinBifunctor.map (𝟙 U ×ₘ a i) ≫ ·) P.w
        rw [← Category.assoc, ← Category.assoc, map_map, map_map] at h₁
        rw [← Category.assoc, ← Category.assoc, map_map, map_map, w]
        simpa only [Category.comp_id, Category.id_comp] using h₁
      w_left := by
        rw [Category.assoc, ← P.w_left, ← Category.assoc, ← Category.assoc, map_map, map_map]
        simp only [Category.comp_id, Category.id_comp]
      w_right := by
        rw [Category.assoc, ← P.w_right, ← Category.assoc, ← Category.assoc, map_map, map_map, w] }
  choose n hn₁ hn₂ hn₃ using fun i ↦ (h i).hasLift j (P' i) (by
    change simplicialJoinInr U _ ≫ simplicialJoinBifunctor.map (𝟙 U ×ₘ b i) ≫ P.left = b i ≫ d
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hd])
  let E (K : SSet.{u}) := simplicialUndercategoryHomEquiv (simplicialJoinInl V A ≫ P.right) K
  have hn₀ (i : ι) : simplicialJoinInl V (F i) ≫ n i = simplicialJoinInl V A ≫ P.right := by
    rw [← inl_map V (k' i), Category.assoc, hn₂]
    change simplicialJoinInl V _ ≫ simplicialJoinBifunctor.map (𝟙 V ×ₘ a i) ≫ P.right = _
    rw [← Category.assoc, inl_map]
  obtain ⟨g, hg₁, hg₂⟩ := hg (fun i ↦ (E _).symm ⟨n i, hn₀ i⟩) ((E _).symm ⟨P.right, rfl⟩)
    fun i ↦ (E _).injective <| Subtype.ext <| by
      rw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_naturality,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hn₂ i
  have hm₁ (i : ι) : simplicialJoinBifunctor.map (𝟙 V ×ₘ b i) ≫ (E _ g).val = n i := by
    rw [← simplicialUndercategoryHomEquiv_naturality, hg₁, Equiv.apply_symm_apply]
  have hm₂ : simplicialJoinBifunctor.map (𝟙 V ×ₘ k) ≫ (E _ g).val = P.right := by
    rw [← simplicialUndercategoryHomEquiv_naturality, hg₂, Equiv.apply_symm_apply]
  have hb' {Y : SSet.{u}} (f g : B ⟶ Y) (h : ∀ i : Option ι, (match i with
      | none => ⟨A, k⟩
      | some i => ⟨F i, b i⟩ : Σ K : SSet.{u}, (K ⟶ B)).2 ≫ f = (match i with
      | none => ⟨A, k⟩
      | some i => ⟨F i, b i⟩ : Σ K : SSet.{u}, (K ⟶ B)).2 ≫ g) : f = g :=
    hb f g (fun i ↦ h (some i)) (h none)
  refine ⟨(E _ g).val, join_hom_ext hb' ?_ ?_, hm₂, join_hom_ext hb' ?_ ?_⟩
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, (E _ g).property,
      ← inl_map U k, Category.assoc, ← P.w, ← Category.assoc, ← Category.assoc,
      simplicialJoinInl_naturality]
  · rintro (_ | i)
    · change simplicialJoinBifunctor.map (𝟙 U ×ₘ k) ≫ _ = simplicialJoinBifunctor.map (𝟙 U ×ₘ k) ≫ _
      refine Eq.trans ?_ ((congrArg (simplicialJoinBifunctor.map (j ×ₘ 𝟙 A) ≫ ·) hm₂).trans P.w)
      rw [← Category.assoc, ← Category.assoc, map_map, map_map]
      simp only [Category.comp_id, Category.id_comp]
    · change simplicialJoinBifunctor.map (𝟙 U ×ₘ b i) ≫ _ =
        simplicialJoinBifunctor.map (𝟙 U ×ₘ b i) ≫ _
      refine Eq.trans ?_ (hn₁ i)
      rw [← hm₁, ← Category.assoc, ← Category.assoc, map_map, map_map]
      simp only [Category.comp_id, Category.id_comp]
  · rw [← Category.assoc, (E _ g).property, ← inl_map V k, Category.assoc, Category.assoc,
      P.w_right]
  · rintro (_ | i)
    · change simplicialJoinBifunctor.map (𝟙 V ×ₘ k) ≫ _ = simplicialJoinBifunctor.map (𝟙 V ×ₘ k) ≫ _
      rw [← Category.assoc, hm₂, P.w_right]
    · change simplicialJoinBifunctor.map (𝟙 V ×ₘ b i) ≫ _ =
        simplicialJoinBifunctor.map (𝟙 V ×ₘ b i) ≫ _
      rw [← Category.assoc, hm₁]
      exact hn₃ i

/-- A pushout of an initial map is initial. -/
theorem IsRelativelyInitial.of_isPushout {A' B' : SSet.{u}} {k : A ⟶ B} {a : A ⟶ A'} {b : B ⟶ B'}
    {k' : A' ⟶ B'} (sq : IsPushout k a b k') {p : X ⟶ S} {d : B' ⟶ X}
    (h : IsRelativelyInitial p k (b ≫ d)) : IsRelativelyInitial p k' d :=
  isRelativelyInitial_of_pieces (ι := PUnit) (F := fun _ ↦ B) (G := fun _ ↦ A) (b := fun _ ↦ b)
    (a := fun _ ↦ a) (k' := fun _ ↦ k) (fun _ ↦ sq.w) (fun _ ↦ h)
    (fun _ _ h₁ h₂ ↦ sq.hom_ext (h₁ ⟨⟩) h₂)
    fun f f₀ h ↦ ⟨sq.desc (f ⟨⟩) f₀ (h ⟨⟩), fun _ ↦ sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩

/-- A coproduct of initial maps is initial. It is enough that the pieces of the source are jointly
epimorphic. -/
theorem IsRelativelyInitial.of_cofan {J : Type u} {F G : J → SSet.{u}} {b : ∀ j, F j ⟶ B}
    (hB : IsColimit (Cofan.mk B b)) {a : ∀ j, G j ⟶ A}
    (hA : ∀ {Y : SSet.{u}} (f g : A ⟶ Y), (∀ j, a j ≫ f = a j ≫ g) → f = g) {k : A ⟶ B}
    {k' : ∀ j, G j ⟶ F j} (w : ∀ j, k' j ≫ b j = a j ≫ k) {p : X ⟶ S} {d : B ⟶ X}
    (h : ∀ j, IsRelativelyInitial p (k' j) (b j ≫ d)) : IsRelativelyInitial p k d :=
  isRelativelyInitial_of_pieces w h (fun _ _ h₁ _ ↦ Cofan.IsColimit.hom_ext hB _ _ h₁)
    fun f f₀ h ↦ ⟨Cofan.IsColimit.desc hB f, fun j ↦ Cofan.IsColimit.fac hB f j,
      hA _ _ fun j ↦ by
        have h₁ := Cofan.IsColimit.fac hB f j
        change a j ≫ k ≫ _ = a j ≫ f₀
        change b j ≫ _ = f j at h₁
        rw [← Category.assoc, ← w, Category.assoc, h₁, h]⟩

/-! ### Restriction of relative limits -/

/-- Let `A ⟶ B` be a monomorphism. The map of cones `A◁ ⟶ B◁` is initial for all diagrams relative
to an inner fibration, since both cone points are initial. -/
private theorem isRelativelyInitial_simplicialLeftConeFunctor_map (p : X ⟶ S) [InnerFibration p]
    (k : A ⟶ B) [Mono k] (c : simplicialLeftCone B ⟶ X) :
    IsRelativelyInitial p (simplicialLeftConeFunctor.map k) c := by
  have hA := LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point A
  have hB := LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point B
  have : Mono (simplicialLeftConeFunctor.map k) := HigherToposTheory.simplicialJoin_map_mono (𝟙 _) k
  refine IsRelativelyInitial.of_comp_left (k := simplicialLeftConePoint.app A) ?_
    (isRelativelyInitial_of_leftAnodyneExtensions p hA _)
  rw [← show simplicialLeftConePoint.app B = simplicialLeftConePoint.app A ≫
    simplicialLeftConeFunctor.map k from
      (Category.id_comp _).symm.trans (simplicialLeftConePoint.naturality k)]
  exact isRelativelyInitial_of_leftAnodyneExtensions p hB _

/-- Let `A ⟶ B` be a monomorphism that is initial for the diagram of a cone on `B`. Then the cone is
a limit relative to `p` if and only if its restriction to `A` is one. -/
theorem isRelativeLimitDiagram_map_iff [S.Quasicategory] {p : X ⟶ S} [InnerFibration p]
    {k : A ⟶ B} [Mono k] {c : simplicialLeftCone B ⟶ X}
    (h : IsRelativelyInitial p k (simplicialLeftConeDiagram.app B ≫ c)) :
    IsRelativeLimitDiagram p (simplicialLeftConeFunctor.map k ≫ c) ↔
      IsRelativeLimitDiagram p c := by
  have : Mono (simplicialLeftConeDiagram.app B) := mono_simplicialLeftConeDiagram B
  have : InnerFibration (stdSimplex.isTerminalObj₀.from S) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  have h₁ := isRelativelyInitial_simplicialLeftConeFunctor_map p k c
  have w : simplicialLeftConeDiagram.app A ≫ simplicialLeftConeFunctor.map k =
      k ≫ simplicialLeftConeDiagram.app B := (simplicialLeftConeDiagram.naturality k).symm
  rw [isRelativeLimitDiagram_iff_isRelativelyInitial,
    isRelativeLimitDiagram_iff_isRelativelyInitial]
  constructor
  · intro h₂
    have h₃ := h₂.comp h₁
    rw [w] at h₃
    exact h₃.of_comp_left h
  · intro h₂
    have h₃ := h.comp h₂
    rw [← w] at h₃
    exact h₃.of_comp_right h₁ (isRelativelyInitial_simplicialLeftConeFunctor_map _ k _)

end HigherAlgebra.Quasicategory
