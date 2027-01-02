module

public import HigherAlgebra.Fibrations.CocartesianArrows
public import HigherAlgebra.Fibrations.Pushforwards
-- Use `fiberSource` and `endpoints`, which describe the source map on the fibers over `S`.
import all HigherAlgebra.Fibrations.ArrowTargetTransport
import HigherAlgebra.Fibrations.FiberMaps
-- Use `isCocartesianEdge_comp_iff`, which compares coCartesian edges for `p` and for `p ≫ q`.
import all HigherAlgebra.MarkedSimplicialSet.LocalFibrations
-- Use `exists_cocartesian_lift_with_prescribed_image`, which adjusts a coCartesian lift.
import all HigherAlgebra.Module.ModuleInertEdges
import HigherAlgebra.Operad.Generalized.FamilyAlgebraFibrations
import HigherAlgebra.Operad.MonoidalEnvelope
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.FiberwiseEquivalence
import HigherToposTheory.Chapter5.PresentableRightLimitSections
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

/-!
# Fiber products of simplicial sets of coCartesian arrows

Let `q : E ⟶ O` and `p : C ⟶ A` be coCartesian fibrations, `i : A ⟶ O` a map, and `π` a trivial
Kan fibration over `A` from the base change of `E` to `C`. Let `H` be a homotopy of maps `S ⟶ O`
whose end is the composite of `k : S ⟶ A` and `i`. Then the coCartesian arrows over `H` have a
target map to the base change of `C` along `k` (`IsArrowProjection`). It is a categorical fibration,
and it preserves coCartesian edges over `S`.

Given two such target maps to the same base change, their fiber product is a coCartesian fibration
over `S` (`isCocartesianFibration_fiberProduct`). If transport identifies the source of an arrow
with its target and one further object, then the fibers of the fiber product are products of three
factors (`categoricalEquivalences_lift_fiberProduct`).
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Quasicategory Limits MonoidalCategory
open Opposite SSet
open HigherToposTheory (AreHomotopic baseChangeMap_fst IsCocartesianEdge IsCocartesianFibration
  trivialKanFibrations isCocartesianFibration_iff_exists_isCocartesianEdge
  isCocartesianFibration_of_isPullback categoricalEquivalences_of_trivialKanFibrations'
  trivialKanFibrations_eq_rlp_monomorphisms categoricalEquivalences_iff_of_areHomotopic)
open HigherToposTheory.CartesianIntervalCorrespondence (isCocartesianEdge_iff_of_equivalence_over)
open HigherToposTheory.CocartesianSliceExponentials (isCocartesianEdge_iff_of_isPullback)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Fibrations

variable {A C E O R S : SSet.{u}}

/-! ### Simplicial sets of coCartesian arrows -/

/-- A simplicial set whose `n`-simplices correspond to the families of coCartesian arrows over `H`
with parameters in `Δ[n]` is isomorphic to the simplicial set of coCartesian arrows over `H`. -/
private theorem exists_iso_cocartesianArrows {q : E ⟶ O} {H : S ⊗ (Δ[1] : SSet.{u}) ⟶ O}
    (b : ∀ {n : SimplexCategory}, R.obj (op n) → ((stdSimplex.obj n : SSet.{u}) ⟶ S))
    (h : ∀ {n : SimplexCategory}, R.obj (op n) → ((stdSimplex.obj n : SSet.{u}) ⊗ Δ[1] ⟶ E))
    (hb : ∀ {m n : SimplexCategory} (f : m ⟶ n) (z : R.obj (op n)),
      b (R.map f.op z) = stdSimplex.map f ≫ b z)
    (hh : ∀ {m n : SimplexCategory} (f : m ⟶ n) (z : R.obj (op n)),
      h (R.map f.op z) = stdSimplex.map f ▷ _ ≫ h z)
    (w : ∀ {n : SimplexCategory} (z : R.obj (op n)), h z ≫ q = b z ▷ _ ≫ H)
    (hc : ∀ {n : SimplexCategory} (z : R.obj (op n)) v,
      IsCocartesianEdge q (lift (SSet.const v) (𝟙 _) ≫ h z))
    (inj : ∀ {n : SimplexCategory} (z z' : R.obj (op n)), b z = b z' → h z = h z' → z = z')
    (surj : ∀ {n : SimplexCategory} (b' : (stdSimplex.obj n : SSet.{u}) ⟶ S) (h' : _ ⊗ Δ[1] ⟶ E),
      h' ≫ q = b' ▷ _ ≫ H → (∀ v, IsCocartesianEdge q (lift (SSet.const v) (𝟙 _) ≫ h')) →
        ∃ z : R.obj (op n), b z = b' ∧ h z = h') :
    ∃ i : R ≅ cocartesianArrows q H, ∀ {n : SimplexCategory} (z : R.obj (op n)),
      (i.hom ≫ cocartesianArrows.base q H).app (op n) z = SSet.yonedaEquiv (b z) ∧
      (i.hom ≫ ι₀ ≫ cocartesianArrows.arrow q H).app (op n) z = SSet.yonedaEquiv (ι₀ ≫ h z) ∧
      (i.hom ≫ ι₁ ≫ cocartesianArrows.arrow q H).app (op n) z = SSet.yonedaEquiv (ι₁ ≫ h z) := by
  choose F hF hF' using fun {n} (z : R.obj (op n)) ↦ cocartesianArrows.exists_lift _ _ (w z) (hc z)
  let f : R ⟶ cocartesianArrows q H :=
    { app n := ↾fun z ↦ SSet.yonedaEquiv (F (n := n.unop) z)
      naturality m n g := ConcreteCategory.hom_ext _ _ fun z ↦ by
        change SSet.yonedaEquiv (F (R.map g.unop.op z)) =
          (cocartesianArrows q H).map g.unop.op (SSet.yonedaEquiv (F z))
        rw [SSet.yonedaEquiv_naturality]
        refine congrArg _ (cocartesianArrows.hom_ext ?_ ?_)
        · rw [hF, Category.assoc, hF, hb]
        · rw [hF', comp_whiskerRight, Category.assoc, hF', hh] }
  have : IsIso f := by
    refine (NatTrans.isIso_iff_isIso_app f).2 fun n ↦ (isIso_iff_bijective _).2
      ⟨fun z z' e ↦ ?_, fun y ↦ ?_⟩
    · have e : F z = F z' := SSet.yonedaEquiv.injective e
      exact inj z z' (by rw [← hF, e, hF]) (by rw [← hF', e, hF'])
    · obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.surjective y
      obtain ⟨z, h₁, h₂⟩ := surj (n := n.unop) (g ≫ cocartesianArrows.base q H)
        (g ▷ _ ≫ cocartesianArrows.arrow q H)
        (by rw [Category.assoc, cocartesianArrows.arrow_comp, comp_whiskerRight_assoc])
        fun v ↦ by
          rw [lift_whiskerRight_assoc, SSet.const_comp]
          exact cocartesianArrows.isCocartesianEdge_arrow q H _
      exact ⟨z, congrArg SSet.yonedaEquiv (cocartesianArrows.hom_ext ((hF z).trans h₁)
        ((hF' z).trans h₂))⟩
  refine ⟨asIso f, fun z ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [← hF, SSet.yonedaEquiv_comp]
    rfl
  · rw [← hF', ι₀_comp_assoc, SSet.yonedaEquiv_comp]
    rfl
  · rw [← hF', ι₁_comp_assoc, SSet.yonedaEquiv_comp]
    rfl

private theorem trivialKanFibrations_of_isPullback {X' X T' T : SSet.{u}} {a : X' ⟶ X}
    {f' : X' ⟶ T'} {f : X ⟶ T} {b : T' ⟶ T} (sq : IsPullback a f' f b)
    (h : trivialKanFibrations f) :
    trivialKanFibrations f' := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h ⊢
  exact MorphismProperty.of_isPullback sq h

/-! ### Target maps -/

/-- The fibers of `π` are equivalences. -/
private theorem exists_fiberMap {q : E ⟶ O} {i : A ⟶ O} {π : pullback q i ⟶ C} {p : C ⟶ A}
    (hπ : π ≫ p = pullback.snd _ _) (hπ' : trivialKanFibrations π) (z : A _⦋0⦌) :
    ∃ Q : strictFiber q (i.app _ z) ⟶ strictFiber p z, categoricalEquivalences Q ∧
      ∀ {B : SSet.{u}} (g : B ⟶ pullback q i) (F : B ⟶ strictFiber q (i.app _ z))
        (G : B ⟶ strictFiber p z), g ≫ pullback.snd _ _ = SSet.const z →
        g ≫ pullback.fst _ _ = F ≫ pullback.fst _ _ → g ≫ π = G ≫ pullback.fst _ _ →
          F ≫ Q = G := by
  obtain ⟨j, hj⟩ := exists_fiber_iso_of_isPullback (.of_hasPullback q i) (x := z) rfl
  refine ⟨j.inv ≫ HigherToposTheory.baseChangeMap hπ (SSet.const z),
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_of_trivialKanFibrations' (trivialKanFibrations_of_isPullback
        (HigherToposTheory.isPullback_baseChangeMap hπ _) hπ')), fun {B} g F G hg hF hG ↦ ?_⟩
  have e : F ≫ j.inv = pullback.lift g (stdSimplex.isTerminalObj₀.from B)
      (by rw [hg, SSet.comp_const]) := by
    rw [Iso.comp_inv_eq]
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, hj, pullback.lift_fst_assoc, hF]
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [← Category.assoc, e, Category.assoc, HigherToposTheory.baseChangeMap_fst,
    pullback.lift_fst_assoc, hG]

/-- The simplicial set `R` is isomorphic to the simplicial set of coCartesian arrows over `H`, where
`a` is the source of an arrow, and `f` is given by the parameter of an arrow and by the image of its
target under `π`. -/
def IsArrowProjection (q : E ⟶ O) (i : A ⟶ O) (π : pullback q i ⟶ C) (p : C ⟶ A) (k : S ⟶ A)
    (H : S ⊗ (Δ[1] : SSet.{u}) ⟶ O) (a : R ⟶ E) (f : R ⟶ pullback p k) : Prop :=
  ∃ e : R ≅ cocartesianArrows q H, a = e.hom ≫ ι₀ ≫ cocartesianArrows.arrow q H ∧
    f ≫ pullback.snd _ _ = e.hom ≫ cocartesianArrows.base q H ∧
    ∃ t, t ≫ pullback.fst _ _ = e.hom ≫ ι₁ ≫ cocartesianArrows.arrow q H ∧
      t ≫ pullback.snd _ _ = f ≫ pullback.snd _ _ ≫ k ∧ t ≫ π = f ≫ pullback.fst _ _

/-- Let the `n`-simplices of `R` correspond to the families `h z` of coCartesian arrows over `H`
with parameters `b z : Δ[n] ⟶ S`. Then `R` is an arrow projection. -/
theorem IsArrowProjection.of_simplices {q : E ⟶ O} {i : A ⟶ O} {π : pullback q i ⟶ C} {p : C ⟶ A}
    {k : S ⟶ A} {H : S ⊗ (Δ[1] : SSet.{u}) ⟶ O} {a : R ⟶ E} {f : R ⟶ pullback p k}
    (b : ∀ {n : SimplexCategory}, R.obj (op n) → ((stdSimplex.obj n : SSet.{u}) ⟶ S))
    (h : ∀ {n : SimplexCategory}, R.obj (op n) → ((stdSimplex.obj n : SSet.{u}) ⊗ Δ[1] ⟶ E))
    (hb : ∀ {m n : SimplexCategory} (f : m ⟶ n) (z : R.obj (op n)),
      b (R.map f.op z) = stdSimplex.map f ≫ b z)
    (hh : ∀ {m n : SimplexCategory} (f : m ⟶ n) (z : R.obj (op n)),
      h (R.map f.op z) = stdSimplex.map f ▷ _ ≫ h z)
    (w : ∀ {n : SimplexCategory} (z : R.obj (op n)), h z ≫ q = b z ▷ _ ≫ H)
    (hc : ∀ {n : SimplexCategory} (z : R.obj (op n)) v,
      IsCocartesianEdge q (lift (SSet.const v) (𝟙 _) ≫ h z))
    (inj : ∀ {n : SimplexCategory} (z z' : R.obj (op n)), b z = b z' → h z = h z' → z = z')
    (surj : ∀ {n : SimplexCategory} (b' : (stdSimplex.obj n : SSet.{u}) ⟶ S) (h' : _ ⊗ Δ[1] ⟶ E),
      h' ≫ q = b' ▷ _ ≫ H → (∀ v, IsCocartesianEdge q (lift (SSet.const v) (𝟙 _) ≫ h')) →
        ∃ z : R.obj (op n), b z = b' ∧ h z = h')
    (ha : ∀ {n : SimplexCategory} (z : R.obj (op n)),
      a.app (op n) z = SSet.yonedaEquiv (ι₀ ≫ h z))
    (hf : ∀ {n : SimplexCategory} (z : R.obj (op n)),
      (f ≫ pullback.snd _ _).app (op n) z = SSet.yonedaEquiv (b z))
    (t : R ⟶ pullback q i) (ht : ∀ {n : SimplexCategory} (z : R.obj (op n)),
      (t ≫ pullback.fst _ _).app (op n) z = SSet.yonedaEquiv (ι₁ ≫ h z))
    (hts : t ≫ pullback.snd _ _ = f ≫ pullback.snd _ _ ≫ k) (ht' : t ≫ π = f ≫ pullback.fst _ _) :
    IsArrowProjection q i π p k H a f := by
  obtain ⟨e, he⟩ := exists_iso_cocartesianArrows b h hb hh w hc inj surj
  have key {X : SSet.{u}} {g g' : R ⟶ X}
      (H : ∀ {n : SimplexCategory} (z : R.obj (op n)), g.app (op n) z = g'.app (op n) z) : g = g' :=
    NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ H (n := n.unop) z)
  exact ⟨e, key fun z ↦ (ha z).trans (he z).2.1.symm, key fun z ↦ (hf z).trans (he z).1.symm,
    t, key fun z ↦ (ht z).trans (he z).2.2.symm, hts, ht'⟩

namespace IsArrowProjection

variable [A.Quasicategory] [O.Quasicategory] [S.Quasicategory] {q : E ⟶ O} {i : A ⟶ O}
  {π : pullback q i ⟶ C} {p : C ⟶ A} {k : S ⟶ A} {H : S ⊗ (Δ[1] : SSet.{u}) ⟶ O} {a : R ⟶ E}
  {f : R ⟶ pullback p k} (h : IsArrowProjection q i π p k H a f)
  (hq : IsCocartesianFibration q) (hp : IsCocartesianFibration p) (hπ : π ≫ p = pullback.snd _ _)
  (hπ' : trivialKanFibrations π)

include hq

omit [A.Quasicategory] [O.Quasicategory] [S.Quasicategory] in
include h in
/-- The projection of the simplicial set of arrows to the base is a coCartesian fibration. -/
theorem isCocartesianFibration : IsCocartesianFibration (f ≫ pullback.snd _ _) := by
  obtain ⟨e, -, hb, -⟩ := h
  exact isCocartesianFibration_of_isPullback (q := e.hom) (g := 𝟙 _)
    (.of_horiz_isIso ⟨by rw [hb, Category.comp_id]⟩)
    (cocartesianArrows.isCocartesianFibration_base hq)

omit [A.Quasicategory] [O.Quasicategory] [S.Quasicategory] in
private theorem isCocartesianEdge_iff_source (e : R ≅ cocartesianArrows q H)
    (hb : f ≫ pullback.snd _ _ = e.hom ≫ cocartesianArrows.base q H) (d : (Δ[1] : SSet.{u}) ⟶ R) :
    IsCocartesianEdge (f ≫ pullback.snd _ _) d ↔
      IsCocartesianEdge q ((d ≫ e.hom) ≫ ι₀ ≫ cocartesianArrows.arrow q H) := by
  rw [isCocartesianEdge_iff_of_isPullback (t := 𝟙 _) (cocartesianArrows.isCocartesianFibration_base
    (H := H) hq) (.of_horiz_isIso (fst := e.hom) ⟨by rw [hb, Category.comp_id]⟩),
    cocartesianArrows.isCocartesianEdge_base_iff hq]

include h

omit [A.Quasicategory] [O.Quasicategory] [S.Quasicategory] in
/-- The source map preserves coCartesian edges. -/
theorem isCocartesianEdge_comp_source {d : (Δ[1] : SSet.{u}) ⟶ R}
    (hd : IsCocartesianEdge (f ≫ pullback.snd _ _) d) : IsCocartesianEdge q (d ≫ a) := by
  obtain ⟨e, rfl, hb, -⟩ := h
  simpa only [Category.assoc] using (isCocartesianEdge_iff_source hq e hb d).1 hd

include hp hπ hπ'

omit [S.Quasicategory] in
/-- The target map preserves coCartesian edges. -/
theorem isCocartesianEdge_comp {d : (Δ[1] : SSet.{u}) ⟶ R}
    (hd : IsCocartesianEdge (f ≫ pullback.snd _ _) d) :
    IsCocartesianEdge (pullback.snd p k) (d ≫ f) := by
  obtain ⟨e, -, hb, t, ht, -, ht'⟩ := h
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have hq' := isCocartesianFibration_of_isPullback (.of_hasPullback q i) hq
  have h₁ : IsCocartesianEdge (pullback.snd q i) (d ≫ t) := by
    rw [isCocartesianEdge_iff_of_isPullback hq (.of_hasPullback q i), Category.assoc, ht,
      ← Category.assoc]
    exact cocartesianArrows.isCocartesianEdge_ι₁_arrow _
      ((isCocartesianEdge_iff_source hq e hb d).1 hd)
  rw [← hπ] at hq' h₁
  rw [isCocartesianEdge_iff_of_isPullback hp (.of_hasPullback p k), Category.assoc, ← ht',
    ← Category.assoc]
  exact (isCocartesianEdge_iff_of_equivalence_over _ _
    ((categoricalFibrations_iff_quasicategoryIsofibrations _).2 hp.quasicategoryIsofibrations)
    ((categoricalFibrations_iff_quasicategoryIsofibrations _).2 hq'.quasicategoryIsofibrations)
    (categoricalEquivalences_of_trivialKanFibrations' hπ') _).1 h₁

omit [A.Quasicategory] hp in
/-- The target map is a categorical fibration. -/
theorem categoricalFibrations (hH : ι₁ ≫ H = k ≫ i) : categoricalFibrations f := by
  obtain ⟨e, -, hb, t, ht, hts, ht'⟩ := h
  let l : pullback q (ι₁ ≫ H) ⟶ pullback q i := pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ k) (by rw [pullback.condition, Category.assoc]; exact congrArg (_ ≫ ·) hH)
  have sq : IsPullback l (pullback.snd _ _) (pullback.snd q i) k := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (.of_hasPullback q i)
    rw [pullback.lift_fst, ← hH]
    exact .of_hasPullback _ _
  let g : pullback q (ι₁ ≫ H) ⟶ pullback p k := pullback.lift (l ≫ π) (pullback.snd _ _)
    (by rw [Category.assoc, hπ, sq.w])
  have sq' : IsPullback l g π (pullback.fst p k) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd p k) ?_ (pullback.lift_fst _ _ _).symm
      (.of_hasPullback p k)
    rwa [pullback.lift_snd, hπ]
  have hf : f = e.hom ≫ cocartesianArrows.target q H ≫ g := by
    apply pullback.hom_ext
    · rw [← ht']
      simp only [g, Category.assoc, pullback.lift_fst]
      simp only [← Category.assoc]
      refine congrArg (· ≫ π) (pullback.hom_ext ?_ ?_)
      · simp only [l, Category.assoc, pullback.lift_fst, ht, cocartesianArrows.target_fst]
      · simp only [l, Category.assoc, pullback.lift_snd, hts, cocartesianArrows.target_snd_assoc]
        rw [← Category.assoc, hb, Category.assoc]
    · simp only [g, Category.assoc, pullback.lift_snd, hb, cocartesianArrows.target_snd]
  have hg := trivialKanFibrations_of_isPullback sq' hπ'
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences] at hg
  rw [hf]
  exact SSet.categoricalFibrations.comp_mem _ _ (SSet.categoricalFibrations.of_isIso _)
    (SSet.categoricalFibrations.comp_mem _ _
      (cocartesianArrows.categoricalFibrations_target hq) hg.1)

variable {s : S _⦋0⦌} {z : A _⦋0⦌} (hz : k.app _ s = z) {x y : O _⦋0⦌} (hy : i.app _ z = y)
  {e : Edge x y}
  (he : lift (SSet.const s) (𝟙 (Δ[1] : SSet.{u})) ≫ H = SSet.yonedaEquiv.symm e.edge)

include he

omit hp hπ hπ' [A.Quasicategory] [O.Quasicategory] [S.Quasicategory] in
private theorem categoricalEquivalences_source
    {F : strictFiber (f ≫ pullback.snd _ _) s ⟶ strictFiber q x}
    (hF : F ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a) : categoricalEquivalences F := by
  obtain ⟨j, rfl, hb, -⟩ := h
  obtain ⟨c, hc, hc'⟩ := cocartesianArrows.fiberSource hq (cocartesianArrows.endpoints he).1
  have hj := HigherToposTheory.isPullback_baseChangeMap hb.symm
    (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  have : F = HigherToposTheory.baseChangeMap hb.symm (SSet.const s) ≫ c := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hF, Category.assoc, hc', hj.w_assoc]
  have hj' : IsIso (HigherToposTheory.baseChangeMap hb.symm
    (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) := hj.isIso_snd_of_isIso
  rw [this]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_of_trivialKanFibrations' hc)

omit hq hp hπ hπ' [A.Quasicategory] [O.Quasicategory] [S.Quasicategory] in
private theorem exists_source : ∃ F : strictFiber (f ≫ pullback.snd _ _) s ⟶ strictFiber q x,
    F ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a := by
  obtain ⟨j, rfl, hb, -⟩ := h
  exact ⟨_, fiberMapOfEq_fst (g := ι₀ ≫ H) (by rw [Category.assoc, Category.assoc,
    cocartesianArrows.arrow_comp, hb, Category.assoc]; rfl)
    (cocartesianArrows.endpoints he).1⟩

include hz hy

omit [A.Quasicategory] [S.Quasicategory] in
/-- The target of an arrow is a pushforward of its source. So for a family `c` of arrows over `s`,
the family `G` of its targets is, up to an equivalence, a pushforward of the family `F` of its
sources. -/
theorem exists_isPushforward : ∃ w : strictFiber p z ⟶ strictFiber q y,
    categoricalEquivalences w ∧ ∀ {B : SSet.{u}} {c : B ⟶ R} {F : B ⟶ strictFiber q x}
      {G : B ⟶ strictFiber p z}, c ≫ f ≫ pullback.snd _ _ = SSet.const s →
      F ≫ pullback.fst _ _ = c ≫ a → G ≫ pullback.fst _ _ = c ≫ f ≫ pullback.fst _ _ →
        IsPushforward q e F (G ≫ w) := by
  subst hz hy
  obtain ⟨j, rfl, hb, t, ht, hts, ht'⟩ := h
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have := quasicategory_strictFiber (p := q) (i.app _ (k.app _ s))
  have := quasicategory_strictFiber (p := p) (k.app _ s)
  obtain ⟨Q, hQ, hQ'⟩ := exists_fiberMap hπ hπ' (k.app _ s)
  obtain ⟨w, hw₁, hw₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse Q).1 hQ
  refine ⟨w, (SSet.categoricalEquivalences_iff_exists_inverse w).2 ⟨Q, hw₂, hw₁⟩,
    fun {B c F G} hs hF hG ↦ ?_⟩
  let F' : B ⟶ strictFiber q (i.app _ (k.app _ s)) :=
    pullback.lift (c ≫ t ≫ pullback.fst _ _) (stdSimplex.isTerminalObj₀.from _)
      (by rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hts,
        reassoc_of% hs, SSet.const_comp, SSet.comp_const]; rfl)
  have hFG : F' ≫ Q = G := hQ' (c ≫ t) _ _ ?_ ?_ ?_
  refine IsPushforward.of_areHomotopic (.of_homotopy hq
    (H := (c ≫ j.hom) ▷ _ ≫ cocartesianArrows.arrow q H) ?_ ?_ ?_ ?_) (.refl _)
    (?_ : AreHomotopic F' _)
  · rw [ι₀_comp_assoc, hF, Category.assoc]
  · rw [ι₁_comp_assoc, pullback.lift_fst, ht, Category.assoc]
  · have hw : (SSet.const s : B ⟶ S) ▷ (Δ[1] : SSet.{u}) =
        snd _ _ ≫ lift (SSet.const s) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [Category.assoc, cocartesianArrows.arrow_comp, ← comp_whiskerRight_assoc, Category.assoc,
      ← hb, hs, hw, Category.assoc, he]
  · intro c
    rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact cocartesianArrows.isCocartesianEdge_arrow _ _ _
  · have := ((HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hw₁).comp_left F'
    rw [← Category.assoc, hFG, Category.comp_id] at this
    exact this.symm
  · rw [Category.assoc, hts, reassoc_of% hs, SSet.const_comp]
  · rw [pullback.lift_fst, Category.assoc]
  · rw [hG, Category.assoc, ht']

omit [A.Quasicategory] [S.Quasicategory] in
/-- Suppose that `T` and the transport along `e` identify the fiber over `x` with a product. Then
the fiber of `R` over `s` is the product of the fiber of `q` over `y'` and of the fiber of `p`. -/
private theorem categoricalEquivalences_lift {y' : O _⦋0⦌} {T : strictFiber q x ⟶ strictFiber q y'}
    (hT : ∀ ⦃T' K'⦄, IsEdgeTransport q e T' K' → categoricalEquivalences (lift T T'))
    {F : strictFiber (f ≫ pullback.snd _ _) s ⟶ strictFiber q x}
    (hF : F ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a)
    {G : strictFiber (f ≫ pullback.snd _ _) s ⟶ strictFiber p z}
    (hG : G ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f ≫ pullback.fst _ _) :
    categoricalEquivalences (lift (F ≫ T) G) := by
  obtain ⟨w, hw, hFw⟩ := h.exists_isPushforward hq hp hπ hπ' hz hy he
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have hQ (x) := quasicategory_strictFiber (p := q) x
  obtain ⟨T', K', hTK'⟩ := exists_isEdgeTransport hq e
  have : (strictFiber q y' ⊗ strictFiber q y).Quasicategory :=
    quasicategory_of_innerFibration (snd _ _)
  refine categoricalEquivalences.of_postcomp _ (_ ◁ w) (hw.whiskerLeft _) ?_
  rw [lift_whiskerLeft]
  refine (categoricalEquivalences_iff_of_areHomotopic ((AreHomotopic.refl (F ≫ T)).lift
    ((hFw (by rw [pullback.condition, SSet.comp_const]) hF hG).areHomotopic_comp hq hTK'))).1 ?_
  rw [← comp_lift]
  exact categoricalEquivalences.comp_mem _ _ (h.categoricalEquivalences_source hq he hF) (hT hTK')

end IsArrowProjection

/-! ### Fiber products -/

private theorem isCocartesianEdge_comp_of_comp_eq {X Y T : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] [S.Quasicategory] [T.Quasicategory] {r : X ⟶ S} {q : Y ⟶ T}
    [InnerFibration r] [InnerFibration q] (F : X ⟶ Y)
    {a d : (Δ[1] : SSet.{u}) ⟶ X} (hs : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ d)
    (h : a ≫ r = d ≫ r) (ha : IsCocartesianEdge r a) (hd : IsCocartesianEdge r d)
    (hF : IsCocartesianEdge q (a ≫ F)) : IsCocartesianEdge q (d ≫ F) := by
  obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.symm.surjective a
  obtain ⟨d, rfl⟩ := SSet.yonedaEquiv.symm.surjective d
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm] at hs
  rw [SSet.yonedaEquiv_symm_comp] at hF ⊢
  let a' : Edge (X.δ 1 d) (X.δ 0 a) := Edge.mk a (SSet.yonedaEquiv.symm.injective hs) rfl
  obtain ⟨k, ⟨hk⟩, ⟨τ⟩, -⟩ := exists_invStruct_of_isCocartesianEdge a' (Edge.mk' d) ha hd
    (SSet.yonedaEquiv.symm.injective (by rwa [SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_comp] at h))
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (k.map F)).2 ⟨hk.map F⟩
  exact (isCocartesianEdge_iff_of_compStruct (τ.map F) hF).1
    (isCocartesianEdge_of_isIso_homMk q (k.map F))

section FiberProduct

variable {L Z : SSet.{u}} [S.Quasicategory] {r : Z ⟶ S} {f : R ⟶ Z} {g : L ⟶ Z}

/-- The fiber product of two coCartesian fibrations over a coCartesian fibration is a coCartesian
fibration if the maps to the base of `r` preserve coCartesian edges and one of them is a categorical
fibration. The two projections of a coCartesian edge of the fiber product are coCartesian. -/
theorem isCocartesianFibration_fiberProduct (hr : IsCocartesianFibration r)
    (hf : IsCocartesianFibration (f ≫ r)) (hg : IsCocartesianFibration (g ≫ r))
    (hf' : SSet.categoricalFibrations f)
    (hfe : ∀ d : (Δ[1] : SSet.{u}) ⟶ R, IsCocartesianEdge (f ≫ r) d → IsCocartesianEdge r (d ≫ f))
    (hge : ∀ d : (Δ[1] : SSet.{u}) ⟶ L, IsCocartesianEdge (g ≫ r) d → IsCocartesianEdge r (d ≫ g)) :
    IsCocartesianFibration (pullback.fst f g ≫ f ≫ r) ∧
      ∀ d : (Δ[1] : SSet.{u}) ⟶ pullback f g, IsCocartesianEdge (pullback.fst f g ≫ f ≫ r) d →
        IsCocartesianEdge (f ≫ r) (d ≫ pullback.fst f g) ∧
          IsCocartesianEdge (g ≫ r) (d ≫ pullback.snd f g) := by
  rw [pullback.condition_assoc]
  obtain ⟨_, -⟩ := (isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hr
  obtain ⟨_, hR⟩ := (isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hf
  obtain ⟨_, hL⟩ := (isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hg
  have := quasicategory_of_innerFibration r
  have := quasicategory_of_innerFibration (f ≫ r)
  have := quasicategory_of_innerFibration (g ≫ r)
  have hf'' : HigherToposTheory.SimplicialMap.IsCategoricalFibration f :=
    (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations f).2 hf'
  have : InnerFibration f :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hf''
  have : InnerFibration (pullback.snd f g) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (.of_hasPullback f g) (mem_innerFibrations f))
  have : InnerFibration (pullback.snd f g ≫ g ≫ r) := (innerFibration_iff _).2
    (innerFibrations.comp_mem _ _ (mem_innerFibrations _) (mem_innerFibrations _))
  have := quasicategory_of_innerFibration (pullback.snd f g ≫ g ≫ r)
  have w : pullback.snd f g ≫ g ≫ r = pullback.fst f g ≫ f ≫ r := by rw [pullback.condition_assoc]
  have key (b : (Δ[1] : SSet.{u}) ⟶ S) (x : (Δ[0] : SSet.{u}) ⟶ pullback f g)
      (hx : x ≫ pullback.snd f g ≫ g ≫ r = stdSimplex.δ 1 ≫ b) :
      ∃ d : (Δ[1] : SSet.{u}) ⟶ pullback f g, stdSimplex.δ 1 ≫ d = x ∧
        d ≫ pullback.snd f g ≫ g ≫ r = b ∧ IsCocartesianEdge (pullback.snd f g ≫ g ≫ r) d ∧
        IsCocartesianEdge (f ≫ r) (d ≫ pullback.fst f g) ∧
          IsCocartesianEdge (g ≫ r) (d ≫ pullback.snd f g) := by
    obtain ⟨c, hc, hcb, hc'⟩ := hR b (x ≫ pullback.fst f g) (by rw [Category.assoc, ← w, hx])
    obtain ⟨a, ha, hab, ha'⟩ := hL b (x ≫ pullback.snd f g) (by rw [Category.assoc, hx])
    obtain ⟨d, hd, hda, hd'⟩ := HigherAlgebra.Module.exists_cocartesian_lift_with_prescribed_image
      hf'' hc' (hfe _ hc') (hge _ ha')
      (by rw [← Category.assoc, ha, ← Category.assoc, hc, Category.assoc, Category.assoc,
        pullback.condition])
      (by rw [Category.assoc, Category.assoc, hab, hcb])
    refine ⟨pullback.lift d a hda, pullback.hom_ext ?_ ?_, ?_, ?_, ?_, ?_⟩
    · rw [Category.assoc, pullback.lift_fst, hd, hc]
    · rw [Category.assoc, pullback.lift_snd, ha]
    · rw [pullback.lift_snd_assoc, hab]
    · refine HigherAlgebra.Operad.isCocartesianEdge_of_isPullback_comp (.of_hasPullback f g) _ ?_ ?_
      · rw [pullback.lift_fst]
        exact (HigherAlgebra.MarkedOver.isCocartesianEdge_comp_iff f r d
          (hda ▸ hge _ ha')).1 hd'
      · rwa [pullback.lift_snd]
    · rwa [pullback.lift_fst]
    · rwa [pullback.lift_snd]
  refine ⟨(isCocartesianFibration_iff_exists_isCocartesianEdge _).2
    ⟨inferInstance, fun b x hx ↦ ?_⟩, fun d hd ↦ ?_⟩
  · obtain ⟨d, h₁, h₂, h₃, -⟩ := key b x hx
    exact ⟨d, h₁, h₂, h₃⟩
  · obtain ⟨a, h₁, h₂, h₃, h₄, h₅⟩ := key (d ≫ _) (stdSimplex.δ 1 ≫ d) (Category.assoc _ _ _)
    exact ⟨isCocartesianEdge_comp_of_comp_eq _ h₁ h₂ h₃ hd h₄,
      isCocartesianEdge_comp_of_comp_eq _ h₁ h₂ h₃ hd h₅⟩

omit [S.Quasicategory] in
/-- Base change along a map preserves fiber products. -/
private theorem isPullback_fiber (s : S _⦋0⦌) :
    IsPullback (HigherToposTheory.baseChangeMap (r := pullback.fst f g) rfl (SSet.const s))
      (HigherToposTheory.baseChangeMap (r := pullback.snd f g) (pullback.condition_assoc r).symm
        (SSet.const s))
      (HigherToposTheory.baseChangeMap (r := f) (q := r) rfl (SSet.const s))
      (HigherToposTheory.baseChangeMap (r := g) (q := r) rfl
        (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := pullback.fst _ _) (v₁₃ := f) ?_ ?_
    (HigherToposTheory.isPullback_baseChangeMap _ _)
  · rw [HigherToposTheory.baseChangeMap_fst, HigherToposTheory.baseChangeMap_fst]
    exact (HigherToposTheory.isPullback_baseChangeMap _ _).paste_horiz (.of_hasPullback f g)
  · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, HigherToposTheory.baseChangeMap_fst,
      HigherToposTheory.baseChangeMap_fst_assoc, pullback.condition]

end FiberProduct

/-- If the fibers of two categorical fibrations `f` and `g` to a base change of `p` are products of
the fiber of `p` with `M` and `N`, then the fiber of their fiber product is a product of all three
factors. -/
private theorem categoricalEquivalences_lift_pullback {L M N : SSet.{u}} [S.Quasicategory]
    [N.Quasicategory] {p : C ⟶ A} {k : S ⟶ A} {f : R ⟶ pullback p k} {g : L ⟶ pullback p k}
    (hp : IsCocartesianFibration p) (hf : SSet.categoricalFibrations f)
    (hg : SSet.categoricalFibrations g) {s : S _⦋0⦌} {z : A _⦋0⦌} (hz : k.app _ s = z)
    {F : strictFiber (f ≫ pullback.snd _ _) s ⟶ strictFiber p z}
    (hF : F ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f ≫ pullback.fst _ _)
    {G : strictFiber (g ≫ pullback.snd _ _) s ⟶ strictFiber p z}
    (hG : G ≫ pullback.fst _ _ = pullback.fst _ _ ≫ g ≫ pullback.fst _ _)
    {m : strictFiber (f ≫ pullback.snd _ _) s ⟶ M} (hm : categoricalEquivalences (lift m F))
    {n : strictFiber (g ≫ pullback.snd _ _) s ⟶ N} (hn : categoricalEquivalences (lift n G))
    {u : strictFiber (pullback.fst f g ≫ f ≫ pullback.snd _ _) s ⟶ _}
    (hu : u ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst f g)
    {v : strictFiber (pullback.fst f g ≫ f ≫ pullback.snd _ _) s ⟶ _}
    (hv : v ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.snd f g) :
    categoricalEquivalences (lift (u ≫ m) (lift (v ≫ n) (u ≫ F))) := by
  subst hz
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have := quasicategory_strictFiber (p := p) (k.app _ s)
  obtain ⟨j, hj⟩ := exists_fiber_iso_of_isPullback (.of_hasPullback p k) (x := s) rfl
  have key {R' : SSet.{u}} {f' : R' ⟶ pullback p k} (hf' : SSet.categoricalFibrations f')
      {F' : strictFiber (f' ≫ pullback.snd _ _) s ⟶ strictFiber p (k.app _ s)}
      (hF' : F' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f' ≫ pullback.fst _ _) :
      F' = HigherToposTheory.baseChangeMap rfl (SSet.const s) ≫ j.hom ∧
        quasicategoryIsofibrations F' := by
    have e : F' = HigherToposTheory.baseChangeMap rfl (SSet.const s) ≫ j.hom := by
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [hF', Category.assoc, hj, HigherToposTheory.baseChangeMap_fst_assoc]
    refine ⟨e, (categoricalFibrations_iff_quasicategoryIsofibrations _).1 ?_⟩
    rw [e]
    exact SSet.categoricalFibrations.comp_mem _ _ (SSet.categoricalFibrations.of_isPullback
      (HigherToposTheory.isPullback_baseChangeMap _ _) hf') (SSet.categoricalFibrations.of_isIso _)
  obtain ⟨eF, hF'⟩ := key hf hF
  obtain ⟨eG, hG'⟩ := key hg hG
  have sq : IsPullback v u G F := by
    have hu' : u = HigherToposTheory.baseChangeMap rfl (SSet.const s) := pullback.hom_ext
      (by rw [hu, HigherToposTheory.baseChangeMap_fst]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hv' : v = HigherToposTheory.baseChangeMap (pullback.condition_assoc _).symm
        (SSet.const s) := pullback.hom_ext
      (by rw [hv, HigherToposTheory.baseChangeMap_fst]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hu', hv', eF, eG]
    exact (isPullback_fiber (f := f) (g := g) (r := pullback.snd _ _) s).flip.of_iso (Iso.refl _)
      (Iso.refl _) (Iso.refl _) j (by simp) (by simp) (by simp) (by simp)
  have : InnerFibration F := ((quasicategoryIsofibrations_iff F).1 hF').1
  have : (strictFiber (f ≫ pullback.snd _ _) s).Quasicategory := quasicategory_of_innerFibration F
  have hN : SSet.categoricalFibrations (fst (strictFiber p (k.app _ s)) N) :=
    SSet.categoricalFibrations.of_isPullback
      (IsPullback.of_is_product' (tensorProductIsBinaryProduct _ N) terminalIsTerminal).flip
      ((quasicategory_iff_categoricalFibrations_terminal_from N).1 inferInstance)
  have hn' : categoricalEquivalences (lift G n) := by
    have := categoricalEquivalences.comp_mem _ _ hn (categoricalEquivalences.of_isIso (β_ _ _).hom)
    rwa [lift_braiding_hom] at this
  have h₁ : categoricalEquivalences (lift u (v ≫ n)) :=
    HigherAlgebra.Quasicategory.categoricalEquivalences_of_isPullback (F := lift G n) hG'
      ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 hN) (lift_fst _ _) hn' sq
      (HigherAlgebra.Operad.FamilyAlgebraFibrations.isPullback_prod_fst F N).flip
      (lift_fst _ _) (by rw [lift_whiskerRight, comp_lift, sq.w])
  convert categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.comp_mem _ _ h₁ (hm.whiskerRight N)) (categoricalEquivalences.of_isIso
      ((α_ _ _ _).hom ≫ _ ◁ (β_ (strictFiber p (k.app _ s)) N).hom)) using 1
  simp

/-- Let `R` and `R'` be arrow projections with the same target `pullback p k`. If transport
identifies the source of an arrow over `s` with its target and one further object, in both cases,
then the fiber of the fiber product of `R` and `R'` is a product of three factors: the two further
objects and the common target `G`. -/
theorem IsArrowProjection.categoricalEquivalences_lift_fiberProduct {R' E' O' : SSet.{u}}
    [A.Quasicategory] [S.Quasicategory] [O.Quasicategory] [O'.Quasicategory] {p : C ⟶ A} {k : S ⟶ A}
    (hp : IsCocartesianFibration p) {s : S _⦋0⦌} {z : A _⦋0⦌} (hz : k.app _ s = z)
    {q : E ⟶ O} (hq : IsCocartesianFibration q) {i : A ⟶ O} {π : pullback q i ⟶ C}
    (hπ : π ≫ p = pullback.snd _ _) (hπ' : trivialKanFibrations π) {H a} {f : R ⟶ pullback p k}
    (h : IsArrowProjection q i π p k H a f) (hH : ι₁ ≫ H = k ≫ i)
    {q' : E' ⟶ O'} (hq' : IsCocartesianFibration q') {i' : A ⟶ O'} {ϖ : pullback q' i' ⟶ C}
    (hϖ : ϖ ≫ p = pullback.snd _ _) (hϖ' : trivialKanFibrations ϖ) {H' a'} {f' : R' ⟶ pullback p k}
    (h' : IsArrowProjection q' i' ϖ p k H' a' f') (hH' : ι₁ ≫ H' = k ≫ i')
    {x y t : O _⦋0⦌} (hy : i.app _ z = y) {e : Edge x y}
    (he : lift (SSet.const s) (𝟙 (Δ[1] : SSet.{u})) ≫ H = SSet.yonedaEquiv.symm e.edge)
    {T : strictFiber q x ⟶ strictFiber q t}
    (hT : ∀ ⦃T' K'⦄, IsEdgeTransport q e T' K' → categoricalEquivalences (lift T T'))
    {x' y' t' : O' _⦋0⦌} (hy' : i'.app _ z = y') {e' : Edge x' y'}
    (he' : lift (SSet.const s) (𝟙 (Δ[1] : SSet.{u})) ≫ H' = SSet.yonedaEquiv.symm e'.edge)
    {U : strictFiber q' x' ⟶ strictFiber q' t'}
    (hU : ∀ ⦃T' K'⦄, IsEdgeTransport q' e' T' K' → categoricalEquivalences (lift U T'))
    {F : strictFiber (pullback.fst f f' ≫ f ≫ pullback.snd _ _) s ⟶ strictFiber q x}
    (hF : F ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ ≫ a)
    {F' : strictFiber (pullback.fst f f' ≫ f ≫ pullback.snd _ _) s ⟶ strictFiber q' x'}
    (hF' : F' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.snd _ _ ≫ a')
    {G : strictFiber (pullback.fst f f' ≫ f ≫ pullback.snd _ _) s ⟶ strictFiber p z}
    (hG : G ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ ≫ f ≫ pullback.fst _ _) :
    categoricalEquivalences (lift (F ≫ T) (lift (F' ≫ U) G)) := by
  have hext {Y S' B : SSet.{u}} {r : Y ⟶ S'} {s'} {l l' : B ⟶ strictFiber r s'}
      (h : l ≫ pullback.fst _ _ = l' ≫ pullback.fst _ _) : l = l' :=
    pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge q').1 hq').1
  have := quasicategory_strictFiber (p := q') t'
  obtain ⟨F₁, hF₁⟩ := h.exists_source he
  obtain ⟨F₂, hF₂⟩ := h'.exists_source he'
  have w {R : SSet.{u}} (f : R ⟶ pullback p k) :
      (f ≫ pullback.fst p k) ≫ p = (f ≫ pullback.snd p k) ≫ k := by
    simp only [Category.assoc, pullback.condition]
  obtain ⟨G₁, hG₁⟩ : ∃ m, m ≫ pullback.fst _ _ = _ := ⟨_, fiberMapOfEq_fst (w f) hz⟩
  obtain ⟨G₂, hG₂⟩ : ∃ m, m ≫ pullback.fst _ _ = _ := ⟨_, fiberMapOfEq_fst (w f') hz⟩
  obtain ⟨u, hu⟩ : ∃ m, m ≫ pullback.fst _ _ = _ := ⟨_, baseChangeMap_fst
    (r := pullback.fst f f') (q := f ≫ pullback.snd p k) rfl (SSet.const s)⟩
  obtain ⟨v, hv⟩ : ∃ m, m ≫ pullback.fst _ _ = _ := ⟨_, baseChangeMap_fst
    (r := pullback.snd f f') (q := f' ≫ pullback.snd p k) (p := pullback.fst f f' ≫ f ≫ _)
    (pullback.condition_assoc _).symm (SSet.const s)⟩
  have e₁ : F = u ≫ F₁ := hext (by rw [hF, Category.assoc, hF₁, reassoc_of% hu])
  have e₂ : F' = v ≫ F₂ := hext (by rw [hF', Category.assoc, hF₂, reassoc_of% hv])
  have e₃ : G = u ≫ G₁ := hext (by rw [hG, Category.assoc, hG₁, reassoc_of% hu])
  rw [e₁, e₂, e₃, Category.assoc, Category.assoc]
  exact categoricalEquivalences_lift_pullback hp (h.categoricalFibrations hq hπ hπ' hH)
    (h'.categoricalFibrations hq' hϖ hϖ' hH') hz hG₁ hG₂
    (h.categoricalEquivalences_lift hq hp hπ hπ' hz hy he hT hF₁ hG₁)
    (h'.categoricalEquivalences_lift hq' hp hϖ hϖ' hz hy' he' hU hF₂ hG₂) hu hv

end HigherAlgebra.Fibrations
