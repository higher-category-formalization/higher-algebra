module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherAlgebra.Quasicategory.FunctorSubcategories
import HigherAlgebra.Quasicategory.MapsOverHomotopy

/-!
# Restriction of maps to the two parts of a pushout

Let `K` be the pushout of `T` and `B` along `A`, and let `K ⟶ M` be a map. If restriction to `K` is
a trivial Kan fibration on a class of maps from `M` to `X` over `S`, then restriction to `T` and `B`
is a trivial Kan fibration to the corresponding pullback. We may also impose a further condition on
the restrictions to `T`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalClosed Opposite SSet
open HigherToposTheory (isPullback_sectionSpaceRestrictTo_of_isPushout overMappingSpace
  sectionSpaceRestrictTo trivialKanFibrations)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A B T K M S X : SSet.{u}}

/-- Let `K` be the pushout of `T` and `B` along `A`, let `k : K ⟶ M` be a map over `S`, and let `P'`
be the class of the maps in `P` whose restriction to `T` is in `P₀`. If restriction to `K` is a
trivial Kan fibration on the maps in `P`, then restriction to `B` and `T` is a trivial Kan fibration
from the maps in `P'` to the pairs of a map on `B` and a map on `T` in `P₀` that agree on `A`. -/
theorem exists_trivialKanFibrations_pushout {a : A ⟶ T} {i : A ⟶ B} {j : T ⟶ K} {b : B ⟶ K}
    (h : IsPushout a i j b) {p : X ⟶ S} {m : M ⟶ S} (k : K ⟶ M) {t : T ⟶ M} (ht : j ≫ k = t)
    {l : B ⟶ M} (hl : b ≫ k = l) {P P' : (M ⟶ X) → Prop} {P₀ : (T ⟶ X) → Prop}
    (hP : ∀ F, F ≫ p = m → (P' F ↔ P F ∧ P₀ (t ≫ F)))
    {R : (mapsOverSubcomplex m p P : SSet.{u}) ⟶ overMappingSpace (Over.mk (k ≫ m)) (Over.mk p)}
    (hR : R ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint _) =
      mapsOverInclusion m p P ≫ (pre k).app X) (hR' : trivialKanFibrations R)
    {gT : T ⟶ S} (hT : t ≫ m = gT) {gB : B ⟶ S} (hB : l ≫ m = gB) {gA : A ⟶ S} (ha : a ≫ gT = gA)
    (hi : i ≫ gB = gA) :
    ∃ θ : (mapsOverSubcomplex m p P' : SSet.{u}) ⟶ pullback (sectionSpaceRestrictTo p i hi)
        ((mapsOverSubcomplex gT p P₀).ι ≫ sectionSpaceRestrictTo p a ha),
      θ ≫ pullback.fst _ _ ≫ pullback.fst _ _ = mapsOverInclusion m p P' ≫ (pre l).app X ∧
      θ ≫ pullback.snd _ _ ≫ mapsOverInclusion gT p P₀ =
        mapsOverInclusion m p P' ≫ (pre t).app X ∧ trivialKanFibrations θ := by
  let θB := (mapsOverSubcomplex m p P').ι ≫ sectionSpaceRestrictTo p l hB
  have hmap {Y : SSet.{u}} {gY : Y ⟶ S} (y : Y ⟶ M) (hy : y ≫ m = gY) (Q : (M ⟶ X) → Prop) :
      ((mapsOverSubcomplex m p Q).ι ≫ sectionSpaceRestrictTo p y hy) ≫
        pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint gY) =
          mapsOverInclusion m p Q ≫ (pre y).app X := by
    rw [Category.assoc, HigherToposTheory.sectionSpaceRestrictTo_fst]
    exact (Category.assoc _ _ _).symm
  have hv {V : SSet.{u}} {Q : (M ⟶ X) → Prop} (g : V ⟶ (mapsOverSubcomplex m p Q : SSet.{u}))
      (x : V _⦋0⦌) : ((functionSpaceVertexEquiv M X).symm
        ((g ≫ mapsOverInclusion m p Q).app (op ⦋0⦌) x)) ≫ p = m := by
    refine (congrArg (· ≫ p)
      (functionSpaceVertexEquiv_symm_mapsOverInclusion (g.app _ x))).trans ?_
    exact Over.w (HigherToposTheory.overMappingSpaceVertexEquiv (Over.mk m) (Over.mk p) _)
  have hover {V : SSet.{u}} {Q : (M ⟶ X) → Prop} (g : V ⟶ (mapsOverSubcomplex m p Q : SSet.{u})) :
      (g ≫ mapsOverInclusion m p Q) ≫ (ihom M).map p =
        stdSimplex.isTerminalObj₀.from _ ≫ functionSpaceDiagramPoint m := by
    rw [Category.assoc, mapsOverInclusion_comp_map, ← Category.assoc]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨c, hc⟩ := exists_comp_mapsOverInclusion (a := m) (p := p) (Q := P)
    (mapsOverInclusion m p P') (mapsOverInclusion_comp_map _ _ _) fun x ↦
      ((hP _ (hv (𝟙 _) x)).1 (prop_of_mapsOverSubcomplex x)).1
  obtain ⟨θT, hθT⟩ := exists_comp_mapsOverInclusion (a := gT) (p := p) (Q := P₀)
    (mapsOverInclusion m p P' ≫ (pre t).app X) (by
      rw [← hmap t hT, Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)) fun x ↦ by
      have := ((hP _ (hv (𝟙 _) x)).1 (prop_of_mapsOverSubcomplex x)).2
      rw [← functionSpaceVertexEquiv_symm_pre] at this
      exact this
  have hθB : θB ≫ pullback.fst _ _ = mapsOverInclusion m p P' ≫ (pre l).app X := hmap l hB P'
  have hjm : j ≫ k ≫ m = gT := by rw [← Category.assoc, ht, hT]
  have hbm : b ≫ k ≫ m = gB := by rw [← Category.assoc, hl, hB]
  have hpre {U V : SSet.{u}} (x : U ⟶ V) (y : V ⟶ M) :
      (pre y).app X ≫ (pre x).app X = (pre (x ≫ y)).app X :=
    (congrArg (fun z ↦ z.app X) (pre_map x y)).symm
  have hRj : R ≫ sectionSpaceRestrictTo p j hjm = (mapsOverSubcomplex m p P).ι ≫
      sectionSpaceRestrictTo p t hT := by
    refine overMappingSpace_hom_ext ?_
    rw [hmap, Category.assoc, HigherToposTheory.sectionSpaceRestrictTo_fst, reassoc_of% hR, hpre,
      ht]
  have hRb : R ≫ sectionSpaceRestrictTo p b hbm = (mapsOverSubcomplex m p P).ι ≫
      sectionSpaceRestrictTo p l hB := by
    refine overMappingSpace_hom_ext ?_
    rw [hmap, Category.assoc, HigherToposTheory.sectionSpaceRestrictTo_fst, reassoc_of% hR, hpre,
      hl]
  let θ : (mapsOverSubcomplex m p P' : SSet.{u}) ⟶ pullback (sectionSpaceRestrictTo p i hi)
      ((mapsOverSubcomplex gT p P₀).ι ≫ sectionSpaceRestrictTo p a ha) := pullback.lift θB θT (by
    refine overMappingSpace_hom_ext ?_
    rw [Category.assoc, HigherToposTheory.sectionSpaceRestrictTo_fst, reassoc_of% hθB,
      Category.assoc, Category.assoc, HigherToposTheory.sectionSpaceRestrictTo_fst]
    refine Eq.trans ?_ (congrArg (· ≫ (pre a).app X) hθT).symm
    rw [Category.assoc, hpre, hpre, ← hl, ← ht, ← Category.assoc, ← Category.assoc, h.w])
  have hθ₁ : θ ≫ pullback.fst _ _ = θB := pullback.lift_fst _ _ _
  have hθ₂ : θ ≫ pullback.snd _ _ = θT := pullback.lift_snd _ _ _
  refine ⟨θ, by rw [reassoc_of% hθ₁, hθB], by rw [reassoc_of% hθ₂, hθT], ?_⟩
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hR' ⊢
  intro U V e he
  have := hR' e he
  refine ⟨fun {x y} sq ↦ ?_⟩
  have PB := isPullback_sectionSpaceRestrictTo_of_isPushout h p hjm hbm ha hi
  let z := PB.lift (y ≫ pullback.snd _ _ ≫ (mapsOverSubcomplex gT p P₀).ι) (y ≫ pullback.fst _ _)
    (by rw [Category.assoc, Category.assoc, ← pullback.condition, Category.assoc])
  have hcB : c ≫ (mapsOverSubcomplex m p P).ι ≫ sectionSpaceRestrictTo p l hB = θB := by
    refine overMappingSpace_hom_ext ?_
    rw [hθB, Category.assoc, hmap, reassoc_of% hc]
  have hcT : c ≫ (mapsOverSubcomplex m p P).ι ≫ sectionSpaceRestrictTo p t hT =
      θT ≫ (mapsOverSubcomplex gT p P₀).ι := by
    refine overMappingSpace_hom_ext ?_
    rw [Category.assoc, hmap, reassoc_of% hc, ← hθT]
    exact (Category.assoc _ _ _).symm
  have sq' : CommSq (x ≫ c) e R z := ⟨by
    apply PB.hom_ext
    · rw [Category.assoc, Category.assoc, hRj, hcT, Category.assoc, PB.lift_fst, ← hθ₂]
      simp only [← Category.assoc, sq.w]
    · rw [Category.assoc, Category.assoc, hRb, hcB, Category.assoc, PB.lift_snd, ← hθ₁]
      simp only [← Category.assoc, sq.w]⟩
  obtain ⟨⟨u, hu₁, hu₂⟩⟩ := (hR' e he).sq_hasLift sq'
  -- the lift lies in `P'` because its restriction to `T` is given by `y`
  have huT : (u ≫ mapsOverInclusion m p P) ≫ (pre t).app X =
      (y ≫ pullback.snd _ _) ≫ mapsOverInclusion gT p P₀ := by
    have h₁ := congrArg (· ≫ pullback.fst _ _) ((congrArg (u ≫ ·) hRj).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu₂).trans (PB.lift_fst _ _ _))))
    rw [Category.assoc, hmap, ← Category.assoc] at h₁
    rw [h₁, Category.assoc, Category.assoc, Category.assoc]
    rfl
  obtain ⟨u', hu'⟩ := exists_comp_mapsOverInclusion (a := m) (p := p) (Q := P')
    (u ≫ mapsOverInclusion m p P) (hover u) fun x ↦ by
      refine (hP _ (hv u x)).2 ⟨prop_of_mapsOverSubcomplex (u.app _ x), ?_⟩
      rw [← functionSpaceVertexEquiv_symm_pre]
      have h₁ := ConcreteCategory.congr_hom (congr_app huT (op ⦋0⦌)) x
      exact (congrArg (fun F ↦ P₀ ((functionSpaceVertexEquiv T X).symm F)) h₁).mpr
        (prop_of_mapsOverSubcomplex ((y ≫ pullback.snd _ _).app _ x))
  refine ⟨⟨⟨u', ?_, pullback.hom_ext ?_ ?_⟩⟩⟩
  · rw [← cancel_mono (mapsOverInclusion m p P'), Category.assoc, hu', reassoc_of% hu₁, hc]
  · refine overMappingSpace_hom_ext ?_
    have h₁ := congrArg (· ≫ pullback.fst _ _) ((congrArg (u ≫ ·) hRb).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu₂).trans (PB.lift_snd _ _ _))))
    rw [Category.assoc, hmap, ← Category.assoc] at h₁
    rw [Category.assoc u', hθ₁, Category.assoc, hθB, reassoc_of% hu', ← h₁, Category.assoc]
  · rw [← cancel_mono (mapsOverInclusion gT p P₀), Category.assoc u', hθ₂, Category.assoc, hθT,
      reassoc_of% hu', ← huT, Category.assoc]

end HigherAlgebra.Quasicategory
