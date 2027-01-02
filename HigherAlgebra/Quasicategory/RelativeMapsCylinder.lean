module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.Isofibrations
import HigherAlgebra.Quasicategory.CartesianCylinder
import HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Relative maps out of a Cartesian fibration over the interval

Let `r : O ⟶ B` be a categorical fibration. For a simplicial set `V` over `B` and maps
`i₀ : F ⟶ V` and `i₁ : Z ⟶ V` consider the simplicial set of maps from `V` to `O` over `B` with
prescribed restrictions to `F` and `Z`. We describe it by its universal family of maps, see
`IsRelativeMaps`.

Suppose that `V ⟶ Δ[1]` is a Cartesian fibration with fibers `F` and `Z` over the two vertices, and
let `c : Z × Δ[1] ⟶ V` be a family of Cartesian edges that ends with the inclusion of `Z`. Then
restriction along `c` is an equivalence from the simplicial set of maps on `V` to the simplicial set
of maps on `Z × Δ[1]`, both with prescribed values over the vertices
(`IsRelativeMaps.categoricalEquivalences_cylinder`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCartesianEdge IsCartesianFibration)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {V P F Z O B C C' : SSet.{u}}

/-- The map `u : V × C ⟶ O` exhibits `C` as the simplicial set of maps from `V` to `O` over `B` that
restrict to `t₀` along `i₀` and to `t₁` along `i₁`. -/
structure IsRelativeMaps (i₀ : F ⟶ V) (i₁ : Z ⟶ V) (b : V ⟶ B) (r : O ⟶ B) (t₀ : F ⟶ O)
    (t₁ : Z ⟶ O) (u : V ⊗ C ⟶ O) : Prop where
  /-- The maps of the family are maps over `B`. -/
  over : u ≫ r = fst _ _ ≫ b
  /-- The restriction along `i₀` is constant. -/
  left : i₀ ▷ C ≫ u = fst _ _ ≫ t₀
  /-- The restriction along `i₁` is constant. -/
  right : i₁ ▷ C ≫ u = fst _ _ ≫ t₁
  /-- Every family of such maps is obtained from `u` in a unique way. -/
  existsUnique {S : SSet.{u}} (f : V ⊗ S ⟶ O) (h : f ≫ r = fst _ _ ≫ b)
    (h₀ : i₀ ▷ S ≫ f = fst _ _ ≫ t₀) (h₁ : i₁ ▷ S ≫ f = fst _ _ ≫ t₁) :
    ∃! k : S ⟶ C, V ◁ k ≫ u = f

private theorem curry_fst_comp {A X S : SSet.{u}} (t : A ⟶ X) :
    curry (fst A S ≫ t) = stdSimplex.isTerminalObj₀.from S ≫ functionSpaceDiagramPoint t := by
  rw [← LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint, curry_uncurry]
  exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Maps out of a product with a coproduct are determined by their restrictions. -/
private theorem coprod_whisker_hom_ext {S X : SSet.{u}} {f g : (F ⨿ Z) ⊗ S ⟶ X}
    (h₀ : coprod.inl ▷ S ≫ f = coprod.inl ▷ S ≫ g)
    (h₁ : coprod.inr ▷ S ≫ f = coprod.inr ▷ S ≫ g) : f = g := by
  have h (k : (F ⨿ Z) ⊗ S ⟶ X) {A : SSet.{u}} (i : A ⟶ F ⨿ Z) :
      i ≫ curry ((β_ _ _).hom ≫ k) = curry ((β_ _ _).hom ≫ i ▷ S ≫ k) := by
    rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc]
  have h' : curry ((β_ S (F ⨿ Z)).hom ≫ f) = curry ((β_ S (F ⨿ Z)).hom ≫ g) :=
    coprod.hom_ext (by rw [h, h, h₀]) (by rw [h, h, h₁])
  exact (cancel_epi _).1 (curry_injective h')

/-- The two conditions on the restrictions, as one condition on a coproduct. -/
private theorem coprod_restrict_iff {S : SSet.{u}} {i₀ : F ⟶ V} {i₁ : Z ⟶ V} {t₀ : F ⟶ O}
    {t₁ : Z ⟶ O} (f : V ⊗ S ⟶ O) :
    coprod.desc i₀ i₁ ▷ S ≫ f = fst _ _ ≫ coprod.desc t₀ t₁ ↔
      i₀ ▷ S ≫ f = fst _ _ ≫ t₀ ∧ i₁ ▷ S ≫ f = fst _ _ ≫ t₁ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ coprod_whisker_hom_ext ?_ ?_⟩
  · have := congrArg (coprod.inl ▷ S ≫ ·) h
    simpa only [← comp_whiskerRight_assoc, coprod.inl_desc, whiskerRight_fst_assoc] using this
  · have := congrArg (coprod.inr ▷ S ≫ ·) h
    simpa only [← comp_whiskerRight_assoc, coprod.inr_desc, whiskerRight_fst_assoc] using this
  · simpa only [← comp_whiskerRight_assoc, coprod.inl_desc, whiskerRight_fst_assoc] using h.1
  · simpa only [← comp_whiskerRight_assoc, coprod.inr_desc, whiskerRight_fst_assoc] using h.2

/-- A family of relative maps as a pullback of function complexes. -/
private theorem isPullback_curry {i₀ : F ⟶ V} {i₁ : Z ⟶ V} {b : V ⟶ B} {r : O ⟶ B}
    {t₀ : F ⟶ O} {t₁ : Z ⟶ O} {u : V ⊗ C ⟶ O} (h : IsRelativeMaps i₀ i₁ b r t₀ t₁ u)
    (sq : internalHom.PullbackObjObj (coprod.desc i₀ i₁) r) {p : Δ[0] ⟶ sq.pt}
    (h₁ : p ≫ sq.fst = functionSpaceDiagramPoint (coprod.desc t₀ t₁))
    (h₂ : p ≫ sq.snd = functionSpaceDiagramPoint b) :
    IsPullback (stdSimplex.isTerminalObj₀.from C) (curry u) p sq.π := by
  have key {S : SSet.{u}} (f : V ⊗ S ⟶ O) :
      stdSimplex.isTerminalObj₀.from S ≫ p = curry f ≫ sq.π ↔
        f ≫ r = fst _ _ ≫ b ∧ i₀ ▷ S ≫ f = fst _ _ ≫ t₀ ∧ i₁ ▷ S ≫ f = fst _ _ ≫ t₁ := by
    rw [← coprod_restrict_iff, ← (curry_injective).eq_iff (a := f ≫ r),
      ← (curry_injective).eq_iff (a := _ ▷ _ ≫ f), curry_fst_comp, curry_fst_comp, ← h₁, ← h₂,
      curry_natural_right, ← curry_pre_app]
    have e₁ : (curry f ≫ sq.π) ≫ sq.fst = curry f ≫ (pre (coprod.desc i₀ i₁)).app O :=
      (Category.assoc _ _ _).trans (congrArg (curry f ≫ ·) sq.π_fst)
    have e₂ : (curry f ≫ sq.π) ≫ sq.snd = curry f ≫ (ihom V).map r :=
      (Category.assoc _ _ _).trans (congrArg (curry f ≫ ·) sq.π_snd)
    rw [← e₁, ← e₂]
    refine ⟨fun H ↦ by rw [← H]; exact ⟨(Category.assoc _ _ _), (Category.assoc _ _ _)⟩,
      fun H ↦ sq.isPullback.hom_ext ?_ ?_⟩
    · exact (Category.assoc _ _ _).trans H.2.symm
    · exact (Category.assoc _ _ _).trans H.1.symm
  have ex (s : PullbackCone p sq.π) : ∃! k : s.pt ⟶ C, V ◁ k ≫ u = uncurry s.snd := by
    obtain ⟨a₁, a₂, a₃⟩ := (key (uncurry s.snd)).1
      ((congrArg (· ≫ p) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
        (s.condition.trans (congrArg (· ≫ sq.π) (curry_uncurry s.snd).symm)))
    exact h.existsUnique _ a₁ a₂ a₃
  have hk {S : SSet.{u}} (k : S ⟶ C) (f : S ⟶ (ihom V).obj O) :
      k ≫ curry u = f ↔ V ◁ k ≫ u = uncurry f := by
    rw [← curry_natural_left, curry_eq_iff]
  exact ⟨⟨(key u).2 ⟨h.over, h.left, h.right⟩⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ (ex s).choose) (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun s ↦ (hk _ _).2 (ex s).choose_spec.1)
    fun s m _ hm ↦ (ex s).choose_spec.2 m ((hk _ _).1 hm)⟩⟩

/-- Restriction along a categorical equivalence `q : P ⟶ V` that is compatible with the maps from
`F` and `Z` is an equivalence on relative maps. -/
private theorem categoricalEquivalences_precomp [O.Quasicategory] [B.Quasicategory] {i₀ : F ⟶ V}
    {i₁ : Z ⟶ V} {b : V ⟶ B} {r : O ⟶ B} {t₀ : F ⟶ O} {t₁ : Z ⟶ O} {u : V ⊗ C ⟶ O}
    (h : IsRelativeMaps i₀ i₁ b r t₀ t₁ u) (hr : quasicategoryIsofibrations r) {q : P ⟶ V}
    (hq : categoricalEquivalences q) {j₀ : F ⟶ P} {j₁ : Z ⟶ P} (e₀ : j₀ ≫ q = i₀)
    (e₁ : j₁ ≫ q = i₁) [Mono (coprod.desc i₀ i₁)] (ht₀ : t₀ ≫ r = i₀ ≫ b) (ht₁ : t₁ ≫ r = i₁ ≫ b)
    {u' : P ⊗ C' ⟶ O}
    (h' : IsRelativeMaps j₀ j₁ (q ≫ b) r t₀ t₁ u') {m : C ⟶ C'}
    (hm : q ▷ C ≫ u = P ◁ m ≫ u') : categoricalEquivalences m := by
  have hj : coprod.desc j₀ j₁ ≫ q = coprod.desc i₀ i₁ := by
    rw [coprod.desc_comp, e₀, e₁]
  have : Mono (coprod.desc j₀ j₁) := by
    have : Mono (coprod.desc j₀ j₁ ≫ q) := by rw [hj]; infer_instance
    exact mono_of_mono _ q
  have : InnerFibration r := ((quasicategoryIsofibrations_iff r).1 hr).1
  let sq := Functor.PullbackObjObj.ofHasPullback internalHom (coprod.desc i₀ i₁) r
  let sq' := Functor.PullbackObjObj.ofHasPullback internalHom (coprod.desc j₀ j₁) r
  have (A : SSet.{u}) : ((internalHom.obj (op A)).obj B).Quasicategory :=
    inferInstanceAs ((ihom A).obj B).Quasicategory
  have (A : SSet.{u}) : ((internalHom.obj (op A)).obj O).Quasicategory :=
    inferInstanceAs ((ihom A).obj O).Quasicategory
  have : InnerFibration sq.snd :=
    ⟨innerFibrations.of_isPullback sq.isPullback (mem_innerFibrations ((ihom (F ⨿ Z)).map r))⟩
  have : InnerFibration sq'.snd :=
    ⟨innerFibrations.of_isPullback sq'.isPullback (mem_innerFibrations ((ihom (F ⨿ Z)).map r))⟩
  have : sq.pt.Quasicategory := quasicategory_of_innerFibration sq.snd
  have : sq'.pt.Quasicategory := quasicategory_of_innerFibration sq'.snd
  have hB := (categoricalEquivalences_iff_pre q).1 hq B
  have hO := (categoricalEquivalences_iff_pre q).1 hq O
  have hpre (X : SSet.{u}) :
      (pre q).app X ≫ (pre (coprod.desc j₀ j₁)).app X = (pre (coprod.desc i₀ i₁)).app X := by
    rw [← NatTrans.comp_app, ← pre_map, hj]
  have hpt {A A' X : SSet.{u}} (i : A ⟶ A') (g : A' ⟶ X) :
      functionSpaceDiagramPoint g ≫ (pre i).app X = functionSpaceDiagramPoint (i ≫ g) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, functionSpaceVertexEquiv_pre,
      Equiv.apply_symm_apply]
  have hj' : coprod.desc t₀ t₁ ≫ r = coprod.desc i₀ i₁ ≫ b := by
    rw [coprod.desc_comp, coprod.desc_comp, ht₀, ht₁]
  let x : sq.pt ⟶ sq'.pt := sq'.isPullback.lift sq.fst (sq.snd ≫ (pre q).app B)
    (sq.isPullback.w.trans ((congrArg (sq.snd ≫ ·) (hpre B).symm).trans
      (Category.assoc _ _ _).symm))
  have hx₁ : x ≫ sq'.fst = sq.fst := sq'.isPullback.lift_fst _ _ _
  have hx₂ : x ≫ sq'.snd = sq.snd ≫ (pre q).app B := sq'.isPullback.lift_snd _ _ _
  have hx : categoricalEquivalences x :=
    HigherToposTheory.categoricalEquivalences_of_pullbackMap sq.isPullback sq'.isPullback
      (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono _ B)
      (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono _ B)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (hpre B).symm)
      (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _) hB
      (hx₁.trans (Category.comp_id _).symm) hx₂
  let p : Δ[0] ⟶ sq.pt := sq.isPullback.lift (functionSpaceDiagramPoint (coprod.desc t₀ t₁))
    (functionSpaceDiagramPoint b) ((functionSpaceDiagramPoint_comp_map _ _).trans
      ((congrArg functionSpaceDiagramPoint hj').trans (hpt _ _).symm))
  have hp₁ : p ≫ sq.fst = functionSpaceDiagramPoint (coprod.desc t₀ t₁) :=
    sq.isPullback.lift_fst _ _ _
  have hp₂ : p ≫ sq.snd = functionSpaceDiagramPoint b := sq.isPullback.lift_snd _ _ _
  have H := isPullback_curry h sq hp₁ hp₂
  have H' := isPullback_curry h' sq' (p := p ≫ x)
    (by rw [Category.assoc, hx₁, hp₁])
    ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) hx₂).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pre q).app B) hp₂).trans (hpt _ _)))))
  have : (Δ[0] : SSet.{u}).Quasicategory := HigherToposTheory.quasicategory_stdSimplex 0
  refine HigherToposTheory.categoricalEquivalences_of_pullbackMap H H'
    (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_leibnizCotensor hr sq)
    (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_leibnizCotensor hr sq')
    (r := 𝟙 _) (p := x) (q := (pre q).app O) (Category.id_comp _).symm
    (sq'.isPullback.hom_ext ?_ ?_) (categoricalEquivalences.id_mem _) hx hO
    (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (sq.π ≫ ·) hx₁).trans (sq.π_fst.trans ?_))
    exact (hpre O).symm.trans ((congrArg ((pre q).app O ≫ ·) sq'.π_fst).symm.trans
      (Category.assoc _ _ _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (sq.π ≫ ·) hx₂).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pre q).app B) sq.π_snd).trans ?_)))
    exact ((pre q).naturality r).trans ((congrArg ((pre q).app O ≫ ·) sq'.π_snd).symm.trans
      (Category.assoc _ _ _).symm)
  · rw [← curry_natural_left, curry_pre_app, hm]

/-- The inclusions of the fibers over the two vertices of `Δ[1]` are jointly injective. -/
private theorem mono_coprodDesc_fibers {p : V ⟶ Δ[1]} {i₀ : F ⟶ V} {t₀ : F ⟶ Δ[0]} {i₁ : Z ⟶ V}
    {t₁ : Z ⟶ Δ[0]} (sq₀ : IsPullback i₀ t₀ p (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
    (sq₁ : IsPullback i₁ t₁ p (SSet.const (stdSimplex.obj₀Equiv.symm 1))) :
    Mono (coprod.desc i₀ i₁) := by
  have (v : (Δ[0] : SSet.{u}) ⟶ Δ[1]) : Mono v := stdSimplex.isTerminalObj₀.mono_from _
  have : Mono i₀ := (MorphismProperty.monomorphisms _).of_isPullback sq₀.flip (.infer_property _)
  have : Mono i₁ := (MorphismProperty.monomorphisms _).of_isPullback sq₁.flip (.infer_property _)
  have : Mono (coprod.map i₀ i₁) := MorphismProperty.colimMap (W := .monomorphisms _) _ (by
    rintro ⟨⟨⟩⟩
    exacts [‹Mono i₀›, ‹Mono i₁›])
  have := HigherToposTheory.mono_coprod_desc_const_endpoints V (Δ[1] : SSet.{u})
    (stdSimplex.obj₀Equiv.symm.injective.ne (zero_ne_one' (Fin 2)))
  have h : coprod.desc i₀ i₁ ≫ lift (𝟙 V) p = coprod.map i₀ i₁ ≫
      coprod.desc (lift (𝟙 V) (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
        (lift (𝟙 V) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) := by
    refine coprod.hom_ext ?_ ?_
    · simp [comp_lift, sq₀.w, SSet.comp_const]
    · simp [comp_lift, sq₁.w, SSet.comp_const]
  exact mono_of_mono_fac h

/-- Let `V ⟶ Δ[1]` be a Cartesian fibration with fibers `F` and `Z`, and let `c : Z × Δ[1] ⟶ V` be a
family of Cartesian edges that ends with the inclusion of `Z`. Restriction along `c` is an
equivalence on the maps to `O` over `B` with prescribed values over the two vertices of `Δ[1]`. -/
theorem IsRelativeMaps.categoricalEquivalences_cylinder [O.Quasicategory] [B.Quasicategory]
    {p : V ⟶ Δ[1]} (hp : IsCartesianFibration p) {c : Z ⊗ Δ[1] ⟶ V} (hc : c ≫ p = snd _ _)
    (hcart : ∀ z : Z _⦋0⦌, IsCartesianEdge p (lift (SSet.const z) (𝟙 _) ≫ c))
    {i : F ⟶ V} {s : F ⟶ Δ[0]} (sq : IsPullback i s p (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
    {s' : Z ⟶ Δ[0]} (sq' : IsPullback (lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ c) s'
      p (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
    {g : Z ⟶ F} (hg : g ≫ i = lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ c)
    {b : V ⟶ B} {r : O ⟶ B} (hr : quasicategoryIsofibrations r) {t₀ : F ⟶ O} {t₁ : Z ⟶ O}
    (ht₀ : t₀ ≫ r = i ≫ b)
    (ht₁ : t₁ ≫ r = (lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ c) ≫ b)
    {u : V ⊗ C ⟶ O} (h : IsRelativeMaps i
      (lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ c) b r t₀ t₁ u)
    {u' : (Z ⊗ Δ[1]) ⊗ C' ⟶ O}
    (h' : IsRelativeMaps (lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
      (lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) (c ≫ b) r (g ≫ t₀) t₁ u')
    {m : C ⟶ C'} (hm : c ▷ C ≫ u = (Z ⊗ Δ[1]) ◁ m ≫ u') : categoricalEquivalences m := by
  obtain ⟨P, a, d, q, po, ha, hd, hq⟩ := exists_cylinderPushout hp hc hcart sq sq' hg
  have := mono_coprodDesc_fibers sq sq'
  have po' (S : SSet.{u}) := po.map (tensorRight S)
  let w : P ⊗ C' ⟶ O := (po' C').desc (fst _ _ ≫ t₀) u' (by
    refine Eq.trans ?_ h'.left.symm
    exact whiskerRight_fst_assoc _ _ _)
  have hw₀ : a ▷ C' ≫ w = fst _ _ ≫ t₀ := (po' C').inl_desc _ _ _
  have hw₁ : d ▷ C' ≫ w = u' := (po' C').inr_desc _ _ _
  refine categoricalEquivalences_precomp h hr hq ha
    (j₁ := lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ d)
    (by rw [Category.assoc, hd]) ht₀ ht₁ (u' := w) ⟨?_, hw₀, ?_, fun {S} f k₁ k₂ k₃ ↦ ?_⟩
    ((po' C).hom_ext ?_ ?_)
  · refine (po' C').hom_ext ?_ ?_
    · change a ▷ C' ≫ w ≫ r = a ▷ C' ≫ fst _ _ ≫ q ≫ b
      rw [reassoc_of% hw₀, whiskerRight_fst_assoc, reassoc_of% ha, ht₀]
    · change d ▷ C' ≫ w ≫ r = d ▷ C' ≫ fst _ _ ≫ q ≫ b
      rw [reassoc_of% hw₁, whiskerRight_fst_assoc, reassoc_of% hd, h'.over]
  · rw [comp_whiskerRight, Category.assoc, hw₁, h'.right]
  · obtain ⟨k, hk, hk'⟩ := h'.existsUnique (d ▷ S ≫ f)
      (by rw [Category.assoc, k₁, whiskerRight_fst_assoc, reassoc_of% hd])
      (by rw [← comp_whiskerRight_assoc, ← po.w, comp_whiskerRight_assoc, k₂,
        whiskerRight_fst_assoc])
      (by rw [← comp_whiskerRight_assoc, k₃])
    have ext (l : S ⟶ C') : P ◁ l ≫ w = f ↔ (Z ⊗ Δ[1]) ◁ l ≫ u' = d ▷ S ≫ f := by
      rw [← hw₁, whisker_exchange_assoc]
      refine ⟨fun H ↦ by rw [H], fun H ↦ (po' S).hom_ext ?_ H⟩
      change a ▷ S ≫ P ◁ l ≫ w = a ▷ S ≫ f
      rw [← whisker_exchange_assoc, hw₀, whiskerLeft_fst_assoc, k₂]
    exact ⟨k, (ext k).2 hk, fun l hl ↦ hk' l ((ext l).1 hl)⟩
  · change a ▷ C ≫ q ▷ C ≫ u = a ▷ C ≫ P ◁ m ≫ w
    rw [← comp_whiskerRight_assoc, ha, h.left, ← whisker_exchange_assoc, hw₀,
      whiskerLeft_fst_assoc]
  · change d ▷ C ≫ q ▷ C ≫ u = d ▷ C ≫ P ◁ m ≫ w
    rw [← comp_whiskerRight_assoc, hd, hm, ← whisker_exchange_assoc, hw₁]

end HigherAlgebra.Quasicategory
