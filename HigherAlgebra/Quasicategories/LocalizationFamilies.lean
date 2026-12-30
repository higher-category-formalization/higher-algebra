module

public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherToposTheory.Chapter5.ReflectorUnitEdges
import HigherToposTheory.Chapter6.FiberwiseLocalization
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLocal
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Families of localizations

Let `C` and `K` be quasicategories and let `B k` be a class of objects of `C` for each object `k` of
`K`. Suppose that each full subcategory on `B k` is reflective and that `B l ≤ B k` whenever there
is a map `k ⟶ l`. Then the localizations `x ⟶ L k x` can be chosen as the components of one natural
transformation of functors of `k` and `x`.

The pairs `(x, k)` with `x` in `B k` form a full subcategory of `C × K`. For a localization
`x ⟶ y` with respect to `B k`, the arrow `(x, k) ⟶ (y, k)` is a localization with respect to this
subcategory. This holds because the subcategory contains the source of each Cartesian arrow over `K`
whose target it contains. So the subcategory is reflective, and the unit of the reflection gives the
transformation.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd comp_lift)
open HigherToposTheory.LocalEquivalences (representedEdge)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategories

variable {C K : SSet.{u}} [C.Quasicategory]

/-- The class of the pairs `(x, k)` with `x` in `B k`. -/
private def totalClass (B : K _⦋0⦌ → ObjectProperty C.HomotopyCategory) :
    ObjectProperty (C ⊗ K).HomotopyCategory := fun X ↦
  B (SSet.HomotopyCategory.objEquiv X).2 (mk (SSet.HomotopyCategory.objEquiv X).1)

omit [C.Quasicategory] in
/-- Edges with the same underlying simplex are isomorphisms at the same time. -/
private theorem isIso_homMk_of_edge_eq {a b a' b' : C _⦋0⦌} (e : Edge a b) (e' : Edge a' b')
    (h : e.edge = e'.edge) (he : IsIso (homMk e')) : IsIso (homMk e) := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg (C.δ 1) h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  exact he

private theorem isBifibration_id (C K : SSet.{u}) : IsBifibration (𝟙 (C ⊗ K)) := by
  refine ⟨(isCartesianFibration_of_isIso (𝟙 (C ⊗ K))).innerFibration, ?_, ?_⟩
  all_goals
    intro n a f sq _
    exact CommSq.HasLift.mk' ⟨f, by simpa only [Category.comp_id] using sq.w.symm,
      Category.comp_id _⟩

private theorem isPullback_fiber (C : SSet.{u}) {K : SSet.{u}} (k : K _⦋0⦌) :
    IsPullback (lift (𝟙 C) (SSet.const k)) (SSet.stdSimplex.isTerminalObj₀.from C) (snd C K)
      (SSet.const k) where
  w := by rw [lift_snd, SSet.comp_const]
  isLimit' := ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ fst _ _)
    (fun s ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · have := s.condition
        rw [SSet.comp_const] at this
        rw [Category.assoc, lift_snd, SSet.comp_const, this])
    (fun s ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun s m h _ ↦ by rw [← h, Category.assoc, lift_fst, Category.comp_id])⟩

omit [C.Quasicategory] in
private theorem lift_const_app {W : SSet.{u}} (a : W ⟶ C) (k : K _⦋0⦌) (x : W _⦋0⦌) :
    (lift a (SSet.const k)).app (op ⦋0⦌) x = (a.app (op ⦋0⦌) x, k) :=
  Prod.ext rfl (const_app_zero_vertex k x)

variable [K.Quasicategory] {B : K _⦋0⦌ → ObjectProperty C.HomotopyCategory}

/-- A localization with respect to `B k` gives a localization in the product over `k`. -/
private theorem isLocalizationMorphism_lift (hi : ∀ k, (B k).IsClosedUnderIsomorphisms)
    (hB : ∀ {k l : K _⦋0⦌}, Edge k l → B l ≤ B k) (k : K _⦋0⦌) {f : (Δ[1] : SSet.{u}) ⟶ C}
    (hf : IsLocalizationMorphism (B k) f) :
    IsLocalizationMorphism (totalClass B) (lift f (SSet.const k)) := by
  have hb := isBifibration_id C K
  have hp : IsCartesianFibration (snd C K) := by
    simpa only [Category.id_comp] using hb.isCartesianFibration_snd
  let φ : C ≅ pullback (snd C K) (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) :=
    (isPullback_fiber C k).isoPullback
  have hφ : φ.hom ≫ pullback.fst _ _ = lift (𝟙 C) (SSet.const k) :=
    (isPullback_fiber C k).isoPullback_hom_fst
  have : (pullback (snd C K) (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)).Quasicategory := by
    have := hp.innerFibration
    exact SSet.quasicategory_of_innerFibration (pullback.snd _ _)
  have key (x : C _⦋0⦌) :
      totalClass B (mk ((φ.hom ≫ pullback.fst _ _).app (op ⦋0⦌) x)) ↔ B k (mk x) := by
    rw [hφ, lift_const_app]
    rfl
  have h := hp.isLocalizationMorphism_of_strictFiber (totalClass B) (fun e he h₁ ↦ ?_) k
    (f ≫ φ.hom) ?_
  · rwa [Category.assoc, hφ, comp_lift, Category.comp_id, SSet.comp_const] at h
  · have h₂ := (hb.isCartesianEdge_snd_iff e).1 (by rwa [Category.id_comp])
    rw [Category.id_comp] at h₂
    obtain ⟨d, -⟩ := exists_edge_yonedaEquiv_symm (e ≫ snd C K) rfl rfl
    obtain ⟨c, hc⟩ := exists_edge_yonedaEquiv_symm (e ≫ fst C K) rfl rfl
    have : IsIso (homMk c) := isIso_homMk_of_edge_eq _ _
      ((Equiv.apply_symm_apply _ _).symm.trans (congrArg SSet.yonedaEquiv hc)) h₂
    exact (hi _).of_iso (asIso (homMk c)).symm (hB d _ h₁)
  · rw [isLocalizationMorphism_iff_mem_arrowsInvertedBy] at hf ⊢
    refine ⟨(key _).2 hf.1, fun z hz ↦ ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w, φ.hom.app (op ⦋0⦌) w = z :=
      ⟨φ.inv.app _ z, ConcreteCategory.congr_hom (congr_app φ.inv_hom_id (op ⦋0⦌)) z⟩
    exact (isEquivalenceEdge_representedEdge_iff_of_iso φ w f).2 (hf.2 w ((key w).1 hz))

/-- **Localizations in families.** Let `B k` be a class of objects of `C` for each object `k` of a
quasicategory `K`. Suppose that these classes are closed under isomorphisms, that the full
subcategories on them are reflective and that `B l ≤ B k` for each map `k ⟶ l`. Then there is a
functor `L` of `k` and `x` with a natural transformation whose components `x ⟶ L (k, x)` are
localizations with respect to `B k`. -/
theorem exists_homotopy_isLocalizationMorphism (hi : ∀ k, (B k).IsClosedUnderIsomorphisms)
    (hB : ∀ {k l : K _⦋0⦌}, Edge k l → B l ≤ B k) (hr : ∀ k, IsReflectiveSubcategory (B k)) :
    ∃ (L : K ⊗ C ⟶ C) (η : SSet.Homotopy (snd K C) L), ∀ (k : K _⦋0⦌) (x : C _⦋0⦌),
      IsLocalizationMorphism (B k) (SSet.yonedaEquiv.symm (homEdge η (k, x)).edge) := by
  have : (C ⊗ K).Quasicategory := by
    have : IsCartesianFibration (snd C K) := by
      simpa only [Category.id_comp] using (isBifibration_id C K).isCartesianFibration_snd
    have := this.innerFibration
    exact SSet.quasicategory_of_innerFibration (snd C K)
  have hloc (k : K _⦋0⦌) (x : C _⦋0⦌) :=
    forall_exists_isLocalizationMorphism_of_isReflectiveSubcategory _ (hr k) x
  have href : IsReflectiveSubcategory (totalClass B) := by
    refine isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism _ fun ⟨x, k⟩ ↦ ?_
    obtain ⟨f, h, hf⟩ := hloc k x
    exact ⟨_, (lift_const_app _ _ _).trans (by rw [h]), isLocalizationMorphism_lift hi hB k hf⟩
  obtain ⟨τ, hτ⟩ := href
  obtain ⟨H, h₀, h₁, h⟩ := hτ.exists_unitCylinder
  let ζ : SSet.Homotopy (𝟙 (C ⊗ K)) (τ ≫ (fullSubcategory (C ⊗ K) (totalClass B)).ι) :=
    ⟨H, h₀, h₁, ((SSet.Subcomplex.isInitialBot (X := C ⊗ K)).isInitialObj
      (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _⟩
  let H' := (β_ K C).hom ▷ (Δ[1] : SSet.{u}) ≫ H ≫ fst C K
  have h₀' : SSet.ι₀ ≫ H' = snd K C := by
    rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀, h₀, Category.id_comp]
    rfl
  let η : SSet.Homotopy (snd K C) (SSet.ι₁ ≫ H') :=
    ⟨H', h₀', rfl, ((SSet.Subcomplex.isInitialBot (X := K ⊗ C)).isInitialObj
      (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _⟩
  refine ⟨_, η, fun k x ↦ ?_⟩
  have hE := homEdge_yoneda ζ (x, k)
  obtain ⟨f, hf₀, hf⟩ := hloc k x
  obtain ⟨g, hg⟩ := exists_edge_yonedaEquiv_symm (lift f (SSet.const k)) (a := (x, k))
    ((lift_const_app _ _ _).trans (by rw [hf₀])) (lift_const_app _ _ _)
  have hE' : IsLocalizationMorphism (totalClass B)
      (SSet.yonedaEquiv.symm (homEdge ζ (x, k)).edge) :=
    .of_mem_arrowsInvertedBy ((mem_fullSubcategory_obj_zero _ _).1 (Subtype.prop _))
      (hE ▸ (h (x, k)).1)
  obtain ⟨m, hm, hm'⟩ := IsLocalizationMorphism.exists_isIso_comp
    (hg ▸ isLocalizationMorphism_lift hi hB k hf) hE'
  have hm₁ : homMk (g.map (fst C K)) ≫ homMk (m.map (fst C K)) =
      homMk ((homEdge ζ (x, k)).map (fst C K)) :=
    ((SSet.mapHomotopyCategory (fst C K)).map_comp _ _).symm.trans
      (congrArg (SSet.mapHomotopyCategory (fst C K)).map hm')
  have : IsIso (homMk (m.map (fst C K))) :=
    inferInstanceAs (IsIso ((SSet.mapHomotopyCategory (fst C K)).map (homMk m)))
  have hg' := congrArg (· ≫ fst C K) hg
  have key := IsLocalizationMorphism.of_comp_isIso (hi k) (f := g.map (fst C K))
    ((yonedaEquiv_symm_edge_map g _).trans hg' ▸ hf) _ hm₁
  have hβ : lift (SSet.const (k, x)) (𝟙 (Δ[1] : SSet.{u})) ≫ (β_ K C).hom ▷ (Δ[1] : SSet.{u}) =
      lift (SSet.const (x, k)) (𝟙 _) := rfl
  have hη : lift (SSet.const (k, x)) (𝟙 (Δ[1] : SSet.{u})) ≫ H' =
      (lift (SSet.const (x, k)) (𝟙 _) ≫ H) ≫ fst C K := by
    rw [← hβ]
    simp only [H', Category.assoc]
  refine Eq.mp (congrArg (IsLocalizationMorphism (B k)) ?_) key
  exact (yonedaEquiv_symm_edge_map _ _).trans
    ((congrArg (· ≫ fst C K) hE).trans (hη.symm.trans (homEdge_yoneda η (k, x)).symm))

end HigherAlgebra.Quasicategories
