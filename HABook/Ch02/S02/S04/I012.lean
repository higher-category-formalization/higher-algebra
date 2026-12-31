module

public import HASpec.Ch02.S02.S04.I012
import HigherAlgebra.Localization.FiberwiseLocalization
import HigherAlgebra.Localization.FiberwiseReflection
import HigherAlgebra.Localization.RelativeReflection
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Quasicategory.FiberEquivalences
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.FiberFinalObjects
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter5.ReflectorUnitEdges
import all HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter5.CylinderUniverseLift
import HigherToposTheory.Chapter6.CechNerveFunctor
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.ColimitCompletion.Relations
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

open CategoryTheory HigherAlgebra.Localization HigherAlgebra.Quasicategory Limits MonoidalCategory
  Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homEdge_naturality
  homEdge_homotopyPostcomp homotopyPostcomp)
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder
  innerFibrations_iff_op_innerFibrations opEdgeMap_comp)
open HomotopicalAlgebra
open scoped Simplicial

universe u

namespace HABook

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {p : C ⟶ D}
  {P : ObjectProperty C.HomotopyCategory}

local notation "inc" "(" d ")" => pullback.fst p (SSet.const d : Δ[0] ⟶ D)

omit [C.Quasicategory] in
/-- A fiber localization becomes a total localization by testing its transports. -/
private theorem exists_verticalLocalization (hp : IsCocartesianFibration p)
    {L : ∀ d : D _⦋0⦌, strictFiber p d ⟶ (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d) : SSet.{u})}
    (hL : ∀ d, IsQuasicategoryLeftAdjoint (L d) (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d)).ι)
    (hTrans : ∀ (d d' : D _⦋0⦌) (g : Edge d d') (F : strictFiber p d ⟶ strictFiber p d')
      (H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C), IsEdgeTransport p g F H →
      ∀ f : (Δ[1] : SSet.{u}) ⟶ strictFiber p d,
        IsEquivalenceEdge (f ≫ L d) → IsEquivalenceEdge ((f ≫ F) ≫ L d'))
    (x : C _⦋0⦌) :
    ∃ (y : C _⦋0⦌) (e : Edge x y),
      IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge) ∧
      IsIso (homMk (e.map p)) := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let d := p.app (op ⦋0⦌) x
  have := quasicategory_strictFiber (p := p) d
  let c : (strictFiber p d) _⦋0⦌ := strictFiberVertex p x rfl
  obtain ⟨H, h₀, h₁, hH⟩ := (hL d).exists_unitCylinder
  let η := simplicialHomotopyOfCylinder H h₀ h₁
  let k := homEdge η c
  have hk : SSet.yonedaEquiv.symm k.edge = lift (SSet.const c) (𝟙 _) ≫ H := homEdge_yoneda η c
  have hx : (𝟙 (strictFiber p d) ≫ inc(d)).app (op ⦋0⦌) c = x := by
    rw [Category.id_comp]
    exact strictFiberVertex_fst p x rfl
  let y := (inc(d)).app (op ⦋0⦌) ((L d ≫ (HigherToposTheory.fullSubcategory _ _).ι).app (op ⦋0⦌) c)
  have hP : P (HomotopyCategory.mk y) :=
    (mem_fullSubcategory_obj_zero (fiberProperty p P d) _).1 ((L d).app (op ⦋0⦌) c).property
  let e : Edge x y := (k.map (inc(d))).ofEq hx rfl
  have he : SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm k.edge ≫ inc(d) := by
    change SSet.yonedaEquiv.symm (k.map (inc(d))).edge = _
    exact HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map _ _
  refine ⟨y, e, ?_, ?_⟩
  · rw [he]
    apply isLocalizationMorphism_of_isEdgeTransport hp
    · rw [← he, ColimitCompletion.edgeTarget_yonedaEquiv_symm e]
      exact hP
    · intro V g
      obtain ⟨G, K, hG⟩ := exists_isEdgeTransport hp g
      have := quasicategory_strictFiber (p := p) V
      refine ⟨G, K, hG, (isEquivalenceEdge_comp_leftAdjoint_iff (hL V) _).1 ?_⟩
      exact hTrans d V g G K hG _ (hk.symm ▸ (hH c).2)
  · have hp' : SSet.yonedaEquiv.symm (e.map p).edge = SSet.const d := by
      rw [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map, he, Category.assoc,
        pullback.condition, SSet.comp_const, SSet.comp_const]
    exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.const d : Δ[1] ⟶ D))) (e.map p)
      (congrArg SSet.yonedaEquiv hp'.symm |>.trans (Equiv.apply_symm_apply _ _))
      (UniversalToposSheafMorphisms.isEquivalenceEdge_const d)

/-- An edge inverted by the total reflector projects to an equivalence because
each unit is equivalent to a vertical localization. -/
private theorem projection_inverts_of_verticalLocalization
    (h : ∀ x : C _⦋0⦌, ∃ (y : C _⦋0⦌) (e : Edge x y),
      IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge) ∧ IsIso (homMk (e.map p)))
    {R : C ⟶ (HigherToposTheory.fullSubcategory C P : SSet.{u})}
    (hR : IsQuasicategoryLeftAdjoint R (HigherToposTheory.fullSubcategory C P).ι)
    (f : (Δ[1] : SSet.{u}) ⟶ C) (hf : IsEquivalenceEdge (f ≫ R)) :
    IsEquivalenceEdge (f ≫ p) := by
  obtain ⟨H, h₀, h₁, hH⟩ := hR.exists_unitCylinder
  let η := simplicialHomotopyOfCylinder H h₀ h₁
  have hpη (x : C _⦋0⦌) : IsIso (homMk ((homEdge η x).map p)) := by
    have hη : IsLocalizationMorphism P (SSet.yonedaEquiv.symm (homEdge η x).edge) :=
      IsLocalizationMorphism.of_mem_arrowsInvertedBy
        ((mem_fullSubcategory_obj_zero P _).1 (R.app (op ⦋0⦌) x).property)
        (by rw [homEdge_yoneda]; exact (hH x).1)
    obtain ⟨y, e, he, heq⟩ := h x
    obtain ⟨m, hm, hcomp⟩ := he.exists_isIso_comp hη
    have hh := congrArg (mapHomotopyCategory p).map hcomp
    rw [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk,
      SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at hh
    rw [← hh]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ heq
      ((mapHomotopyCategory p).map_isIso (homMk m))
  obtain ⟨x, y, e, he⟩ := Edge.exists_of_simplex (SSet.yonedaEquiv f)
  have he' : SSet.yonedaEquiv.symm e.edge = f := by rw [he, Equiv.symm_apply_apply]
  let ηp := homotopyPostcomp p η
  have hi (z : C _⦋0⦌) : IsIso (homMk (homEdge ηp z)) := by
    rw [homEdge_homotopyPostcomp]
    exact hpη z
  have hside : IsIso (homMk (e.map ((R ≫ (HigherToposTheory.fullSubcategory C P).ι) ≫ p))) := by
    have heq := UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor
      (UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hf (HigherToposTheory.fullSubcategory C P).ι) p
    have w : SSet.yonedaEquiv.symm (e.map ((R ≫ (HigherToposTheory.fullSubcategory C P).ι) ≫ p)).edge =
        ((f ≫ R) ≫ (HigherToposTheory.fullSubcategory C P).ι) ≫ p := by
      simp only [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map, he', Category.assoc]
    exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv _)) _
      (congrArg SSet.yonedaEquiv w.symm |>.trans (Equiv.apply_symm_apply _ _)) heq
  have hnat := homEdge_naturality ηp e
  have : IsIso (homMk (e.map (𝟙 C ≫ p))) := by
    have : IsIso (homMk (e.map (𝟙 C ≫ p)) ≫ homMk (homEdge ηp y)) := hnat.symm ▸ IsIso.comp_isIso
    exact IsIso.of_isIso_comp_right _ (homMk (homEdge ηp y))
  have w : SSet.yonedaEquiv.symm (e.map (𝟙 C ≫ p)).edge = f ≫ p := by
    simp only [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map, he', Category.id_comp]
  exact isIso_homMk_of_edge_eq _ _
    ((Equiv.apply_symm_apply _ _).symm.trans (congrArg SSet.yonedaEquiv w)) this

/-- Restricting both source and target along the same vertex property gives a pullback. -/
private theorem isPullback_fullSubcategoryMap {X Y : SSet.{u}} (a : X ⟶ Y)
    (U : ObjectProperty X.HomotopyCategory) (V : ObjectProperty Y.HomotopyCategory)
    (h : ∀ x : X _⦋0⦌, U (HomotopyCategory.mk x) ↔ V (HomotopyCategory.mk (a.app (op ⦋0⦌) x))) :
    IsPullback (HigherToposTheory.fullSubcategoryMap a U V (fun x ↦ (h x).1))
      (HigherToposTheory.fullSubcategory X U).ι (HigherToposTheory.fullSubcategory Y V).ι a := by
  let X' := HigherToposTheory.fullSubcategory X U
  let Y' := HigherToposTheory.fullSubcategory Y V
  let j := HigherToposTheory.fullSubcategoryMap a U V (fun x ↦ (h x).1)
  have hj : j ≫ Y'.ι = X'.ι ≫ a := HigherToposTheory.fullSubcategoryMap_ι _ _ _ _
  refine IsPullback.mk' hj (fun _ _ _ _ hw ↦ (cancel_mono X'.ι).1 hw) ?_
  intro T u v hw
  let l : T ⟶ (X' : SSet.{u}) := Subcomplex.lift v
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      apply (h _).2
      change V (HomotopyCategory.mk ((v ≫ a).app (op ⦋0⦌) x))
      rw [← hw]
      exact (mem_fullSubcategory_obj_zero V _).1 (u.app (op ⦋0⦌) x).property)
  have hl : l ≫ X'.ι = v := Subcomplex.lift_ι _ _
  exact ⟨l, (cancel_mono Y'.ι).1 (by rw [Category.assoc, hj, ← Category.assoc, hl, hw]), hl⟩

private theorem cocartesian_of_equivalence {X S : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    (q : X ⟶ S) [InnerFibration q] {f : (Δ[1] : SSet.{u}) ⟶ X} (hf : IsEquivalenceEdge f) :
    IsCocartesianEdge q f := by
  let e := Edge.mk' (SSet.yonedaEquiv f)
  have he : SSet.yonedaEquiv.symm e.edge = f := Equiv.symm_apply_apply _ _
  have : IsIso (homMk e) := (EdgeClass.isEquivalenceEdge_edge_iff e).1 (he.symm ▸ hf)
  exact he ▸ isCocartesianEdge_of_isIso_homMk q e

section StrictFiber

variable [InnerFibration p]

/-- Restrict a vertical localization to the actual fiber. In the localization
correspondence, the coCartesian criterion implements the mapping-space comparison.
The edge is coCartesian over the base product, so its pullback over the chosen
base vertex is coCartesian in the fiber's localization correspondence. -/
private theorem localizationMorphism_in_strictFiber (d : D _⦋0⦌)
    [(strictFiber p d).Quasicategory] (k : (Δ[1] : SSet.{u}) ⟶ strictFiber p d)
    (h : IsLocalizationMorphism P (k ≫ inc(d))) :
    IsLocalizationMorphism (fiberProperty p P d) k := by
  let I : SSet.{u} := Δ[1]
  let A := strictFiber p d
  let Z := localizationCorrespondenceSubcomplex C P
  let W := localizationCorrespondenceSubcomplex A (fiberProperty p P d)
  let a : A ⊗ I ⟶ C ⊗ I := inc(d) ▷ I
  let b : C ⊗ I ⟶ D ⊗ I := p ▷ I
  let g : I ⟶ D ⊗ I := lift (SSet.const d) (𝟙 I)
  let m : (Z : SSet.{u}) ⟶ D ⊗ I := Z.ι ≫ b
  have hb : IsPullback (fst C I) b p (fst D I) := by
    refine IsPullback.mk' (by simp [b]) (fun _ u v h₁ h₂ ↦ ?_) fun T u v hw ↦ ?_
    · apply CartesianMonoidalCategory.hom_ext
      · exact h₁
      · simpa [b] using h₂ =≫ snd D I
    · exact ⟨lift u (v ≫ snd D I), by simp, by
        apply CartesianMonoidalCategory.hom_ext <;> simp [b, hw]⟩
  have : InnerFibration m := (innerFibration_iff _).2
    (innerFibrations.comp_mem _ _
      ((innerFibration_iff _).1 (innerFibration_fullSubcategory_ι (localizationSubcomplexProp C P)))
      (innerFibrations.of_isPullback hb (mem_innerFibrations p)))
  have hab : IsPullback a (snd A I) b g := by
    refine IsPullback.of_right (h₁₂ := fst C I) (h₂₂ := fst D I) ?_ ?_ hb
    · have ha : a ≫ fst C I = fst A I ≫ inc(d) := CartesianMonoidalCategory.whiskerRight_fst _ _
      have hg : g ≫ fst D I = SSet.const d := by simp [g]
      rw [ha, hg]
      have hprod : IsPullback (fst A I) (snd A I)
          (pullback.snd p (SSet.const d : Δ[0] ⟶ D)) (stdSimplex.isTerminalObj₀.from I) := by
        convert IsPullback.of_is_product' (CartesianMonoidalCategory.tensorProductIsBinaryProduct A I)
          stdSimplex.isTerminalObj₀ using 1
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      simpa only [Category.assoc, SSet.comp_const] using
        hprod.paste_horiz (IsPullback.of_hasPullback p (SSet.const d : Δ[0] ⟶ D))
    · apply CartesianMonoidalCategory.hom_ext
      · dsimp only [a, b, g, A]
        rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc, pullback.condition,
          SSet.comp_const, CartesianMonoidalCategory.lift_fst, SSet.comp_const, SSet.comp_const]
      · simp [a, b, g, A]
  have hv (x : (A ⊗ I) _⦋0⦌) :
      localizationSubcomplexProp A (fiberProperty p P d) (HomotopyCategory.mk x) ↔
        localizationSubcomplexProp C P (HomotopyCategory.mk (a.app (op ⦋0⦌) x)) := by
    rfl
  let j : (W : SSet.{u}) ⟶ (Z : SSet.{u}) :=
    HigherToposTheory.fullSubcategoryMap a _ _ (fun x ↦ (hv x).1)
  have hj : j ≫ Z.ι = W.ι ≫ a := HigherToposTheory.fullSubcategoryMap_ι _ _ _ _
  have hpull : IsPullback j (localizationCorrespondenceProj A (fiberProperty p P d)) m g := by
    change IsPullback j (W.ι ≫ snd A I) (Z.ι ≫ b) g
    exact (isPullback_fullSubcategoryMap a _ _ hv).paste_vert hab
  have hk : fiberProperty p P d (HomotopyCategory.mk (edgeTarget k)) :=
    ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P _).1 h).1
  let k' := liftLocalizationEdge (fiberProperty p P d) k hk
  let kTotal := liftLocalizationEdge P (k ≫ inc(d))
    (((isLocalizationMorphism_iff_mem_arrowsInvertedBy P _).1 h).1)
  have hkTotal : k' ≫ j = kTotal := by
    rw [← cancel_mono Z.ι, Category.assoc, hj, ← Category.assoc]
    change (k' ≫ W.ι) ≫ a = kTotal ≫ Z.ι
    rw [liftLocalizationEdge_ι, liftLocalizationEdge_ι]
    exact CartesianMonoidalCategory.lift_whiskerRight _ _ _
  have hkBase : kTotal ≫ m = g := by
    rw [← hkTotal, Category.assoc, hpull.w, ← Category.assoc, liftLocalizationEdge_proj, Category.id_comp]
  have hbase : IsCocartesianEdge (snd D I) g := by
    have hprod : IsPullback (fst D I) (snd D I) (stdSimplex.isTerminalObj₀.from D)
        (stdSimplex.isTerminalObj₀.from I) :=
      IsPullback.of_is_product' (CartesianMonoidalCategory.tensorProductIsBinaryProduct D I)
        stdSimplex.isTerminalObj₀
    have : InnerFibration (stdSimplex.isTerminalObj₀.from D) :=
      (MarkedSSet.isCartesianFibration_toPoint D).innerFibration
    apply isCocartesianEdge_of_isPullback hprod g
    have hw : g ≫ fst D I = SSet.const d := by simp [g]
    rw [hw]
    exact cocartesian_of_equivalence _ (UniversalToposSheafMorphisms.isEquivalenceEdge_const d)
  have htot : IsCocartesianEdge (m ≫ snd D I) kTotal := by
    simpa only [m, b, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd, localizationCorrespondenceProj] using
      (isLocalizationMorphism_iff_isCocartesianEdge P _ _).1 h
  have hrel : IsCocartesianEdge m kTotal := by
    have hop : InnerFibration (opFunctor.map m) :=
      (innerFibration_iff _).2 ((innerFibrations_iff_op_innerFibrations m).1 (mem_innerFibrations m))
    have hbase' : IsCartesianEdge (opFunctor.map (snd D I))
        (LeanFormalizations.Quasicategories.opEdgeMap kTotal ≫ opFunctor.map m) := by
      rw [← opEdgeMap_comp, hkBase, isCartesianEdge_iff_shared]
      exact (LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op _ _).1
        ((isCocartesianEdge_iff_shared _ _).1 hbase)
    have htot' : IsCartesianEdge (opFunctor.map m ≫ opFunctor.map (snd D I))
        (LeanFormalizations.Quasicategories.opEdgeMap kTotal) := by
      rw [← Functor.map_comp, isCartesianEdge_iff_shared]
      exact (LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op _ _).1
        ((isCocartesianEdge_iff_shared _ _).1 htot)
    exact (isCocartesianEdge_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op _ _).2
        ((isPCartesianEdge_iff_shared _ _).1
          (isCartesianEdge_of_isCartesianEdge_comp _ _ _ hbase' htot')))
  apply (isLocalizationMorphism_iff_isCocartesianEdge (fiberProperty p P d) k hk).2
  exact isCocartesianEdge_of_isPullback hpull k' (hkTotal.symm ▸ hrel)

private theorem cocartesianTriangle_last_iff_long {X S : SSet.{u}} [S.Quasicategory]
    (q : X ⟶ S) [InnerFibration q] (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (h : IsCocartesianEdge q (stdSimplex.δ 2 ≫ σ)) :
    IsCocartesianEdge q (stdSimplex.δ 0 ≫ σ) ↔ IsCocartesianEdge q (stdSimplex.δ 1 ≫ σ) := by
  simp only [isCocartesianEdge_iff_shared] at h ⊢
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first _ _ h

/-- A coCartesian edge above an identity is invertible. -/
private theorem equivalence_of_verticalCocartesian {X S : SSet.{u}} [X.Quasicategory]
    [S.Quasicategory] (q : X ⟶ S) [InnerFibration q] {f : (Δ[1] : SSet.{u}) ⟶ X}
    (hf : IsCocartesianEdge q f) {d : S _⦋0⦌} (hd : f ≫ q = SSet.const d) :
    IsEquivalenceEdge f := by
  let e := Edge.mk' (SSet.yonedaEquiv f)
  have he : SSet.yonedaEquiv.symm e.edge = f := Equiv.symm_apply_apply _ _
  have hq : IsEquivalenceEdge (SSet.yonedaEquiv.symm (e.map q).edge) := by
    rw [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map, he, hd]
    exact UniversalToposSheafMorphisms.isEquivalenceEdge_const d
  rw [← he, EdgeClass.isEquivalenceEdge_edge_iff]
  exact (isIso_homMk_iff_nonempty_invStruct e).2
    (nonempty_invStruct_of_isCocartesianEdge e (he.symm ▸ hf)
      ((isIso_homMk_iff_nonempty_invStruct (e.map q)).1
        ((EdgeClass.isEquivalenceEdge_edge_iff _).1 hq)))

private theorem fiberwiseReflection_of_total [P.IsClosedUnderIsomorphisms]
    (hp : IsCocartesianFibration p)
    {R₀ : C ⟶ (HigherToposTheory.fullSubcategory C P : SSet.{u})}
    (hR₀ : IsQuasicategoryLeftAdjoint R₀ (HigherToposTheory.fullSubcategory C P).ι)
    (hInv : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, IsEquivalenceEdge (f ≫ R₀) → IsEquivalenceEdge (f ≫ p)) :
    ∃ L : ∀ d : D _⦋0⦌, strictFiber p d ⟶
        (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d) : SSet.{u}),
      (∀ d, IsQuasicategoryLeftAdjoint (L d)
        (HigherToposTheory.fullSubcategory (strictFiber p d) (fiberProperty p P d)).ι) ∧
        ∀ (d d' : D _⦋0⦌) (g : Edge d d') (F : strictFiber p d ⟶ strictFiber p d')
          (H : strictFiber p d ⊗ (Δ[1] : SSet.{u}) ⟶ C), IsEdgeTransport p g F H →
          ∀ f : (Δ[1] : SSet.{u}) ⟶ strictFiber p d,
            IsEquivalenceEdge (f ≫ L d) → IsEquivalenceEdge ((f ≫ F) ≫ L d') := by
  let B := HigherToposTheory.fullSubcategory C P
  let q := B.ι ≫ p
  have : (B : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : InnerFibration q := innerFibration_fullSubcategory_ι_comp
  obtain ⟨η₀, hη₀⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hR₀
  obtain ⟨R, η, hRp, hηp, hη⟩ := exists_reflection_over hp (P := P) fun x ↦ by
    let e := homEdge η₀ x
    have he := (isUnit_iff_forall_isLocalizationMorphism η₀).1 hη₀ x
    refine ⟨_, e, he, (EdgeClass.isEquivalenceEdge_edge_iff (e.map p)).1 ?_⟩
    rw [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map]
    exact hInv _ ((isEquivalenceEdge_comp_leftAdjoint_iff hR₀ _).2
      ((isLocalizationMorphism_iff_mem_arrowsInvertedBy P _).1 he).2)
  let A (d : D _⦋0⦌) := strictFiber p d
  let B' (d : D _⦋0⦌) := HigherToposTheory.fullSubcategory (A d) (fiberProperty p P d)
  let s (d : D _⦋0⦌) := pullback.snd p (SSet.const d : Δ[0] ⟶ D)
  let j (d : D _⦋0⦌) : (B' d : SSet.{u}) ⟶ B :=
    HigherToposTheory.fullSubcategoryMap (inc(d)) _ _ (fun _ h ↦ h)
  have hj (d : D _⦋0⦌) : j d ≫ B.ι = (B' d).ι ≫ inc(d) :=
    HigherToposTheory.fullSubcategoryMap_ι _ _ _ _
  have hpb (d : D _⦋0⦌) : IsPullback (j d) ((B' d).ι ≫ s d) q (SSet.const d) :=
    (isPullback_fullSubcategoryMap (inc(d)) _ _ (fun _ ↦ Iff.rfl)).paste_vert
      (IsPullback.of_hasPullback p (SSet.const d : Δ[0] ⟶ D))
  let L (d : D _⦋0⦌) : A d ⟶ (B' d : SSet.{u}) :=
    (hpb d).lift (inc(d) ≫ R) (s d) (by
      change (inc(d) ≫ R) ≫ B.ι ≫ p = s d ≫ SSet.const d
      rw [Category.assoc, hRp]
      exact pullback.condition)
  have hLj (d : D _⦋0⦌) : L d ≫ j d = inc(d) ≫ R := IsPullback.lift_fst _ _ _ _
  have hLinc (d : D _⦋0⦌) : (L d ≫ (B' d).ι) ≫ inc(d) = inc(d) ≫ R ≫ B.ι := by
    rw [Category.assoc, ← hj, ← Category.assoc, hLj, Category.assoc]
  have hL (d : D _⦋0⦌) : IsQuasicategoryLeftAdjoint (L d) (B' d).ι := by
    have := quasicategory_strictFiber (p := p) d
    have : (B' d : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    have : (fiberProperty p P d).IsClosedUnderIsomorphisms := inferInstanceAs
      (P.inverseImage (mapHomotopyCategory (inc(d)))).IsClosedUnderIsomorphisms
    let T : A d ⊗ Δ[1] ⟶ A d := pullback.lift (inc(d) ▷ Δ[1] ≫ η.h)
      (fst _ _ ≫ s d) (by
        rw [Category.assoc, hηp, CartesianMonoidalCategory.whiskerRight_fst_assoc,
          Category.assoc, pullback.condition])
    let β : AdjunctionUnitTransformation (L d) (B' d).ι := simplicialHomotopyOfCylinder T
      (pullback.hom_ext (by
        rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, η.h₀, Category.comp_id, Category.id_comp])
        (stdSimplex.isTerminalObj₀.hom_ext _ _))
      (pullback.hom_ext (by
        rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, η.h₁, hLinc])
        (stdSimplex.isTerminalObj₀.hom_ext _ _))
    refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
      ⟨β, (isUnit_iff_forall_isLocalizationMorphism β).2 fun x ↦ ?_⟩
    apply localizationMorphism_in_strictFiber d
    have hw : SSet.yonedaEquiv.symm (homEdge β x).edge ≫ inc(d) =
        SSet.yonedaEquiv.symm (homEdge η ((inc(d)).app (op ⦋0⦌) x)).edge := by
      rw [homEdge_yoneda, homEdge_yoneda, Category.assoc]
      change lift (SSet.const x) (𝟙 _) ≫ T ≫ inc(d) = _
      rw [pullback.lift_fst, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
    rw [hw]
    exact (isUnit_iff_forall_isLocalizationMorphism η).1 hη _
  refine ⟨L, hL, fun d d' g F H hT f hf ↦ ?_⟩
  -- Compare the two transports after applying the total reflector.
  have hR : IsQuasicategoryLeftAdjoint R B.ι :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hη⟩
  let v := (f ≫ F) ≫ L d'
  have hqv : (v ≫ j d') ≫ q = SSet.const d' := by
    simp only [Category.assoc, (hpb d').w, SSet.comp_const]
  have hv : IsCocartesianEdge q (v ≫ j d') := by
    obtain ⟨σ, τ, hdiag, hσ₂, hσ₀, hτ₂, hτ₀⟩ := exists_naturalityTriangles (H ≫ R) f
    have hfirst : IsCocartesianEdge q (stdSimplex.δ 2 ≫ σ) := by
      rw [hσ₂, ← Category.assoc ι₀, hT.ι₀_comp, ← hLj, ← Category.assoc]
      exact cocartesian_of_equivalence q
        (UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor hf _)
    have hside (x : (A d) _⦋0⦌) :
        IsCocartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ H ≫ R) := by
      rw [← Category.assoc]
      exact isCocartesianEdge_comp_reflector_over hR hRp (hT.isCocartesianEdge x)
    have hlong : IsCocartesianEdge q (stdSimplex.δ 1 ≫ σ) :=
      (cocartesianTriangle_last_iff_long q σ hfirst).1 (hσ₀.symm ▸ hside _)
    have hlast := (cocartesianTriangle_last_iff_long q τ (hτ₂.symm ▸ hside _)).2 (hdiag ▸ hlong)
    rw [hτ₀, ← Category.assoc ι₁, hT.ι₁_comp] at hlast
    simpa only [v, Category.assoc, hLj] using hlast
  have hve := equivalence_of_verticalCocartesian q hv hqv
  have := quasicategory_strictFiber (p := p) d'
  have : (B' d' : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let k := Edge.mk' (SSet.yonedaEquiv v)
  have hk : SSet.yonedaEquiv.symm k.edge = v := Equiv.symm_apply_apply _ _
  have : IsIso (homMk (k.map (j d'))) := (EdgeClass.isEquivalenceEdge_edge_iff _).1 (by
    rwa [HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map, hk])
  change IsEquivalenceEdge v
  rw [← hk, EdgeClass.isEquivalenceEdge_edge_iff]
  exact isIso_homMk_of_isPullback_point (hpb d') k

end StrictFiber

public section

/-- Higher Algebra, Remark 2.2.4.12 (pp. 214–215), with the repleteness hypothesis
for the strict-fiber converse. -/
theorem reflectiveSubcategoryFiberwise : HASpec.reflectiveSubcategoryFiberwise.{u} := by
  dsimp only [HASpec.reflectiveSubcategoryFiberwise]
  intro C D _ _ p hp P
  have hp' := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  constructor
  · rintro ⟨L, hL, hT⟩
    have h := exists_verticalLocalization hp hL fun d d' g F H h ↦
      hT d d' g F H ⟨h.ι₀_comp, h.ι₁_comp, h.comp_eq, h.isCocartesianEdge⟩
    obtain ⟨R, hR⟩ := (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism P).2
      (fun x ↦ by
        obtain ⟨y, e, he, _⟩ := h x
        exact ⟨_, ColimitCompletion.edgeSource_yonedaEquiv_symm e, he⟩)
    exact ⟨R, hR, projection_inverts_of_verticalLocalization h hR⟩
  · rintro hP ⟨R, hR, hInv⟩
    obtain ⟨L, hL, hT⟩ := fiberwiseReflection_of_total hp hR hInv
    exact ⟨L, hL, fun d d' g F H h ↦ hT d d' g F H ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end

end HABook
