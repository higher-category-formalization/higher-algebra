module

public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Operad.NaturalPreoperad
public import HigherAlgebra.Operad.PreoperadSmash
public import HigherAlgebra.Quasicategory.FiberwiseDiagrams
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.Operad.AlgebraCore
import HigherAlgebra.Operad.BifibrantPreoperads
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Operad.FiberwiseInertEdges
import HigherAlgebra.Operad.InertCones
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategory.MapsOverRestrictionTests
import HigherAlgebra.Quasicategory.PointwiseRelativeLimits
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter6.FiniteLimitCompletionSelectedFibers
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

/-!
# Tensor products of ∞-operads via preoperad smash products

For any ∞-operad `s : X ⟶ N(Fin∗)` and any simplicial set `K`, the fiberwise diagrams
`fiberwiseDiagrams K s` form an ∞-operad over `N(Fin∗)` (`IsInfinityOperad.fiberwiseDiagrams_proj`).

Using this cotensor with `K` and the mapping space core criterion, a bifunctor `f : P × Q ⟶ R`
of ∞-operads exhibits `R` as a tensor product of `P` and `Q` if and only if the induced map of
∞-preoperads `P♮ ∧ Q♮ ⟶ R♮` is a weak equivalence in the preoperad model structure. Equivalently,
the maps `P♮ ∧ Q♮ ⟶ Z` that are weak equivalences into fibrant ∞-preoperads are precisely those
that identify `Z` with `R♮` for a bifunctor exhibiting `R` as a tensor product of `P` and `Q`.

See Higher Algebra, Notation 2.2.5.5 and the following paragraph (September 18, 2017, p. 221).
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
open Opposite SSet
open HigherAlgebra.FinitePointed (IsInert ρ isInert_ρ)
open HigherToposTheory (IsCocartesianEdge MarkedSSet MarkedSSetOver evalAtVertex
  leftFibrationCotensorFibreIso leftFibrationCotensorFibreIso_hom_fst nerveEdge
  nerveProdComparison overMappingSpace overMappingSpaceVertexEquiv
  simplicialGeometricWeakEquivalences)
open HigherToposTheory.FiniteLimitColimit (homotopyInverse_iff_geometricWeakEquivalence)
open HigherToposTheory.MarkedSSet (sharpMapOverPrecomp sharpSliceEnrichment_whiskerRight)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
  kanComplex_equivalenceCore)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-! ### Fiberwise diagrams in an ∞-operad -/

section FiberwiseDiagrams

private theorem const_comp_nerveEdge {A : SSet.{u}} {M N : FinitePointed.{u}} (f : M ⟶ N) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ nerveEdge f : A ⟶ FinitePointed.nerve.{u}) =
      SSet.const (ComposableArrows.mk₀ M : FinitePointed.nerve.{u} _⦋0⦌) ∧
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ nerveEdge f : A ⟶ FinitePointed.nerve.{u}) =
      SSet.const (ComposableArrows.mk₀ N : FinitePointed.nerve.{u} _⦋0⦌) := by
  have h (i : Fin 2) : (SSet.const (stdSimplex.obj₀Equiv.symm i) : A ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from A ≫ SSet.const (stdSimplex.obj₀Equiv.symm i) :=
    (SSet.comp_const _ _).symm
  have h1 : stdSimplex.δ 1 ≫ nerveEdge f =
      SSet.const (ComposableArrows.mk₀ M : FinitePointed.nerve.{u} _⦋0⦌) := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp]
    exact (congrArg (FinitePointed.nerve.{u}.δ 1) (Equiv.apply_symm_apply _ _)).trans
      ((ComposableArrows.ext₀ rfl).trans
        (SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _).symm)
  have h0 : stdSimplex.δ 0 ≫ nerveEdge f =
      SSet.const (ComposableArrows.mk₀ N : FinitePointed.nerve.{u} _⦋0⦌) := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp]
    exact (congrArg (FinitePointed.nerve.{u}.δ 0) (Equiv.apply_symm_apply _ _)).trans
      ((ComposableArrows.ext₀ rfl).trans
        (SSet.yonedaEquiv_const (X := FinitePointed.nerve.{u}) _).symm)
  constructor
  · rw [h, ← stdSimplex.δ_one_eq_const, Category.assoc, h1]
    exact SSet.comp_const _ _
  · rw [h, ← stdSimplex.δ_zero_eq_const, Category.assoc, h0]
    exact SSet.comp_const _ _

@[reassoc]
private theorem whiskerLeft_ι₀_associator_inv (K A : SSet.{u}) :
    K ◁ (ι₀ : A ⟶ _) ≫ (α_ K A Δ[1]).inv = ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp [SSet.comp_const]

@[reassoc]
private theorem whiskerLeft_ι₁_associator_inv (K A : SSet.{u}) :
    K ◁ (ι₁ : A ⟶ _) ≫ (α_ K A Δ[1]).inv = ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp [SSet.comp_const]

@[reassoc]
private theorem lift_const_associator_inv {K A B : SSet.{u}} (k : K _⦋0⦌) (a : A _⦋0⦌) :
    lift (SSet.const a) (𝟙 B) ≫ lift (SSet.const k) (𝟙 _) ≫ (α_ K A B).inv =
      lift (SSet.const a ≫ lift (SSet.const k) (𝟙 _)) (𝟙 _) := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  · simp

/-- Fiber transport along an inert morphism induces fiber transport on fiberwise diagrams. -/
private theorem isFiberTransport_proj_of_isInert {X : SSet.{u}} [X.Quasicategory]
    {s : X ⟶ FinitePointed.nerve.{u}} (h₁ : HasInertLifts s) (K : SSet.{u})
    {M N : FinitePointed.{u}} (f : M ⟶ N) (hf : IsInert f)
    {F : nerveFiber s M ⟶ nerveFiber s N} (hF : IsFiberTransport s f F) :
    IsFiberTransport (fiberwiseDiagrams.proj K s) f
      ((leftFibrationCotensorFibreIso s K (SSet.const (ComposableArrows.mk₀ M))).hom ≫
        (ihom K).map F ≫
          (leftFibrationCotensorFibreIso s K (SSet.const (ComposableArrows.mk₀ N))).inv) := by
  obtain ⟨H, h₀, h₁H, hp, hc⟩ := hF
  let sM : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ M
  let sN : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ N
  let e := leftFibrationCotensorFibreIso s K (SSet.const sM)
  let e' := leftFibrationCotensorFibreIso s K (SSet.const sN)
  have he : e.hom ≫ (ihom K).map (pullback.fst _ _) =
      pullback.fst _ _ ≫ fiberwiseDiagrams.ι K s :=
    leftFibrationCotensorFibreIso_hom_fst s K (SSet.const sM)
  have he' : e'.hom ≫ (ihom K).map (pullback.fst _ _) =
      pullback.fst _ _ ≫ fiberwiseDiagrams.ι K s :=
    leftFibrationCotensorFibreIso_hom_fst s K (SSet.const sN)
  let Y := nerveFiber (fiberwiseDiagrams.proj K s) M
  let h : K ⊗ (Y ⊗ Δ[1]) ⟶ X := (α_ K Y Δ[1]).inv ≫ (uncurry e.hom ▷ Δ[1]) ≫ H
  obtain ⟨L, hL, hL'⟩ := fiberwiseDiagrams.exists_lift (K := K) (p := s) h
    (snd _ _ ≫ nerveEdge f) (by
      simp only [h, Category.assoc]
      rw [hp, whiskerRight_snd_assoc, associator_inv_snd_assoc]
      rfl)
  have hf' : e'.inv ≫ pullback.fst _ _ ≫ fiberwiseDiagrams.ι K s =
      (ihom K).map (pullback.fst _ _) := by
    rw [← he', Iso.inv_hom_id_assoc]
  have fst_comp {Z : SSet.{u}} (q : Z ⟶ FinitePointed.nerve.{u})
      (v : FinitePointed.nerve.{u} _⦋0⦌) :
      pullback.fst q (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ≫ q = SSet.const v := by
    rw [pullback.condition, SSet.comp_const]
  refine ⟨L, pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_, hL', fun c ↦ ?_⟩
  · rw [Category.assoc, hL, ← curry_natural_left, whiskerLeft_ι₀_associator_inv_assoc,
      ι₀_comp_assoc, h₀, ← uncurry_natural_right, curry_uncurry, he]
  · rw [Category.assoc, hL', ← Category.assoc, ι₀_snd, (const_comp_nerveEdge f).1]
    exact (fst_comp _ sM).symm
  · rw [Category.assoc, hL, ← curry_natural_left, whiskerLeft_ι₁_associator_inv_assoc,
      ι₁_comp_assoc, h₁H, ← Category.assoc, curry_natural_right,
      ← uncurry_natural_right, curry_uncurry]
    simp only [Category.assoc]
    rw [hf']
  · rw [Category.assoc, hL', ← Category.assoc, ι₁_snd, (const_comp_nerveEdge f).2,
      Category.assoc, fst_comp _ sN]
    exact (SSet.comp_const _ sN).symm
  · have hbase : (lift (SSet.const c) (𝟙 _) ≫ L) ≫ fiberwiseDiagrams.proj K s = nerveEdge f := by
      rw [Category.assoc, hL', lift_snd_assoc, Category.id_comp]
    refine ((isInertEdge_fiberwiseDiagrams_iff h₁ _).2 ⟨⟨M, N, f, hbase, hf⟩, fun k ↦ ?_⟩).2
    have hk : (lift (SSet.const c) (𝟙 _) ≫ L) ≫ fiberwiseDiagrams.ι K s ≫ evalAtVertex k X =
        lift (SSet.const ((lift (SSet.const k) (𝟙 _) ≫ uncurry e.hom).app (op ⦋0⦌) c)) (𝟙 _) ≫
          H := by
      rw [Category.assoc, reassoc_of% hL, HigherToposTheory.comp_evalAtVertex, uncurry_curry]
      simp only [h]
      rw [lift_const_associator_inv_assoc, lift_whiskerRight_assoc, Category.assoc, SSet.const_comp]
    rw [hk]
    refine ⟨⟨M, N, f, ?_, hf⟩, hc _⟩
    rw [Category.assoc, hp, lift_snd_assoc, Category.id_comp]
    rfl

private theorem categoricalEquivalences_lift_ihom {ι : Type u} {A : SSet.{u}} {B : ι → SSet.{u}}
    [A.Quasicategory] [∀ i, (B i).Quasicategory] (K : SSet.{u}) {F : ∀ i, A ⟶ B i}
    (hF : categoricalEquivalences (Pi.lift F)) {A' : SSet.{u}} {B' : ι → SSet.{u}}
    (e : A' ≅ (ihom K).obj A) (e' : ∀ i, B' i ≅ (ihom K).obj (B i)) :
    categoricalEquivalences (Pi.lift fun i ↦ e.hom ≫ (ihom K).map (F i) ≫ (e' i).inv) := by
  have : (∏ᶜ B).Quasicategory := HigherToposTheory.quasicategory_pi_of_factors inferInstance
  have h : Pi.lift (fun i ↦ e.hom ≫ (ihom K).map (F i) ≫ (e' i).inv) =
      e.hom ≫ (ihom K).map (Pi.lift F) ≫ piComparison (ihom K) _ ≫
        Limits.Pi.map fun i ↦ (e' i).inv := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    simp only [Limits.Pi.lift_comp_π, Category.assoc, Limits.Pi.map_π, piComparison_comp_π_assoc]
    rw [← Functor.map_comp_assoc, Limits.Pi.lift_comp_π]
  rw [h]
  have : IsIso (Limits.Pi.map fun i ↦ (e' i).inv) := inferInstance
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ (hF.ihom_map K) (categoricalEquivalences.of_isIso _))

/-- For any ∞-operad `s : X ⟶ N(Fin∗)` and any simplicial set `K`, the fiberwise diagrams of
shape `K` in `X` form an ∞-operad over `N(Fin∗)`. -/
theorem IsInfinityOperad.fiberwiseDiagrams_proj {X : SSet.{u}} [X.Quasicategory]
    {s : X ⟶ FinitePointed.nerve.{u}} (hs : IsInfinityOperad s) (K : SSet.{u}) :
    ∃ _ : (fiberwiseDiagrams K s).Quasicategory,
      IsInfinityOperad (fiberwiseDiagrams.proj K s) := by
  have : InnerFibration s := (HigherToposTheory.innerFibration_nerve_iff_quasicategory s).2 ‹_›
  have : InnerFibration (fiberwiseDiagrams.proj K s) := hs.1.innerFibration_proj K
  have hq : (fiberwiseDiagrams K s).Quasicategory :=
    quasicategory_of_innerFibration (fiberwiseDiagrams.proj K s)
  have h₁ : HasInertLifts (fiberwiseDiagrams.proj K s) := hs.1.fiberwiseDiagrams K
  have h₂ : HasSegalMappingSpaces (fiberwiseDiagrams.proj K s) := by
    have : (naturalPreoperad (fiberwiseDiagrams.proj K s)).obj.left.obj.Quasicategory := hq
    have : (naturalPreoperad s).obj.left.obj.Quasicategory := ‹X.Quasicategory›
    refine (hasMarkedLimits_inertCone_iff
      (Z := naturalPreoperad (fiberwiseDiagrams.proj K s))
      (marked_naturalPreoperad (fiberwiseDiagrams.proj K s))).1 fun N c hc ↦ ?_
    have hb : ((isTerminalBase const_mem_inertEdges).from
        (naturalPreoperad (fiberwiseDiagrams.proj K s))).hom.left.hom =
          fiberwiseDiagrams.proj K s :=
      hom_base _ _
    rw [hb]
    refine isRelativeLimitDiagram_fiberwiseDiagrams_of_pointwise s c fun k ↦ ?_
    have hs₂ := (hasMarkedLimits_inertCone_iff
      (Z := naturalPreoperad s) (marked_naturalPreoperad s)).2 hs.2.1 N
    have hbs : ((isTerminalBase const_mem_inertEdges).from (naturalPreoperad s)).hom.left.hom = s :=
      hom_base _ _
    rw [HasMarkedLimits, hbs] at hs₂
    refine hs₂ (c ≫ fiberwiseDiagrams.ι K s ≫ evalAtVertex k X) ⟨?_, fun i ↦ ?_⟩
    · exact (Category.assoc c _ s).trans
        ((congrArg (c ≫ ·) (fiberwiseDiagrams.ι_evalAtVertex_comp k)).trans hc.1)
    · have hi : IsInertEdge (fiberwiseDiagrams.proj K s) (discreteConeLeg i ≫ c) :=
        (marked_naturalPreoperad (fiberwiseDiagrams.proj K s)).le (hc.2 i)
      refine (marked_naturalPreoperad s).ge ?_
      rw [← Category.assoc]
      exact ((isInertEdge_fiberwiseDiagrams_iff hs.1 _).1 hi).2 k
  have h₃ : HasSegalObjects (fiberwiseDiagrams.proj K s) := by
    refine (hasSegalObjects_iff_exists_categoricalEquivalences h₁ h₂).2 fun N ↦ ?_
    choose F hF using fun i ↦ hs.1.exists_isFiberTransport (ρ N i) (isInert_ρ N i)
    let e (M : FinitePointed.{u}) :=
      leftFibrationCotensorFibreIso s K (SSet.const (ComposableArrows.mk₀ M))
    refine ⟨fun i ↦ (e N).hom ≫ (ihom K).map (F i) ≫ (e (FinitePointed.obj 1)).inv,
      fun i ↦ isFiberTransport_proj_of_isInert hs.1 K (ρ N i) (isInert_ρ N i) (hF i), ?_⟩
    exact categoricalEquivalences_lift_ihom K
      ((hasSegalObjects_iff_forall_categoricalEquivalences hs.1 hs.2.1).1 hs.2.2 N F hF)
      (e N) fun _ ↦ e (FinitePointed.obj 1)
  exact ⟨hq, h₁, h₂, h₃⟩

end FiberwiseDiagrams

/-! ### Smash products of ∞-preoperads and tensor products of ∞-operads -/

section SmashCharacterization

private theorem eqToIso_subcomplex_ι {X : SSet.{u}} {A B : X.Subcomplex} (h : A = B) :
    (eqToIso (congrArg (fun S : X.Subcomplex ↦ (S : SSet.{u})) h)).hom ≫ B.ι = A.ι := by
  subst h
  exact Category.id_comp _

private theorem eqToIso_subcomplex_inv_ι {X : SSet.{u}} {A B : X.Subcomplex} (h : A = B) :
    (eqToIso (congrArg (fun S : X.Subcomplex ↦ (S : SSet.{u})) h)).inv ≫ A.ι = B.ι := by
  subst h
  exact Category.id_comp _

private theorem sharpMapOverPrecomp_comp_iso_iff {A B C : MarkedSSetOver FinitePointed.nerve.{u}}
    (φ : A ⟶ B) (e : B ≅ C) (Y : MarkedSSetOver FinitePointed.nerve.{u}) :
    simplicialGeometricWeakEquivalences (sharpMapOverPrecomp (φ ≫ e.hom) Y) ↔
      simplicialGeometricWeakEquivalences (sharpMapOverPrecomp φ Y) := by
  let _ : EnrichedOrdinaryCategory SSet.{u} (MarkedSSetOver FinitePointed.nerve.{u}) :=
    { toEnrichedCategory := HigherToposTheory.MarkedSSet.sharpSliceEnrichment _
      homEquiv := HigherToposTheory.MarkedSSet.sharpMapOverUnitEquiv _ _
      homEquiv_id := HigherToposTheory.MarkedSSet.sharpMapOverUnitEquiv_id
      homEquiv_comp := HigherToposTheory.MarkedSSet.sharpMapOverUnitEquiv_comp }
  have hc (X X' : MarkedSSetOver FinitePointed.nerve.{u}) (g : X ⟶ X') :
      sharpMapOverPrecomp g Y = eHomWhiskerRight SSet.{u} g Y :=
    (sharpSliceEnrichment_whiskerRight g Y).symm
  have hcomp : sharpMapOverPrecomp (φ ≫ e.hom) Y =
      sharpMapOverPrecomp e.hom Y ≫ sharpMapOverPrecomp φ Y := by
    rw [hc, hc, hc, eHomWhiskerRight_comp]
  have hiso : IsIso (sharpMapOverPrecomp e.hom Y) :=
    ⟨sharpMapOverPrecomp e.inv Y,
      by rw [hc, hc, ← eHomWhiskerRight_comp, e.inv_hom_id, eHomWhiskerRight_id]; rfl,
      by rw [hc, hc, ← eHomWhiskerRight_comp, e.hom_inv_id, eHomWhiskerRight_id]; rfl⟩
  rw [hcomp]
  exact ⟨fun h ↦ by
    have h' : sharpMapOverPrecomp φ Y = inv (sharpMapOverPrecomp e.hom Y) ≫
        (sharpMapOverPrecomp e.hom Y ≫ sharpMapOverPrecomp φ Y) := by
      rw [IsIso.inv_hom_id_assoc]
    rw [h']
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) h,
    fun h ↦ MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) h⟩

private theorem mem_marked_preoperadProductOver_iff
    (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (hF : ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N'),
      IsInert f → IsInert g → IsInert (F.map (CategoryTheory.Prod.mkHom f g)))
    {P Q : SSet.{u}} [P.Quasicategory] [Q.Quasicategory]
    (p : P ⟶ FinitePointed.nerve.{u}) (q : Q ⟶ FinitePointed.nerve.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ P ⊗ Q) :
    e ∈ (preoperadProductOver F hF (naturalPreoperad p) (naturalPreoperad q)).obj.left.marked ↔
      IsInertEdge p (e ≫ fst P Q) ∧ IsInertEdge q (e ≫ snd P Q) :=
  (MarkedSSet.mem_tensorObj_marked_iff (naturalPreoperad p).obj.left (naturalPreoperad q).obj.left
    e).trans (by rw [marked_naturalPreoperad p, marked_naturalPreoperad q]; rfl)

private def isBifunctorOfOperads {P Q X : SSet.{u}}
    (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (p : P ⟶ FinitePointed.nerve.{u}) (q : Q ⟶ FinitePointed.nerve.{u})
    (s : X ⟶ FinitePointed.nerve.{u}) (g : P ⊗ Q ⟶ X) : Prop :=
  g ≫ s = (p ⊗ₘ q) ≫ nerveProdComparison _ _ ≫ nerveMap F ∧
    ∀ (α : (Δ[1] : SSet.{u}) ⟶ P) (β : (Δ[1] : SSet.{u}) ⟶ Q),
      IsInertEdge p α → IsInertEdge q β → IsInertEdge s (lift α β ≫ g)

private theorem exists_precomp_bifunctor
    (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    {P Q R X : SSet.{u}} (p : P ⟶ FinitePointed.nerve.{u}) (q : Q ⟶ FinitePointed.nerve.{u})
    (r : R ⟶ FinitePointed.nerve.{u}) (s : X ⟶ FinitePointed.nerve.{u})
    {f : P ⊗ Q ⟶ R} (hf : isBifunctorOfOperads F p q r f) :
    ∃ θ : (mapsOverSubcomplex r s (IsOperadMap r s) : SSet.{u}) ⟶
        (mapsOverSubcomplex ((p ⊗ₘ q) ≫ nerveProdComparison _ _ ≫ nerveMap F) s
          (isBifunctorOfOperads F p q s) : SSet.{u}),
      θ ≫ mapsOverInclusion _ s (isBifunctorOfOperads F p q s) =
        mapsOverInclusion r s (IsOperadMap r s) ≫ (pre f).app X :=
  exists_mapsOverSubcomplex_precomp (p := s) (Q := IsOperadMap r s)
    (Q' := isBifunctorOfOperads F p q s) f hf.1 fun _ hG hQ ↦
      ⟨by rw [Category.assoc, hG, hf.1], fun α β hα hβ ↦ by
        rw [← Category.assoc]
        exact hQ.2 _ (hf.2 α β hα hβ)⟩

private theorem arrowIso_sharpMapOverPrecomp_equivalenceCoreMap
    (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (hF : ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N'),
      IsInert f → IsInert g → IsInert (F.map (CategoryTheory.Prod.mkHom f g)))
    {P Q R X : SSet.{u}} [P.Quasicategory] [Q.Quasicategory] [R.Quasicategory] [X.Quasicategory]
    (p : P ⟶ FinitePointed.nerve.{u}) (q : Q ⟶ FinitePointed.nerve.{u})
    (r : R ⟶ FinitePointed.nerve.{u}) (s : X ⟶ FinitePointed.nerve.{u})
    (hs : IsInfinityOperad s) {f : P ⊗ Q ⟶ R}
    (φMO : preoperadProductOver F hF (naturalPreoperad p) (naturalPreoperad q) ⟶
      naturalPreoperad r) (hφ : φMO.hom.left.hom = f)
    {θ : (mapsOverSubcomplex r s (IsOperadMap r s) : SSet.{u}) ⟶
      (mapsOverSubcomplex ((p ⊗ₘ q) ≫ nerveProdComparison _ _ ≫ nerveMap F) s
        (isBifunctorOfOperads F p q s) : SSet.{u})}
    (hθ : θ ≫ mapsOverInclusion _ s (isBifunctorOfOperads F p q s) =
      mapsOverInclusion r s (IsOperadMap r s) ≫ (pre f).app X) :
    Nonempty (Arrow.mk (sharpMapOverPrecomp φMO.hom (naturalPreoperad s).obj) ≅
      Arrow.mk (equivalenceCoreMap θ)) := by
  let srcMO := preoperadProductOver F hF (naturalPreoperad p) (naturalPreoperad q)
  let base := (p ⊗ₘ q) ≫ nerveProdComparison _ _ ≫ nerveMap F
  have hZ : IsMarkedOperad (naturalPreoperad s) := isMarkedOperad_naturalPreoperad hs
  obtain ⟨i₁, hi₁⟩ := exists_hom_naturalPreoperad_iso r hs
  let m : (mapsOverSubcomplex base s (isBifunctorOfOperads F p q s) : SSet.{u}) ⟶
      (ihom srcMO.obj.left.obj).obj (naturalPreoperad s).obj.left.obj :=
    mapsOverInclusion base s (isBifunctorOfOperads F p q s)
  have : Mono m := mono_mapsOverInclusion base s (isBifunctorOfOperads F p q s)
  obtain ⟨i₂, hi₂⟩ := hZ.exists_homIsoEquivalenceCore (B := srcMO) m fun {K} h ↦ by
    refine (exists_comp_mapsOverInclusion_iff (a := base) (p := s)
      (Q := isBifunctorOfOperads F p q s) h).trans (and_congr_right fun hw ↦
        forall_congr' fun k ↦ ?_)
    have hw' : (lift (𝟙 (P ⊗ Q)) (SSet.const k) ≫ (h : (P ⊗ Q) ⊗ K ⟶ X)) ≫ s = base :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hw).trans
        ((lift_fst_assoc _ _ _).trans (Category.id_comp _)))
    constructor
    · intro hbf a ha
      obtain ⟨hα, hβ⟩ := (mem_marked_preoperadProductOver_iff F hF p q a).1 ha
      rw [marked_naturalPreoperad s, ← lift_comp_fst_snd a]
      exact hbf.2 _ _ hα hβ
    · intro hm
      refine ⟨hw', fun α β hα hβ ↦ ?_⟩
      have hmem : lift α β ∈ srcMO.obj.left.marked :=
        (mem_marked_preoperadProductOver_iff F hF p q (lift α β)).2
          ⟨by simpa using hα, by simpa using hβ⟩
      exact (marked_naturalPreoperad s).le (hm (lift α β) hmem)
  refine ⟨Arrow.isoMk i₁ i₂ ?_⟩
  change i₁.hom ≫ equivalenceCoreMap θ =
    sharpMapOverPrecomp φMO.hom (naturalPreoperad s).obj ≫ i₂.hom
  rw [← sharpSliceEnrichment_whiskerRight]
  change i₁.hom ≫ equivalenceCoreMap θ = precomp φMO (naturalPreoperad s) ≫ i₂.hom
  have : Mono ((equivalenceCore (mapsOverSubcomplex base s
      (isBifunctorOfOperads F p q s) : SSet.{u})).ι ≫ m) :=
    mono_comp _ _
  rw [← cancel_mono ((equivalenceCore (mapsOverSubcomplex base s
      (isBifunctorOfOperads F p q s) : SSet.{u})).ι ≫ m)]
  let m' : (mapsOverSubcomplex r s (IsOperadMap r s) : SSet.{u}) ⟶
      (ihom (naturalPreoperad r).obj.left.obj).obj (naturalPreoperad s).obj.left.obj :=
    mapsOverInclusion r s (IsOperadMap r s)
  have hθ' : θ ≫ m = m' ≫ (pre φMO.hom.left.hom).app (naturalPreoperad s).obj.left.obj := by
    rw [hφ]
    exact hθ
  calc
    (i₁.hom ≫ equivalenceCoreMap θ) ≫
        (equivalenceCore (mapsOverSubcomplex base s
          (isBifunctorOfOperads F p q s) : SSet.{u})).ι ≫ m
      = i₁.hom ≫ (equivalenceCoreMap θ ≫
          (equivalenceCore (mapsOverSubcomplex base s
            (isBifunctorOfOperads F p q s) : SSet.{u})).ι) ≫ m := by
          simp only [Category.assoc]
    _ = i₁.hom ≫ (equivalenceCore (mapsOverSubcomplex r s (IsOperadMap r s) : SSet.{u})).ι ≫
          (θ ≫ m) := by
          rw [equivalenceCoreMap_ι, Category.assoc]
    _ = (i₁.hom ≫ (equivalenceCore (mapsOverSubcomplex r s (IsOperadMap r s) : SSet.{u})).ι ≫
          m') ≫ (pre φMO.hom.left.hom).app (naturalPreoperad s).obj.left.obj := by
          rw [hθ']; simp only [Category.assoc]
    _ = homInclusion (naturalPreoperad r) (naturalPreoperad s) ≫
          (pre φMO.hom.left.hom).app (naturalPreoperad s).obj.left.obj :=
          congrArg (· ≫ _) hi₁
    _ = precomp φMO (naturalPreoperad s) ≫ homInclusion srcMO (naturalPreoperad s) :=
          (precomp_comp_homInclusion φMO (naturalPreoperad s)).symm
    _ = (precomp φMO (naturalPreoperad s) ≫ i₂.hom) ≫
          (equivalenceCore (mapsOverSubcomplex base s
            (isBifunctorOfOperads F p q s) : SSet.{u})).ι ≫ m := by
          rw [Category.assoc, hi₂]

private theorem mapsOverPointwise_bifunctor_eq
    (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (hF : ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N'),
      IsInert f → IsInert g → IsInert (F.map (CategoryTheory.Prod.mkHom f g)))
    {P Q X : SSet.{u}} [P.Quasicategory] [Q.Quasicategory] [X.Quasicategory]
    (p : P ⟶ FinitePointed.nerve.{u}) (q : Q ⟶ FinitePointed.nerve.{u})
    (s : X ⟶ FinitePointed.nerve.{u}) (hs : HasInertLifts s) (K : SSet.{u}) :
    mapsOverSubcomplex ((p ⊗ₘ q) ≫ nerveProdComparison _ _ ≫ nerveMap F)
        (fiberwiseDiagrams.proj K s)
        (mapsOverPointwise K s (isBifunctorOfOperads F p q s)) =
      mapsOverSubcomplex ((p ⊗ₘ q) ≫ nerveProdComparison _ _ ≫ nerveMap F)
        (fiberwiseDiagrams.proj K s)
        (isBifunctorOfOperads F p q (fiberwiseDiagrams.proj K s)) := by
  let srcMO := preoperadProductOver F hF (naturalPreoperad p) (naturalPreoperad q)
  let base := (p ⊗ₘ q) ≫ nerveProdComparison _ _ ≫ nerveMap F
  let q' := fiberwiseDiagrams.proj K s
  refine congrArg (HigherToposTheory.fullSubcategory _) (funext fun g ↦ propext ?_)
  have hg : (overMappingSpaceVertexEquiv (Over.mk base) (Over.mk q')
      (HomotopyCategory.objEquiv g)).left ≫ q' = base :=
    Over.w (overMappingSpaceVertexEquiv (Over.mk base) (Over.mk q')
      (HomotopyCategory.objEquiv g))
  let E : ((Δ[1] : SSet.{u}) ⟶ P ⊗ Q) → Prop :=
    fun e ↦ ∃ α β, e = lift α β ∧ IsInertEdge p α ∧ IsInertEdge q β
  have hE : ∀ e, E e → e ≫ base ∈ inertEdges := by
    rintro _ ⟨α, β, rfl, hα, hβ⟩
    exact srcMO.property (lift α β)
      ((mem_marked_preoperadProductOver_iff F hF p q (lift α β)).2
        ⟨by simpa using hα, by simpa using hβ⟩)
  have hiff := inertMaps_fiberwiseDiagrams_iff (a := base) (E := E) hs hE hg
  refine Iff.trans ?_ (hiff.symm.trans ?_)
  · refine forall_congr' fun k ↦ and_congr_right fun _ ↦ ?_
    exact ⟨fun h _ ⟨α, β, he, hα, hβ⟩ ↦ he ▸ h α β hα hβ,
      fun h α β hα hβ ↦ h (lift α β) ⟨α, β, rfl, hα, hβ⟩⟩
  · refine and_congr_right fun _ ↦ ?_
    exact ⟨fun h α β hα hβ ↦ h (lift α β) ⟨α, β, rfl, hα, hβ⟩,
      fun h _ ⟨α, β, he, hα, hβ⟩ ↦ he ▸ h α β hα hβ⟩

private theorem mapsOverPointwise_isOperadMap_eq
    {R X : SSet.{u}} [X.Quasicategory]
    (r : R ⟶ FinitePointed.nerve.{u}) (s : X ⟶ FinitePointed.nerve.{u})
    (hs : HasInertLifts s) (K : SSet.{u}) :
    mapsOverSubcomplex r (fiberwiseDiagrams.proj K s) (mapsOverPointwise K s (IsOperadMap r s)) =
      mapsOverSubcomplex r (fiberwiseDiagrams.proj K s) (IsOperadMap r (fiberwiseDiagrams.proj K s)) := by
  let q' := fiberwiseDiagrams.proj K s
  refine congrArg (HigherToposTheory.fullSubcategory _) (funext fun g ↦ propext ?_)
  have hg : (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk q')
      (HomotopyCategory.objEquiv g)).left ≫ q' = r :=
    Over.w (overMappingSpaceVertexEquiv (Over.mk r) (Over.mk q')
      (HomotopyCategory.objEquiv g))
  exact (inertMaps_fiberwiseDiagrams_iff (a := r) (E := IsInertEdge r)
    hs (fun _ he ↦ he.1) hg).symm

/-- Characterization of tensor products of ∞-operads via the marked smash product of ∞-preoperads.
This combines the mapping-space criterion and the fibrant-replacement description of Higher
Algebra, Notation 2.2.5.5 and the following paragraph. -/
theorem preoperadSmash_tensorProduct_characterization
    (F : (FinitePointed.{u} × FinitePointed.{u}) ⥤ FinitePointed.{u})
    (hF : ∀ {M M' N N' : FinitePointed.{u}} (f : M ⟶ M') (g : N ⟶ N'),
      IsInert f → IsInert g → IsInert (F.map (CategoryTheory.Prod.mkHom f g)))
    {P Q : SSet.{u}} [P.Quasicategory] [Q.Quasicategory]
    (p : P ⟶ FinitePointed.nerve.{u}) (q : Q ⟶ FinitePointed.nerve.{u})
    (_hp : IsInfinityOperad p) (_hq : IsInfinityOperad q) :
    let smash := nerveProdComparison _ _ ≫ nerveMap F
    let source := MarkedSSetOver.mk ((naturalPreoperad p).obj.left ⊗ (naturalPreoperad q).obj.left)
      ((p ⊗ₘ q) ≫ smash)
    let base := (p ⊗ₘ q) ≫ smash
    let bifunctor {X : SSet.{u}} (s : X ⟶ FinitePointed.nerve.{u}) (g : P ⊗ Q ⟶ X) : Prop :=
      g ≫ s = base ∧ ∀ (α : (Δ[1] : SSet.{u}) ⟶ P) (β : (Δ[1] : SSet.{u}) ⟶ Q),
        IsInertEdge p α → IsInertEdge q β → IsInertEdge s (lift α β ≫ g)
    let BiFunc {X : SSet.{u}} (s : X ⟶ FinitePointed.nerve.{u}) :
        (overMappingSpace (Over.mk base) (Over.mk s)).Subcomplex :=
      mapsOverSubcomplex base s (bifunctor s)
    let precompSpec {T X : SSet.{u}} (t : T ⟶ FinitePointed.nerve.{u}) (f : P ⊗ Q ⟶ T)
        (s : X ⟶ FinitePointed.nerve.{u})
        (θ : (algebraSubcomplex t s : SSet.{u}) ⟶ (BiFunc s : SSet.{u})) : Prop :=
      θ ≫ (BiFunc s).ι ≫ pullback.fst _ _ =
        (algebraSubcomplex t s).ι ≫ pullback.fst _ _ ≫ (pre f).app X
    let exhibitsTensorProduct {T : SSet.{u}} (t : T ⟶ FinitePointed.nerve.{u})
        (f : P ⊗ Q ⟶ T) : Prop :=
      ∀ (X : SSet.{u}) [X.Quasicategory] (s : X ⟶ FinitePointed.nerve.{u}),
        IsInfinityOperad s → ∃ θ, precompSpec t f s θ ∧ categoricalEquivalences θ
    let weak {A B : MarkedSSetOver FinitePointed.nerve.{u}} (φ : A ⟶ B) : Prop :=
      ∀ (O : SSet.{u}) [O.Quasicategory] (o : O ⟶ FinitePointed.nerve.{u}), IsInfinityOperad o →
        simplicialGeometricWeakEquivalences (sharpMapOverPrecomp φ (naturalPreoperad o).obj)
    let fibrant (A : MarkedSSetOver FinitePointed.nerve.{u}) : Prop :=
      ∃ (O : SSet.{u}) (_ : O.Quasicategory) (o : O ⟶ FinitePointed.nerve.{u}),
        IsInfinityOperad o ∧ Nonempty (A ≅ (naturalPreoperad o).obj)
    markedEdgesIn inertEdges source ∧
    (∀ (R : SSet.{u}) [R.Quasicategory] (r : R ⟶ FinitePointed.nerve.{u}),
      IsInfinityOperad r → ∀ f : P ⊗ Q ⟶ R, bifunctor r f →
      ∃ φ : source ⟶ (naturalPreoperad r).obj, φ.left.hom = f ∧
        (exhibitsTensorProduct r f ↔ weak φ)) ∧
    ∀ (Z : MarkedSSetOver FinitePointed.nerve.{u}), markedEdgesIn inertEdges Z →
      ∀ φ : source ⟶ Z, weak φ ∧ fibrant Z ↔
        ∃ (R : SSet.{u}) (_ : R.Quasicategory) (r : R ⟶ FinitePointed.nerve.{u})
          (e : Z ≅ (naturalPreoperad r).obj), IsInfinityOperad r ∧
          bifunctor r (φ ≫ e.hom).left.hom ∧ exhibitsTensorProduct r (φ ≫ e.hom).left.hom := by
  intro smash source base bifunctor BiFunc precompSpec exhibitsTensorProduct weak fibrant
  let srcMO : MarkedOver inertEdges.{u} :=
    preoperadProductOver F hF (naturalPreoperad p) (naturalPreoperad q)
  have hsrc : markedEdgesIn inertEdges source := srcMO.property
  have hpart2 : ∀ (R : SSet.{u}) [R.Quasicategory] (r : R ⟶ FinitePointed.nerve.{u}),
      IsInfinityOperad r → ∀ f : P ⊗ Q ⟶ R, bifunctor r f →
      ∃ φ : source ⟶ (naturalPreoperad r).obj, φ.left.hom = f ∧
        (exhibitsTensorProduct r f ↔ weak φ) := by
    intro R _ r _hr f hf
    let φMO : srcMO ⟶ naturalPreoperad r := ObjectProperty.homMk (Over.homMk
      ⟨f, fun {e} he ↦ by
        obtain ⟨hα, hβ⟩ := (mem_marked_preoperadProductOver_iff F hF p q e).1 he
        rw [marked_naturalPreoperad r, ← lift_comp_fst_snd e]
        exact hf.2 _ _ hα hβ⟩
      (MarkedSSet.hom_ext hf.1))
    refine ⟨φMO.hom, rfl, ?_⟩
    constructor
    · intro hexh X _ s hs
      obtain ⟨θ, hθ, hcat⟩ := hexh X s hs
      let θ' : (mapsOverSubcomplex r s (IsOperadMap r s) : SSet.{u}) ⟶
          (mapsOverSubcomplex base s (isBifunctorOfOperads F p q s) : SSet.{u}) := θ
      obtain ⟨e⟩ := arrowIso_sharpMapOverPrecomp_equivalenceCoreMap F hF p q r s hs φMO rfl hθ
      have : InnerFibration s := (HigherToposTheory.innerFibration_nerve_iff_quasicategory s).2 ‹_›
      have : (mapsOverSubcomplex r s (IsOperadMap r s) : SSet.{u}).Quasicategory :=
        quasicategory_mapsOverSubcomplex r s (IsOperadMap r s)
      have : (mapsOverSubcomplex base s (isBifunctorOfOperads F p q s) : SSet.{u}).Quasicategory :=
        quasicategory_mapsOverSubcomplex base s (isBifunctorOfOperads F p q s)
      exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff e).2
        (HigherToposTheory.simplicialGeometricWeakEquivalences_of_homotopyInverse
          (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
            (f := θ') hcat))
    · intro hweak X _ s hs
      obtain ⟨θ, hθ⟩ := exists_precomp_bifunctor F p q r s hf
      refine ⟨θ, hθ, ?_⟩
      have : InnerFibration s := (HigherToposTheory.innerFibration_nerve_iff_quasicategory s).2 ‹_›
      refine (categoricalEquivalences_iff_mapsOverRestrictionCoreTests hf.1 hθ).2 fun K ↦ ?_
      obtain ⟨hQK, hOpK⟩ := hs.fiberwiseDiagrams_proj K
      let q' := fiberwiseDiagrams.proj K s
      let U := mapsOverPointwise K s (isBifunctorOfOperads F p q s)
      let V := mapsOverPointwise K s (IsOperadMap r s)
      have hU : mapsOverSubcomplex base q' U =
          mapsOverSubcomplex base q' (isBifunctorOfOperads F p q q') :=
        mapsOverPointwise_bifunctor_eq F hF p q s hs.1 K
      have hV : mapsOverSubcomplex r q' V = mapsOverSubcomplex r q' (IsOperadMap r q') :=
        mapsOverPointwise_isOperadMap_eq r s hs.1 K
      obtain ⟨ψ₀, hψ₀⟩ := exists_precomp_bifunctor F p q r q' hf
      have hweakK : simplicialGeometricWeakEquivalences
          (sharpMapOverPrecomp φMO.hom (naturalPreoperad q').obj) :=
        hweak (fiberwiseDiagrams K s) q' hOpK
      obtain ⟨eK⟩ := arrowIso_sharpMapOverPrecomp_equivalenceCoreMap F hF p q r q' hOpK φMO rfl hψ₀
      have hgeo : simplicialGeometricWeakEquivalences (equivalenceCoreMap ψ₀) :=
        (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff eK).1 hweakK
      have : InnerFibration q' := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q').2 ‹_›
      let eU : (mapsOverSubcomplex base q' U : SSet.{u}) ≅
          (mapsOverSubcomplex base q' (isBifunctorOfOperads F p q q') : SSet.{u}) :=
        eqToIso (congrArg (fun S : (overMappingSpace (Over.mk base) (Over.mk q')).Subcomplex ↦
          (S : SSet.{u})) hU)
      let eV : (mapsOverSubcomplex r q' V : SSet.{u}) ≅
          (mapsOverSubcomplex r q' (IsOperadMap r q') : SSet.{u}) :=
        eqToIso (congrArg (fun S : (overMappingSpace (Over.mk r) (Over.mk q')).Subcomplex ↦
          (S : SSet.{u})) hV)
      refine ⟨eV.hom ≫ ψ₀ ≫ eU.inv, ?_, ?_⟩
      · have hιU : eU.inv ≫ mapsOverInclusion base q' U =
            mapsOverInclusion base q' (isBifunctorOfOperads F p q q') := by
          simp only [eU, mapsOverInclusion, ← Category.assoc, eqToIso_subcomplex_inv_ι hU]
        have hιV : eV.hom ≫ mapsOverInclusion r q' (IsOperadMap r q') =
            mapsOverInclusion r q' V := by
          simp only [eV, mapsOverInclusion, ← Category.assoc, eqToIso_subcomplex_ι hV]
        calc
          (eV.hom ≫ ψ₀ ≫ eU.inv) ≫ mapsOverInclusion base q' U
            = eV.hom ≫ ψ₀ ≫ (eU.inv ≫ mapsOverInclusion base q' U) := by
                simp only [Category.assoc]
          _ = eV.hom ≫ (ψ₀ ≫ mapsOverInclusion base q' (isBifunctorOfOperads F p q q')) := by
                rw [hιU]
          _ = (eV.hom ≫ mapsOverInclusion r q' (IsOperadMap r q')) ≫
                (pre f).app (fiberwiseDiagrams K s) := by
                rw [hψ₀, Category.assoc]
          _ = mapsOverInclusion r q' V ≫ (pre f).app (fiberwiseDiagrams K s) := by
                rw [hιV]
      · have hsq : Arrow.mk (eV.hom ≫ ψ₀ ≫ eU.inv) ≅ Arrow.mk ψ₀ :=
          Arrow.isoMk eV eU (by
            change eV.hom ≫ ψ₀ = (eV.hom ≫ ψ₀ ≫ eU.inv) ≫ eU.hom
            rw [Category.assoc, Category.assoc, eU.inv_hom_id]
            exact congrArg (eV.hom ≫ ·) (Category.comp_id ψ₀).symm)
        have : (mapsOverSubcomplex r q' V : SSet.{u}).Quasicategory :=
          quasicategory_mapsOverSubcomplex r q' V
        have : (mapsOverSubcomplex base q' U : SSet.{u}).Quasicategory :=
          quasicategory_mapsOverSubcomplex base q' U
        have : (equivalenceCore (mapsOverSubcomplex r q' V : SSet.{u}) : SSet.{u}).KanComplex :=
          kanComplex_equivalenceCore _
        have : (equivalenceCore (mapsOverSubcomplex base q' U : SSet.{u}) : SSet.{u}).KanComplex :=
          kanComplex_equivalenceCore _
        refine (homotopyInverse_iff_geometricWeakEquivalence _).2 ?_
        exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
          (equivalenceCoreFunctor.mapArrow.mapIso hsq)).2 hgeo
  refine ⟨hsrc, hpart2, fun Z _hZ φ ↦ ?_⟩
  constructor
  · rintro ⟨hweak, R, _, r, hr, ⟨e⟩⟩
    have hbf : bifunctor r (φ ≫ e.hom).left.hom := by
      refine ⟨congrArg MarkedSSet.Hom.hom (Over.w (φ ≫ e.hom)), fun α β hα hβ ↦ ?_⟩
      have hmem : lift α β ∈ srcMO.obj.left.marked :=
        (mem_marked_preoperadProductOver_iff F hF p q (lift α β)).2
          ⟨by simpa using hα, by simpa using hβ⟩
      exact (marked_naturalPreoperad r).le ((φ ≫ e.hom).left.map_mem hmem)
    obtain ⟨φ', hφ', hiff⟩ := hpart2 R r hr (φ ≫ e.hom).left.hom hbf
    have heq : φ' = φ ≫ e.hom := Over.OverMorphism.ext (MarkedSSet.hom_ext hφ')
    refine ⟨R, ‹_›, r, e, hr, hbf, hiff.2 fun O _ o ho ↦ ?_⟩
    rw [heq]
    exact (sharpMapOverPrecomp_comp_iso_iff φ e (naturalPreoperad o).obj).2 (hweak O o ho)
  · rintro ⟨R, _, r, e, hr, hbf, hexh⟩
    refine ⟨fun O _ o ho ↦ ?_, ⟨R, ‹_›, r, hr, ⟨e⟩⟩⟩
    obtain ⟨φ', hφ', hiff⟩ := hpart2 R r hr (φ ≫ e.hom).left.hom hbf
    have heq : φ' = φ ≫ e.hom := Over.OverMorphism.ext (MarkedSSet.hom_ext hφ')
    exact (sharpMapOverPrecomp_comp_iso_iff φ e (naturalPreoperad o).obj).1
      (heq ▸ hiff.1 hexh O o ho)

end SmashCharacterization

end HigherAlgebra.Operad
