module

public import HASpec.Ch03.S01.S03.I002
-- The private theorems `orderedConcatenation_isEnvelopeTensor` and
-- `envelopeWeak_iff_restrictedComparison` describe operadic colimits with the monoidal envelope.
import all HABook.Ch03.S01.S01.I020
-- The private theorem `indexedConcat_exact` compares the two forms of a strict concatenation.
import all HABook.Ch03.S02.S01.I008
import HigherAlgebra.Monoidal.RelativeTensorFunctor.ConcatenationCriterion
import HigherAlgebra.Monoidal.RelativeTensorFunctor.WeakColimitComparison
import HigherAlgebra.Monoidal.RelativeTensorFunctor.WeakColimitInvariance
import HigherAlgebra.Operad.FreeAlgebras.UniversalProperty

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherAlgebra.Monoidal.RelativeTensorFunctor
open HigherAlgebra.Operad (ConcatenatesOperadicColimits IsInfinityOperad IsOperadFibration)
open HigherAlgebra.Operad.OrderedBinary (pairToFinTwo)
open HigherAlgebra.Operad.StrictConcatenation (IsConcat actSub exists_isConcat)
open HigherAlgebra.RelativeSlices
open HigherToposTheory (AreHomotopic fullSubcategory relativeSimplicialUndercategory
  simplicialUndercategoryProjection simplicialUndercategoryRelativeComparison trivialKanFibrations)
open LeanFormalizations.Quasicategories (simplicialJoin simplicialJoinBifunctor simplicialJoinInl)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HABook

section Criteria

variable {O C K X : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O}

/-- The fiber over the one-point set. -/
private noncomputable abbrev fiberOne (p : X ⟶ FinitePointed.nerve.{u}) : SSet.{u} :=
  pullback p (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) :
    (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve.{u})

/-- The inclusion of the fiber over the one-point set into the active part. -/
private noncomputable abbrev fiberToAct (p : X ⟶ FinitePointed.nerve.{u}) :
    fiberOne p ⟶ (actSub p : SSet.{u}) :=
  Subcomplex.lift (pullback.fst _ _)
    (range_le_activeSub_of_const (pullback.condition.trans (SSet.comp_const _ _)))

/-- The map between the fibers over the one-point set. -/
private noncomputable abbrev fiberMap (r : O ⟶ FinitePointed.nerve.{u}) (q : C ⟶ O) :
    fiberOne (q ≫ r) ⟶ fiberOne r :=
  pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

private theorem fiberMap_fiberToAct {qA : (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub r : SSet.{u})}
    (hqA : qA ≫ (actSub r).ι = (actSub (q ≫ r)).ι ≫ q) :
    fiberMap r q ≫ fiberToAct r = fiberToAct (q ≫ r) ≫ qA := by
  rw [← cancel_mono (actSub r).ι, Category.assoc, Category.assoc, hqA, Subcomplex.lift_ι,
    ← Category.assoc, Subcomplex.lift_ι]
  exact pullback.lift_fst _ _ _

/-- Weak operadic colimits in terms of the undercategories along the fibers over the one-point
set. -/
private theorem weak_iff_along {qA : (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub r : SSet.{u})}
    (hqA : qA ≫ (actSub r).ι = (actSub (q ≫ r)).ι ≫ q)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (actSub (q ≫ r) : SSet.{u}))
    {c' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (activeSubcomplex (q ≫ r) : SSet.{u})}
    (hc : c' ≫ (activeSubcomplex (q ≫ r)).ι = c ≫ (actSub (q ≫ r)).ι) :
    trivialKanFibrations (underAlongComparison (fiberMap_fiberToAct hqA)
      (simplicialJoinInl K Δ[0]) c rfl rfl rfl rfl) ↔ isWeakOperadicColimit r q c' := by
  refine trivialKanFibrations_underAlongComparison_iff_isWeakOperadicColimit
    (activeSubcomplex_eq_actSub _).symm (activeSubcomplex_eq_actSub _).symm hqA _
    (fun {T} t ↦ ⟨?_, fun h ↦ ?_⟩) c hc rfl rfl rfl rfl
  · rintro ⟨c, rfl⟩
    exact congrArg (c ≫ ·) pullback.condition
  · have hl := (Category.assoc _ _ _).trans h
    exact ⟨pullback.lift _ (stdSimplex.isTerminalObj₀.from T) hl,
      (cancel_mono (actSub (q ≫ r)).ι).1 (by
        rw [Category.assoc, Subcomplex.lift_ι]; exact pullback.lift_fst _ _ _)⟩

end Criteria

/-- Higher Algebra 3.1.1.8 in terms of the library predicates. -/
private theorem concatenatesOperadicColimits {O C : SSet.{u}} [O.Quasicategory]
    [C.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} (hr : IsInfinityOperad r)
    (hp : IsInfinityOperad (q ≫ r)) (hq : IsOperadFibration (q ≫ r) r q) :
    ConcatenatesOperadicColimits r q := by
  have : InnerFibration q :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  intro n K c hc F hF
  obtain ⟨G, hG, hw⟩ := (operadicColimitConcatenation O C r q hr hp hq n K
    (fun i ↦ c i ≫ (activeSubcomplexIso (q ≫ r)).hom) fun i ↦ by
      obtain ⟨F, hF⟩ := exists_isConcat hp 2
      exact ⟨F, (indexedConcat_exact 2 (q ≫ r) F).2 hF, fun y ↦
        (weak_iff_along (Subcomplex.lift_ι _ _) _ rfl).2
          ((hc i).isWeakOperadicColimit_concat hp hF y)⟩).2 F
    ((indexedConcat_exact n (q ≫ r) F).2 hF)
  exact isOperadicColimit_of_isWeakOperadicColimit_concat hp ((indexedConcat_exact 2 _ G).1 hG)
    fun y ↦ (weak_iff_along (Subcomplex.lift_ι _ _) _ rfl).1 (hw y)

/-- Operadic colimits in the form of Higher Algebra 3.1.3.2, for a tensor functor which is
homotopic to a strict concatenation. -/
private theorem isOperadicColimit_of_homotopic {O C K : SSet.{u}} [O.Quasicategory]
    [C.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {q : C ⟶ O} [InnerFibration q]
    (hp : IsInfinityOperad (q ≫ r)) {qA : (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub r : SSet.{u})}
    (hqA : qA ≫ (actSub r).ι = (actSub (q ≫ r)).ι ≫ q)
    {F : (∏ᶜ fun _ : Fin 2 ↦ (actSub (q ≫ r) : SSet.{u})) ⟶ (actSub (q ≫ r) : SSet.{u})}
    (hF : IsConcat 2 (q ≫ r) F)
    {G : (actSub (q ≫ r) : SSet.{u}) ⊗ (actSub (q ≫ r) : SSet.{u}) ⟶ (actSub (q ≫ r) : SSet.{u})}
    (hG : AreHomotopic G (pairToFinTwo _ ≫ F))
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (actSub (q ≫ r) : SSet.{u}))
    (hc : ∀ y : (actSub (q ≫ r) : SSet.{u}) _⦋0⦌,
      let d := c ≫ lift (𝟙 (actSub (q ≫ r) : SSet.{u})) (SSet.const y) ≫ G
      trivialKanFibrations (pullback.snd
        (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) d qA)
        (fullSubcategory (relativeSimplicialUndercategory (simplicialJoinInl K Δ[0]) d qA)
          fun x ↦ (q ≫ r).app (op ⦋0⦌) ((actSub (q ≫ r)).ι.app (op ⦋0⦌)
            ((pullback.fst _ _ ≫ simplicialUndercategoryProjection
              (simplicialJoinInl K Δ[0] ≫ d)).app (op ⦋0⦌) (HomotopyCategory.objEquiv x))) =
                ComposableArrows.mk₀ (FinitePointed.obj 1)).ι)) :
    isOperadicColimit r q (c ≫ (activeSubcomplexIso (q ≫ r)).inv) := by
  refine isOperadicColimit_of_isWeakOperadicColimit_concat hp hF fun y ↦ ?_
  let d := c ≫ lift (𝟙 (actSub (q ≫ r) : SSet.{u})) (SSet.const y) ≫ G
  have h := (weak_iff_along hqA d (c' := d ≫ (activeSubcomplexIso (q ≫ r)).inv)
    (by simp only [Category.assoc, activeSubcomplexIso_inv_ι])).1
      ((Operad.ActiveFiberComparison.trivialKanFibrations_targets_iff _ (fiberMap_fiberToAct hqA)
        _ _).2 ((envelopeWeak_iff_restrictedComparison _ d qA _ (Subcomplex.lift_ι _ _)).1 (hc y)))
  refine (isWeakOperadicColimit_iff_of_areHomotopic ?_).1 h
  have e : lift (𝟙 _) (SSet.const y) ≫ pairToFinTwo (actSub (q ≫ r) : SSet.{u}) =
      Pi.lift (fun i : Fin 2 ↦ if i = 0 then 𝟙 _ else SSet.const y) := by
    exact Operad.OrderedBinary.lift_const_pairToFinTwo _ y
  have h' := (hG.comp_left (c ≫ lift (𝟙 _) (SSet.const y))).comp_right (actSub (q ≫ r)).ι
  simpa only [d, Category.assoc, activeSubcomplexIso_inv_ι, Iso.inv_hom_id_assoc,
    reassoc_of% e] using h'

section Restriction

open HigherAlgebra.Operad HigherAlgebra.Quasicategory HigherToposTheory

/-- Composition with a map of ∞-operads `i : A ⟶ B` over `O` takes algebras to algebras. -/
private theorem exists_algebra_restriction {A B C O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}}
    {q : C ⟶ O} {i : A ⟶ B} {j : B ⟶ O}
    (hi : HigherAlgebra.Operad.IsOperadMap ((i ≫ j) ≫ r) (j ≫ r) i) :
    ∃ θ : (relativeAlgebraSubcomplex r j q : SSet.{u}) ⟶
        (relativeAlgebraSubcomplex r (i ≫ j) q : SSet.{u}),
      θ ≫ (relativeAlgebraSubcomplex r (i ≫ j) q).ι =
        (relativeAlgebraSubcomplex r j q).ι ≫ sectionSpaceRestrictTo q i rfl := by
  refine ⟨Subcomplex.lift _ (range_le_fullSubcategory_of_vertices _ _ fun F ↦ ?_),
    Subcomplex.lift_ι _ _⟩
  obtain ⟨h, hh, e⟩ := exists_sectionSpacePoint_eq (q := q) (g := j) F.1
  have hF : HigherAlgebra.Operad.IsOperadMap (j ≫ r) (q ≫ r)
      (overMappingSpaceVertexEquiv (Over.mk j) (Over.mk q) F.1).left := by
    rw [← functionSpaceVertexEquiv_symm_mapsOverInclusion
      (Q := HigherAlgebra.Operad.IsOperadMap (j ≫ r) (q ≫ r)) F]
    exact prop_of_mapsOverSubcomplex (Q := HigherAlgebra.Operad.IsOperadMap (j ≫ r) (q ≫ r)) F
  rw [← e, vertexEquiv_sectionSpacePoint] at hF
  change HigherAlgebra.Operad.IsOperadMap _ _ (overMappingSpaceVertexEquiv (Over.mk (i ≫ j))
    (Over.mk q) ((sectionSpaceRestrictTo q i rfl).app (op ⦋0⦌) F.1)).left
  rw [← e, sectionSpaceRestrictTo_sectionSpacePoint i rfl hh (by rw [Category.assoc, hh]) rfl,
    vertexEquiv_sectionSpacePoint]
  exact hi.comp hF

end Restriction

/-- Higher Algebra 3.1.3.2. -/
public theorem freeAlgebraUniversalProperty : HASpec.freeAlgebraUniversalProperty.{u} := by
  delta HASpec.freeAlgebraUniversalProperty
  intro inert active ρ β isInfinityOperad inertEdge activeEdge isOperadMap isOperadFibration vertex
    one actSub' actMap ActFin isOplus isWeakOperadicColimit' isOperadicColimit' Fun map AlgOver
    O C A B _ _ _ _ r sC sA sB q i j hr hp hA hB hq hi hj AlgB AlgA qAct iAct jAct
  obtain rfl : q ≫ r = sC := hq.1.1
  have hr' : IsInfinityOperad r := hr
  have hp' : IsInfinityOperad (q ≫ r) := hp
  have hq' : IsOperadFibration (q ≫ r) r q := hq
  have hqi : InnerFibration q :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hq'.2
  have hqA : qAct ≫ (actSub r).ι = (actSub (q ≫ r)).ι ≫ q := Subcomplex.lift_ι _ _
  obtain ⟨F, hF⟩ := exists_isConcat hp' 2
  have hG (G) (hG : isOplus (q ≫ r) G) : AreHomotopic G (pairToFinTwo _ ≫ F) := by
    obtain ⟨e, he, -, huniq, -⟩ := activeSymmetricMonoidalSum C (q ≫ r) hp
    obtain ⟨e₁, he₁, hG₁⟩ := hG
    obtain ⟨e₂, he₂, hG₂⟩ := orderedConcatenation_isEnvelopeTensor hp'
      (F := pairToFinTwo _ ≫ F) (by
        rwa [← Category.assoc, Operad.OrderedBinary.finTwoToPair_pairToFinTwo, Category.id_comp])
    obtain rfl : e₁ = e := Iso.ext ((cancel_mono (actSub (q ≫ r)).ι).1 (he₁.trans he.symm))
    obtain rfl : e₂ = e₁ := Iso.ext ((cancel_mono (actSub (q ≫ r)).ι).1 (he₂.trans he₁.symm))
    obtain ⟨P, L, hP, ⟨H, h₀, h₁, h₂, h₃⟩, h⟩ := hG₂
    refine huniq _ _ hG₁ ⟨P, L, fun i ↦ ?_, ⟨H, h₀, h₁, h₂, h₃⟩, h⟩
    obtain ⟨H, h₀, h₁, h₂, h₃⟩ := hP i
    exact ⟨H, h₀, h₁, h₂, h₃⟩
  have hcolim {K : SSet.{u}} (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (actSub' (q ≫ r) : SSet.{u}))
      (hc : isOperadicColimit' rfl c) :
      isOperadicColimit r q (c ≫ (activeSubcomplexIso (q ≫ r)).inv) := by
    obtain ⟨G, hG', hc⟩ := hc
    exact isOperadicColimit_of_homotopic hp' hqA hF (hG G hG') c hc
  clear_value isOperadicColimit'
  have hi' : HigherAlgebra.Operad.IsOperadMap sA sB i := hi
  have hj' : HigherAlgebra.Operad.IsOperadMap sB r j := hj
  obtain ⟨θ, hθ⟩ := exists_algebra_restriction (r := r) (q := q) (i := i)
    (j := j) (by rwa [Category.assoc, hj'.1, hi'.1])
  refine ⟨hq'.quasicategory_relativeAlgebraSubcomplex (α := i ≫ j), θ, ?_, ?_⟩
  · refine (congrArg (· ≫ pullback.fst _ _) hθ).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (AlgB.ι ≫ ·)
      (HigherToposTheory.sectionSpaceRestrictTo_fst q i rfl))
  intro F₀ F' f mapF'Act η isFree hfree F''
  have := hq'.quasicategory_relativeAlgebraSubcomplex (α := i ≫ j)
  refine Operad.hasSimplicialHomotopyInverse_of_exhibitsFreeAlgebra (pA := sA) (p := sB)
    (g := iAct) hA hB hr' hp' hq' (concatenatesOperadicColimits hr' hp' hq') hi' hj'
    (Subcomplex.lift_ι _ _) hθ f ?_ F''
  have hι : mapF'Act ≫ (actSub (q ≫ r)).ι = (actSub sB).ι ≫ map F'.1 := Subcomplex.lift_ι _ _
  have hj₁ : jAct ≫ (actSub r).ι = (actSub sB).ι ≫ j := Subcomplex.lift_ι _ _
  intro b hb K k
  obtain ⟨G, h₁, h₂, h₃, h₄, h₅⟩ := hfree b hb
  refine ⟨G ≫ (actSub (q ≫ r)).ι, _, h₁, ?_, ?_, ?_, ?_, hcolim _ h₅⟩
  · exact (congrArg (· ≫ (actSub (q ≫ r)).ι) h₂).trans
      ((congrArg (· ≫ (actSub (q ≫ r)).ι) (SSet.const_comp b mapF'Act).symm).trans
        (congrArg (SSet.const b ≫ ·) hι))
  · exact (congrArg (· ≫ (actSub (q ≫ r)).ι) h₃).trans (congrArg (k ≫ ·) hι)
  · refine (congrArg (G ≫ ·) hqA).symm.trans ((congrArg (· ≫ (actSub r).ι) h₄).trans ?_)
    exact congrArg (fun l ↦ HigherToposTheory.simplicialJoinBifunctor.map (fst K _ ×ₘ 𝟙 _) ≫
      k ≫ l) hj₁
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (activeSubcomplexIso_inv_ι _)).trans (Category.assoc _ _ _))

end HABook
