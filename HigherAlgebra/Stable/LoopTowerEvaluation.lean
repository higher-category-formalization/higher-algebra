module

public import HigherAlgebra.Limits.EndofunctorTower
public import HigherAlgebra.Pointed.LoopTower
public import HigherAlgebra.Stable.ExactFunctor
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.Exactness
import HigherAlgebra.Excision.LoopComparison
import HigherAlgebra.Limits.TowerProjection
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import all HigherAlgebra.Stable.LoopTowerComparison
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

/-!
# Evaluating the loop tower on stable sources

In [Higher Algebra, 1.4.2.24, p. 149](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=149),
postcomposition with loops acts invertibly on left exact functors out of a stable source.
The tower comparison then gives strict lifts through every level projection. When the tower
is stable, these tests identify it over the original category with any stable category
having the same universal property.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Stable HigherAlgebra.Excision HigherAlgebra.Limits
open HigherAlgebra.Limits.EndofunctorTower
open LeanFormalizations.Quasicategories
  (IsPointed categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open SSet.HomotopyCategory (mk objEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-- Each projection of the loop tower induces a trivial Kan fibration on left exact
functors from a stable source. This assertion does not require stability of the tower. -/
public theorem trivialKanFibrations_leftExact_loopTower
    {D C : SSet.{u}} [D.Quasicategory] [C.Quasicategory]
    (hd : IsStable D) (hc : IsPointed C)
    (lim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), ∃ q : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q)
    {t : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (ht : IsLoopSection t) (n : ℕ) :
    let L (X : SSet.{u}) := fullSubcategory ((ihom D).obj X) fun x =>
      IsLeftExact ((functionSpaceVertexEquiv D X).symm (objEquiv x))
    ∃ θ : (L (tower (loopFunctor t)) : SSet.{u}) ⟶ (L C : SSet.{u}),
      θ ≫ (L C).ι =
        (L (tower (loopFunctor t))).ι ≫ (ihom D).map (level (loopFunctor t) n) ∧
      trivialKanFibrations θ := by
  intro L
  have pull : AdmitsPullbacks C := fun p => lim _ p
  obtain ⟨l, hl, hlevels⟩ :
      ∃ l : (L C : SSet.{u}) ⟶ (L C : SSet.{u}),
        l ≫ (L C).ι = (L C).ι ≫ (ihom D).map (loopFunctor t) ∧
        ∀ k : ℕ, trivialKanFibrations (level l k) := by
    have h : L C = reducedExcisiveFunctors D C := by
      ext m σ
      exact (forall_congr' fun v =>
        ((reduced_excisive_iff_preservesFiniteLimits hd).trans
          (preservesFiniteLimits_iff_isLeftExact hd)).symm.trans and_comm).trans forall_and
    rw [h]
    let R := (reducedExcisiveFunctors D C : SSet.{u})
    let : R.Quasicategory := quasicategory_reducedExcisiveFunctors D C
    obtain ⟨s, hs⟩ := exists_isSuspensionSection hd.1 hd.hasCofiber
    have push := ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts D).mp
      hd.admitsFiniteColimits).2
    obtain ⟨T, l, _, hl, hTl, _, hT⟩ := preSuspension_postLoop hd.1 push hc pull hs ht
    change R ⟶ R at T l
    have he : categoricalEquivalences l := by
      apply SSet.categoricalEquivalences.of_precomp T l
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).mp hT)
      exact (HigherToposTheory.categoricalEquivalences_iff_of_areHomotopic hTl).mpr
        (SSet.categoricalEquivalences.of_isIso _)
    have hzero : trivialKanFibrations (level l 0) := by
      let Y : ℕᵒᵖ ⥤ SSet.{u} := Functor.ofOpSequence (X := fun _ => R) (fun _ => l)
      let : ∀ k, (Y.obj (op k)).Quasicategory := fun _ => inferInstanceAs R.Quasicategory
      apply trivialKanFibrations_towerHead Y
      intro k
      have e : Y.map (homOfLE (Nat.le_succ k)).op = l :=
        Functor.ofOpSequence_map_homOfLE_succ (X := fun _ => R) (fun _ => l) k
      rwa [e]
    obtain ⟨r, hr, hshift, _⟩ := exists_shift l
    refine ⟨l, hl, ?_⟩
    intro k
    induction k with
    | zero => exact hzero
    | succ k ih =>
      rw [← hshift k]
      exact trivialKanFibrations.comp_mem _ _ hr ih
  obtain ⟨i, hi⟩ := leftExactFunctorTowerIso (loopFunctor t) hd
    (fun K _ => (ht.limitDiagrams_loopTower hc pull (lim K)).2) l hl
  exact ⟨i.hom ≫ level l n, hi n,
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _) (hlevels n)⟩

local notation "LexFun" => TowerComparison.LexFun

noncomputable section

private abbrev Tests (D : SSet.{u}) {X C : SSet.{u}} (p : X ⟶ C) : Prop :=
  ∃ θ : (LexFun D X : SSet.{u}) ⟶ (LexFun D C : SSet.{u}),
    θ ≫ (LexFun D C).ι = (LexFun D X).ι ≫ (ihom D).map p ∧
    SimplicialMap.IsCategoricalEquivalence θ

variable {D X C : SSet.{u}} [X.Quasicategory] [C.Quasicategory]

private def vertex {f : D ⟶ X} (hf : IsLeftExact f) : (LexFun D X : SSet.{u}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ _ f, (mem_fullSubcategory_obj_zero _ _).mpr
    (by change IsLeftExact ((functionSpaceVertexEquiv D X).symm (functionSpaceVertexEquiv D X f))
        rwa [Equiv.symm_apply_apply])⟩

private theorem lift_lex {p : X ⟶ C} (h : Tests D p) {g : D ⟶ C} (hg : IsLeftExact g) :
    ∃ f : D ⟶ X, IsLeftExact f ∧ AreHomotopic (f ≫ p) g := by
  let : ((ihom D).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom D).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (LexFun D X : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (LexFun D C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨θ, w, e⟩ := h
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
    categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse] at e
  let : (mapHomotopyCategory θ).EssSurj := e.1
  let F := mapHomotopyCategory θ
  let x := objEquiv (F.objPreimage (mk (vertex hg)))
  have i := (mapHomotopyCategory (LexFun D C).ι).mapIso
    (F.objObjPreimageIso (mk (vertex hg)))
  change mk ((θ ≫ (LexFun D C).ι).app (op ⦋0⦌) x) ≅ mk (functionSpaceVertexEquiv D C g) at i
  let f := (functionSpaceVertexEquiv D X).symm x.val
  have hf : IsLeftExact f := (mem_fullSubcategory_obj_zero _ _).mp x.property
  refine ⟨f, hf, (areHomotopic_iff_nonempty_iso _ _).mpr ⟨?_⟩⟩
  rw [w] at i
  rw [← functionSpaceVertexEquiv_post, show functionSpaceVertexEquiv D X f = x.val from
    Equiv.apply_symm_apply _ _]
  exact i

private theorem cancel_lex {p : X ⟶ C} (h : Tests D p) {f g : D ⟶ X}
    (hf : IsLeftExact f) (hg : IsLeftExact g) (he : AreHomotopic (f ≫ p) (g ≫ p)) :
    AreHomotopic f g := by
  let : ((ihom D).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom D).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (LexFun D X : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (LexFun D C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨θ, w, e⟩ := h
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
    categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse,
    ← SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
    at e
  have j : SimplicialMap.IsFullyFaithful (LexFun D C).ι := isFullyFaithful_fullSubcategory_ι _
  obtain ⟨i⟩ := (areHomotopic_iff_nonempty_iso _ _).mp he
  have k : mk ((θ ≫ (LexFun D C).ι).app (op ⦋0⦌) (vertex hf)) ≅
      mk ((θ ≫ (LexFun D C).ι).app (op ⦋0⦌) (vertex hg)) := by
    rw [w]
    rw [← functionSpaceVertexEquiv_post, ← functionSpaceVertexEquiv_post] at i
    exact i
  have l : (mapHomotopyCategory θ).obj (mk (vertex hf)) ≅
      (mapHomotopyCategory θ).obj (mk (vertex hg)) := j.ordinary.some.preimageIso k
  exact (areHomotopic_iff_nonempty_iso _ _).mpr
    ⟨(mapHomotopyCategory (LexFun D X).ι).mapIso (e.2.ordinary.some.preimageIso l)⟩

omit [C.Quasicategory] in
private theorem lex_of_tests {p : X ⟶ C} (h : Tests X p) :
    IsLeftExact p := by
  obtain ⟨θ, w, _⟩ := h
  let x := vertex (LeftExactInfinityCategories.isLeftExact_id X)
  let y := θ.app (op ⦋0⦌) x
  have hy : IsLeftExact ((functionSpaceVertexEquiv X C).symm y.val) :=
    (mem_fullSubcategory_obj_zero _ _).mp y.property
  have he : y.val = functionSpaceVertexEquiv X C p := by
    change (θ ≫ (LexFun X C).ι).app (op ⦋0⦌) x = _
    rw [w]
    change ((ihom X).map p).app (op ⦋0⦌) (functionSpaceVertexEquiv X X (𝟙 X)) = _
    rw [functionSpaceVertexEquiv_post, Category.id_comp]
  rwa [he, Equiv.symm_apply_apply] at hy

end

/-- A stable category whose left exact functors from stable sources are classified by
postcomposition with `p` is equivalent to the stable loop tower. The equivalence can
be chosen to recover `p` strictly at any prescribed level. -/
public theorem exists_categoricalEquivalence_loopTower_over
    {X C : SSet.{u}} [X.Quasicategory] [C.Quasicategory]
    (hx : IsStable X) (hc : IsPointed C)
    (lim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), ∃ q : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q)
    {t : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (ht : IsLoopSection t)
    (hs : IsStable (tower (loopFunctor t))) (p : X ⟶ C)
    (hp : ∀ (D : SSet.{u}) [D.Quasicategory], IsStable D →
      let L (Y : SSet.{u}) := fullSubcategory ((ihom D).obj Y) fun x =>
        IsLeftExact ((functionSpaceVertexEquiv D Y).symm (objEquiv x))
      ∃ θ : (L X : SSet.{u}) ⟶ (L C : SSet.{u}),
        θ ≫ (L C).ι = (L X).ι ≫ (ihom D).map p ∧ SimplicialMap.IsCategoricalEquivalence θ)
    (n : ℕ) :
    ∃ e : X ⟶ tower (loopFunctor t), SimplicialMap.IsCategoricalEquivalence e ∧
      e ≫ level (loopFunctor t) n = p := by
  -- The projection must be the prescribed map, even before passing to homotopy.
  let T := tower (loopFunctor t)
  let q : T ⟶ C := level (loopFunctor t) n
  let Y := Functor.ofOpSequence (X := fun _ => C) (fun _ => loopFunctor t)
  let : ∀ k, (Y.obj (op k)).Quasicategory := fun _ => inferInstanceAs C.Quasicategory
  let : T.Quasicategory := quasicategory_towerHomotopyEqualizer Y
  have hpX : Tests X p := hp X hx
  have hpLex : IsLeftExact p := lex_of_tests hpX
  obtain ⟨θ, w, hθ⟩ := trivialKanFibrations_leftExact_loopTower hx hc lim ht n
  change θ ≫ (LexFun X C).ι = (LexFun X T).ι ≫ (ihom X).map q at w
  obtain ⟨s, h_s⟩ := exists_section_of_trivialKanFibrations hθ
  let x := s.app (op ⦋0⦌) (vertex hpLex)
  let e := (functionSpaceVertexEquiv X T).symm x.val
  have he : IsLeftExact e := (mem_fullSubcategory_obj_zero _ _).mp x.property
  have heq : e ≫ q = p := by
    apply (functionSpaceVertexEquiv X C).injective
    rw [← functionSpaceVertexEquiv_post,
      show functionSpaceVertexEquiv X T e = x.val from Equiv.apply_symm_apply _ _]
    change ((LexFun X T).ι ≫ (ihom X).map q).app (op ⦋0⦌) x = _
    rw [← w]
    change ((s ≫ θ) ≫ (LexFun X C).ι).app (op ⦋0⦌) (vertex hpLex) = _
    rewrite [h_s, Category.id_comp]
    rfl
  have hqT : Tests T q := by
    obtain ⟨φ, v, hφ⟩ := trivialKanFibrations_leftExact_loopTower hs hc lim ht n
    refine ⟨φ, v, ?_⟩
    rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
    rw [trivialKanFibrations, ← SSet.rlp_monomorphisms] at hφ
    exact SSet.categoricalEquivalence_of_rlp_monomorphisms hφ
  -- The reverse lift only needs to commute up to homotopy.
  obtain ⟨g, hg, b⟩ := lift_lex (hp T hs) (lex_of_tests hqT)
  have eg : AreHomotopic (e ≫ g) (𝟙 X) := by
    apply cancel_lex hpX (LeftExactInfinityCategories.isLeftExact_comp he hg)
      (LeftExactInfinityCategories.isLeftExact_id X)
    simpa only [Category.assoc, Category.id_comp, heq] using b.comp_left e
  have ge : AreHomotopic (g ≫ e) (𝟙 T) := by
    apply cancel_lex hqT (LeftExactInfinityCategories.isLeftExact_comp hg he)
      (LeftExactInfinityCategories.isLeftExact_id T)
    simpa only [Category.assoc, Category.id_comp, heq] using b
  refine ⟨e, ?_, heq⟩
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
    SSet.categoricalEquivalences_iff_exists_inverse]
  exact ⟨g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp eg,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp ge⟩

end HigherAlgebra.Stable
