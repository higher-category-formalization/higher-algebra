module

public import HASpec.Ch02.S04.S03.I007
import HigherAlgebra.Operad.CocartesianOperadAlgebras
import HigherAlgebra.Operad.CoproductDiagramOperad
import HigherAlgebra.Operad.FiberProducts
import HigherAlgebra.Quasicategory.FiberwiseEquivalence
import HigherAlgebra.Quasicategory.NerveFiberMap
import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
import LeanFormalizations.Quasicategories.BoundaryFactorization
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

open CategoryTheory HigherAlgebra HomotopicalAlgebra Limits MorphismProperty SSet
open HigherAlgebra.Operad HigherAlgebra.Quasicategory HigherToposTheory
open HigherAlgebra.Operad.CoproductDiagrams (family classify classify_precomp)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence
  isCategoricalEquivalence_iff_categoricalEquivalences)
open scoped Simplicial

universe u

namespace HABook

private theorem operadMap_of_equivalence
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}
    {F : X ⟶ Y} (hp : IsInfinityOperad p) (hq : IsInfinityOperad q)
    (w : F ≫ q = p) (hF : IsCategoricalEquivalence F) : IsOperadMap p q F :=
  ⟨w, fun e he ↦ (isInertEdge_comp_iff_of_isCategoricalEquivalence hp hq w hF e).2 he⟩

private theorem exists_reverse_equivalence
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}
    {F : X ⟶ Y} (hp : IsInfinityOperad p) (hq : IsInfinityOperad q)
    (w : F ≫ q = p) (hF : IsCategoricalEquivalence F) :
    ∃ G : Y ⟶ X, IsOperadMap q p G ∧ IsCategoricalEquivalence G := by
  -- Retract the monomorphism over the base and section the trivial fibration.
  let P := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp F
  have hP := categoricalEquivalence_of_rlp_monomorphisms P.hp
  have hi : categoricalEquivalences P.i :=
    categoricalEquivalences.of_postcomp P.i P.p hP
      (P.fac.symm ▸ (isCategoricalEquivalence_iff_categoricalEquivalences F).1 hF)
  have sq : CommSq (𝟙 X) P.i p (P.p ≫ q) :=
    ⟨by rw [Category.id_comp, ← Category.assoc, P.fac, w]⟩
  obtain ⟨v⟩ := ((hp.categoricalFibrations P.i ⟨P.hi, hi⟩).sq_hasLift sq).exists_lift
  obtain ⟨j, _, hj, _⟩ := exists_coherentSection_of_rlp_monomorphisms P.hp
  have hj' := categoricalEquivalences.of_postcomp j P.p hP
    (hj.symm ▸ categoricalEquivalences.id_mem Y)
  have hv := categoricalEquivalences.of_precomp P.i v.l hi
    (v.fac_left.symm ▸ categoricalEquivalences.id_mem X)
  have hG := (isCategoricalEquivalence_iff_categoricalEquivalences _).2
    (categoricalEquivalences.comp_mem _ _ hj' hv)
  exact ⟨j ≫ v.l, operadMap_of_equivalence hq hp
    (by rw [Category.assoc, v.fac_right, ← Category.assoc, hj, Category.id_comp]) hG, hG⟩

open HigherToposTheory.CocartesianSliceExponentials
open HigherAlgebra.FinitePointed.ChosenInput (projection)

private theorem categoricalEquivalences_postcompose_of_rlp
    {S A C D : SSet.{u}} (p : A ⟶ S) {f : C ⟶ D}
    (hf : (monomorphisms SSet.{u}).rlp f) : categoricalEquivalences (postcompose p f) := by
  apply categoricalEquivalence_of_rlp_monomorphisms
  intro K L i hi
  have : Mono i := hi
  constructor
  intro a b sq
  apply (hasLift_iff_transposeSquare sq).2
  have hm : Mono (pullbackRestriction p i (b ≫ (exponential p D).hom)) :=
    (isPullback_pullbackRestriction p i _).mono_snd_of_mono
  exact (hf _ hm).sq_hasLift (transposeSquare sq)

section

attribute [local instance] joyalModelCategory Over.cartesianMonoidalCategory
  LeanFormalizations.Quasicategories.simplicialSliceMonoidalClosed

private theorem categoricalEquivalence_familyMap
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D}
    (hf : IsCategoricalEquivalence f) :
    IsCategoricalEquivalence (CoproductDiagrams.map f).left := by
  have : IsFibrant C := (joyalModelCategory_isFibrant_iff C).2 inferInstance
  have : IsFibrant D := (joyalModelCategory_isFibrant_iff D).2 inferInstance
  have : WeakEquivalence f := (weakEquivalence_iff _).2
    (joyalModelCategory_classes.{u}.2.1.symm ▸
      (isCategoricalEquivalence_iff_categoricalEquivalences f).1 hf)
  -- Postcomposition preserves trivial fibrations, so Brown's factorization
  -- reduces the claim to the two trivial fibrations P.p and P.r.
  let P : FibrantBrownFactorization f := Classical.arbitrary _
  have hrlp {A B : SSet.{u}} (g : A ⟶ B) [Fibration g] [WeakEquivalence g] :
      (monomorphisms SSet.{u}).rlp g := by
    rw [← joyalModelCategory_classes.{u}.1, cofibrations_rlp]
    exact (mem_trivialFibrations_iff g).2 ⟨inferInstance, inferInstance⟩
  let π := nerveMap projection.{u}
  have hp := categoricalEquivalences_postcompose_of_rlp π (hrlp P.p)
  have hr := categoricalEquivalences_postcompose_of_rlp π (hrlp P.r)
  have hcomp {A B E : SSet.{u}} (a : A ⟶ B) (b : B ⟶ E) :
      postcompose π (a ≫ b) = postcompose π a ≫ postcompose π b := by
    unfold postcompose postcomposeOver
    rw [Functor.map_comp, Functor.map_comp]
    rfl
  have hid : postcompose π (𝟙 C) = 𝟙 _ := by
    unfold postcompose postcomposeOver
    rw [(Over.star _).map_id, (ihom _).map_id]
    rfl
  have hi := categoricalEquivalences.of_postcomp _ _ hr
    (by rw [← hcomp, P.i_r, hid]; exact categoricalEquivalences.id_mem _)
  apply (isCategoricalEquivalence_iff_categoricalEquivalences _).2
  change categoricalEquivalences (postcompose π f)
  rw [← P.fac, hcomp]
  exact categoricalEquivalences.comp_mem _ _ hi hp

end

private theorem categoricalEquivalence_fiberAtOne
    {O C : SSet.{u}} [O.Quasicategory] [C.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {F : O ⟶ (family C).left}
    (hr : IsInfinityOperad r) (w : F ≫ (family C).hom = r)
    (hF : IsCategoricalEquivalence F) :
    ∃ f : nerveFiber r (FinitePointed.obj 1) ⟶ C, IsCategoricalEquivalence f := by
  let M := FinitePointed.obj.{u} 1
  have hq := CoproductDiagrams.isInfinityOperad_family (C := C)
  have h : categoricalEquivalences (nerveFiberMap F w M) :=
    categoricalEquivalences_of_isPullback
      (categoricalFibrations_le_quasicategoryIsofibrations _ hr.categoricalFibrations)
      (categoricalFibrations_le_quasicategoryIsofibrations _ hq.categoricalFibrations)
      w ((isCategoricalEquivalence_iff_categoricalEquivalences F).1 hF)
      (IsPullback.of_hasPullback r _) (IsPullback.of_hasPullback (family C).hom _)
      (F' := nerveFiberMap F w M) (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
  -- The product describing the fiber of the family has one factor at ⟨1⟩.
  exact ⟨nerveFiberMap F w M ≫ CoproductDiagrams.fiberProjection C M ⟨0⟩,
    ((isCategoricalEquivalence_iff_categoricalEquivalences _).2 h).comp
      (IsCategoricalEquivalence.of_isIso (CoproductDiagrams.fiberProjection C M ⟨0⟩))⟩

public section

/-- Higher Algebra, Definition 2.4.3.7. -/
theorem cocartesianOperad : HASpec.cocartesianOperad.{u} := by
  unfold HASpec.cocartesianOperad
  refine ⟨?_, ?_, ?_⟩
  · intro C X _ _ p ⟨e, he⟩
    obtain ⟨_, hp⟩ := CoproductDiagrams.exists_isInfinityOperad_of_classify e he
    exact ⟨hp, C, inferInstance, X, p, ⟨e, he⟩, 𝟙 X, IsOperadMap.id p,
      IsCategoricalEquivalence.id X⟩
  · intro O O' _ _ r r' hr hr' F hF hFe
    change IsOperadMap r r' F at hF
    obtain ⟨G, hG, hGe⟩ := exists_reverse_equivalence hr hr' hF.1 hFe
    constructor
    · rintro ⟨_, C, hC, X, p, hclass, L, hL, hLe⟩
      exact ⟨hr', C, hC, X, p, hclass, G ≫ L, hG.comp hL, hGe.comp hLe⟩
    · rintro ⟨_, C, hC, X, p, hclass, L, hL, hLe⟩
      exact ⟨hr, C, hC, X, p, hclass, F ≫ L, hF.comp hL, hFe.comp hLe⟩
  · intro O _ r ⟨hr, C, hC, X, p, ⟨e, he⟩, F, hF, hFe⟩
    change IsInfinityOperad r at hr
    change IsOperadMap r p F at hF
    obtain ⟨θ, _⟩ := CoproductDiagrams.exists_iso_family e he
    let T := F ≫ θ.hom.left
    have w : T ≫ (family C).hom = r :=
      (Category.assoc _ _ _).trans ((congrArg (F ≫ ·) (Over.w θ.hom)).trans hF.1)
    have hT : IsCategoricalEquivalence T := hFe.comp (IsCategoricalEquivalence.of_isIso θ.hom.left)
    let M := FinitePointed.obj.{u} 1
    let D := nerveFiber r M
    obtain ⟨f, hf⟩ := categoricalEquivalence_fiberAtOne hr w hT
    have hi : IsInfinityOperad (family D).hom := CoproductDiagrams.isInfinityOperad_family
    have hc : IsInfinityOperad (family C).hom := CoproductDiagrams.isInfinityOperad_family
    obtain ⟨G, hG, hGe⟩ := exists_reverse_equivalence hi hc
      (Over.w (CoproductDiagrams.map f)) (categoricalEquivalence_familyMap hf)
    exact ⟨_, (family D).hom, ⟨fun K ↦ classify K.hom D,
      fun {_ _} α g ↦ classify_precomp α g⟩, T ≫ G,
      (operadMap_of_equivalence hr hc w hT).comp hG, hT.comp hGe⟩

end

end HABook
