module

public import HASpec.Ch01.S03.S05.I010
import HABook.Ch01.S03.S05.I006
import HigherAlgebra.DGCategory.Nerve.AdditiveFunctor
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherAlgebra.GrothendieckAbelian.BoundedInjectiveNerve

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory
open HigherToposTheory Opposite
open scoped Simplicial

universe w v u

private theorem isZero_iff_isZero_obj {A : Type u} [Category.{v} A] [Preadditive A]
    {P : ObjectProperty A} (X : P.FullSubcategory) : IsZero X ↔ IsZero X.obj := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  exact ⟨congrArg fun f : X ⟶ X => f.hom, ObjectProperty.hom_ext _⟩

private theorem isFullyFaithful_of_range_eq_fullVertexImage {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (j : X ⟶ Y) [Mono j]
    (h : SSet.Subcomplex.range j = fullVertexImage j) : SimplicialMap.IsFullyFaithful j := by
  let e := SSet.Subcomplex.eqToIso h
  have he : toFullVertexImage j = SSet.Subcomplex.toRange j ≫ e.hom := by
    apply (cancel_mono (fullVertexImage j).ι).1
    rw [toFullVertexImage_ι, Category.assoc]
    change j = SSet.Subcomplex.toRange j ≫ SSet.Subcomplex.homOfLE h.le ≫ _
    rw [SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.toRange_ι]
  have : IsIso (toFullVertexImage j) := he.symm ▸
    inferInstanceAs (IsIso (SSet.Subcomplex.toRange j ≫ e.hom))
  exact (isCategoricalEquivalence_toFullVertexImage_iff j).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (SSet.categoricalEquivalences.of_isIso _))

/-- Higher Algebra, Remark 1.3.5.10. Bounded complexes of injectives are fibrant.
The additive inclusion identifies the coherent families and realizes the full subcategory
on the bounded vertices in any presentations of the two differential graded nerves. -/
theorem HABook.boundedGrothendieckDerived : HASpec.boundedGrothendieckDerived.{w, v, u} := by
  intro A _ _ _ trivialCofibrations Fibrant ChPlus Map d comp IsSub Fam Eqn op NerveData incl
  let model {B : Type u} [Category.{v} B] [Preadditive B] (Q : ObjectProperty (ChainComplex B ℤ))
      {N : SSet} (e : NerveData Q N) : (fullChainComplexDGCategory Q).NerveModel :=
    ⟨N, fun n => (e.1 n).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m n α s => (e.2 m n α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (e.1 n s).1).symm⟩
  obtain ⟨enoughInjectives, _⟩ := GrothendieckAbelian.exists_boundedInjectiveNerve_full A
  have fibrant_of_bounded (K : ChainComplex (isInjective A).FullSubcategory ℤ)
      (hK : ChPlus K) : Fibrant (incl.obj K) := by
    have hb : Homology.boundedAbove A (incl.obj K) :=
      hK.mono fun k hk => (isZero_iff_isZero_obj (K.X k)).1 hk
    exact (HABook.fibrantComplexes.{w, v, u} A (incl.obj K)).2
      (fun k => (K.X k).property) ((Homology.boundedAbove_iff _).1 hb)
  refine ⟨enoughInjectives, fibrant_of_bounded, ?_⟩
  intro N₀ e₀ N e
  let : N₀.Quasicategory := (model ChPlus e₀).quasicategory
  let : N.Quasicategory := (model Fibrant e).quasicategory
  obtain ⟨j, hj, hFamily, hImage⟩ := exists_mono_nerve_of_fullSubcategory
    (P := isInjective A) fibrant_of_bounded (model ChPlus e₀) (model Fibrant e)
  have hBounded (n : ℕ) (t : N _⦋n⦌) :
      (∃ s, j.app (Opposite.op ⦋n⦌) s = t) ↔
        ∀ i, Homology.boundedAbove A ((e.1 n t).1.1 i).obj := by
    refine (hImage n t).trans (forall_congr' fun i => ?_)
    constructor
    · rintro ⟨hi, hb⟩
      exact hb.mono fun k hk => (isZero_iff_isZero_obj _).1 hk
    · intro hb
      refine ⟨(HABook.fibrantComplexes.{w, v, u} A _).1 ((e.1 n t).1.1 i).property, ?_⟩
      exact hb.mono fun k hk => (isZero_iff_isZero_obj _).2 hk
  refine ⟨inferInstance, inferInstance, j, hj,
    isFullyFaithful_of_range_eq_fullVertexImage j ?_, hFamily, hBounded⟩
  apply Subfunctor.ext
  funext d
  obtain ⟨⟨n⟩⟩ := d
  apply Set.ext
  intro t
  change (∃ s, j.app (Opposite.op ⦋n⦌) s = t) ↔ t ∈ (fullVertexImage j).obj _
  rw [hBounded, mem_fullSubcategory_obj]
  constructor
  · intro ht α
    have hv := congrArg (fun x : Fam Fibrant 0 => x.1 0) (e.2 0 n α t)
    change ((e.1 0 (N.map α.op t)).1.1 0) = (e.1 n t).1.1 (α.toOrderHom 0) at hv
    exact (hBounded 0 (N.map α.op t)).2 fun i => by
      have hi : i = 0 := Fin.eq_zero i
      rw [hi, hv]
      exact ht (α.toOrderHom 0)
  · intro ht i
    let α : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const _ _ i
    have hv := congrArg (fun x : Fam Fibrant 0 => x.1 0) (e.2 0 n α t)
    change ((e.1 0 (N.map α.op t)).1.1 0) = (e.1 n t).1.1 i at hv
    rw [← hv]
    exact (hBounded 0 (N.map α.op t)).1 (ht α) 0
