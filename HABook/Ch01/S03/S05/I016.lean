module

public import HASpec.Ch01.S03.S05.I016
import HigherAlgebra.DGCategory.Nerve.ComplexHomotopyCategory
import HigherAlgebra.DGCategory.Nerve.Quasicategory
import HigherToposTheory.Chapter4.FullSubcategoryFactorization

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra HigherAlgebra.DGCategory HigherToposTheory
open SSet.HomotopyCategory (mk objEquiv)
open scoped Simplicial

universe w v u

/-- Higher Algebra, Definition 1.3.5.16. Homology in each degree factors through the homotopy
category of complexes. Thus its vanishing defines full subcategories of both nerves. The inclusion
of fibrant complexes preserves the underlying complex at every vertex, so the bounds on the derived
category are the intersections with the corresponding bounds on all complexes. -/
theorem HABook.grothendieckDerivedTruncationSubcategories :
    HASpec.grothendieckDerivedTruncationSubcategories.{w, v, u} := by
  intro A _ _ _ trivialCofibrations Fibrant ChAll Map d comp IsSub Fam Eqn op NerveData
    NAll eAll N e cxAll cx gePropAll lePropAll geProp leProp chGe chLe dGe dLe IsIncl n
  let model (Q : ObjectProperty (ChainComplex A ℤ)) (S : SSet.{max u v}) (a : NerveData Q S) :
      (fullChainComplexDGCategory Q).NerveModel :=
    ⟨S, fun m => (a.1 m).trans (Equiv.subtypeEquivRight fun x =>
        (isCoherent_fullChainComplexDGCategory_iff x).symm),
      fun m l α s => (a.2 m l α s).trans
        (pullback_fullChainComplexDGCategory α.toOrderHom (a.1 l s).1).symm⟩
  have closed {Q : ObjectProperty (ChainComplex A ℤ)}
      (M : (fullChainComplexDGCategory Q).NerveModel) (p : ℤ → Prop) :
      ObjectProperty.IsClosedUnderIsomorphisms (fun X : M.toSSet.HomotopyCategory =>
        ∃ x : M.toSSet _⦋0⦌, mk x = X ∧ ∀ k, p k → IsZero ((M.vertex x).obj.homology k)) := by
    obtain ⟨F, -, -, -, hobj, -, -⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
    refine ⟨fun {X Y} i ⟨x, hx, h⟩ => ?_⟩
    obtain ⟨y, rfl⟩ := objEquiv.symm.surjective Y
    subst X
    refine ⟨y, rfl, fun k hk => (h k hk).of_iso ?_⟩
    let H := HomotopyCategory.homologyFunctor A (.down ℤ) k
    let factor (z : M.toSSet _⦋0⦌) : H.obj (F.obj (mk z)) ≅ (M.vertex z).obj.homology k :=
      eqToIso (congrArg H.obj (hobj z)) ≪≫
        (HomotopyCategory.homologyFunctorFactors A (.down ℤ) k).app (M.vertex z).obj
    exact (factor y).symm ≪≫ (F ⋙ H).mapIso i.symm ≪≫ factor x
  have mk_eq {S : SSet.{max u v}} {x y : S _⦋0⦌} : mk x = mk y ↔ x = y :=
    objEquiv.symm.injective.eq_iff
  have vertex {S : SSet.{max u v}} (p : S _⦋0⦌ → Prop) (x : S _⦋0⦌) :
      x ∈ (fullSubcategory S fun X => ∃ y : S _⦋0⦌, mk y = X ∧ p y).obj (.op ⦋0⦌) ↔ p x := by
    simp only [mem_fullSubcategory_obj_zero, mk_eq, exists_eq_left]
  let all := model ChAll NAll eAll
  let fib := model Fibrant N e
  have : NAll.Quasicategory := all.quasicategory
  have : N.Quasicategory := fib.quasicategory
  refine ⟨closed all (· < n), closed all (· > n), closed fib (· < n), closed fib (· > n),
    fullSubcategory_quasicategory (gePropAll n), fullSubcategory_quasicategory (lePropAll n),
    fullSubcategory_quasicategory (geProp n), fullSubcategory_quasicategory (leProp n),
    fun x => ⟨vertex (fun y => ∀ k < n, IsZero ((cxAll y).homology k)) x,
      vertex (fun y => ∀ k > n, IsZero ((cxAll y).homology k)) x⟩,
    fun x => ⟨vertex (fun y => ∀ k < n, IsZero ((cx y).homology k)) x,
      vertex (fun y => ∀ k > n, IsZero ((cx y).homology k)) x⟩, fun j hj => ?_⟩
  have hcx (x : N _⦋0⦌) : cxAll (j.app _ x) = cx x :=
    congrArg (fun t : Fam ChAll 0 => (t.1 0).obj) (hj 0 x)
  have restrict (p : ChainComplex A ℤ → Prop) :
      (fullSubcategory NAll fun X => ∃ y, mk y = X ∧ p (cxAll y)).preimage j =
        fullSubcategory N fun X => ∃ y, mk y = X ∧ p (cx y) := by
    ext d x
    simp only [SSet.Subcomplex.preimage_obj, Set.mem_preimage, mem_fullSubcategory_obj,
      mk_eq, exists_eq_left, ← NatTrans.naturality_apply, hcx]
  have image {B : NAll.Subcomplex} {D : N.Subcomplex} (h : B.preimage j = D) :
      SSet.Subcomplex.range (D.ι ≫ j) = B ⊓ SSet.Subcomplex.range j := by
    rw [← h, ← SSet.Subcomplex.image_eq_range]
    ext : 1
    funext d
    exact Set.image_preimage_eq_inter_range (f := j.app d) (t := B.obj d)
  have ge := restrict (fun M => ∀ k < n, IsZero (M.homology k))
  have le := restrict (fun M => ∀ k > n, IsZero (M.homology k))
  exact ⟨ge, le, image ge, image le⟩
