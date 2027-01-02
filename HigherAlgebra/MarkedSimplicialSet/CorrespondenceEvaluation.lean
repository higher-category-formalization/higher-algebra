module

public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceLeftQuillen.Cofibrations

/-!
# The evaluation map of a correspondence

Let `π : K ⟶ C` and `π' : K ⟶ C'` be maps of marked simplicial sets. The right adjoint of the
functor `X ↦ X ×_C K` from marked simplicial sets over `C` to marked simplicial sets over `C'` sends
`O` to an object `E` with an evaluation map `E ×_C K ⟶ O`. We show that maps `X ⟶ E` over `C`
correspond to maps `X ×_C K ⟶ O` over `C'` by means of this evaluation map.
-/

public section

open CategoryTheory Limits SSet
open HigherAlgebra.MarkedOver HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherToposTheory (MarkedSSet)

universe u

namespace HigherAlgebra.MarkedOver

variable {C C' K : MarkedSSet.{u}} (π : K ⟶ C) (π' : K ⟶ C') (O : MarkedOver C'.marked)

/-- The image of `O` under the right adjoint, with its structure map. -/
noncomputable abbrev correspondenceRight : Over C :=
  (toOver C).obj ((correspondenceRightFunctor π π').obj O)

/-- The evaluation map of the right adjoint. -/
noncomputable def correspondenceEvaluation :
    pullback (correspondenceRight π π' O).hom π ⟶ ((toOver C').obj O).left :=
  ((correspondenceAdjunction π π').counit.app O).hom.left

/-- The evaluation map is a map over `C'`. -/
theorem correspondenceEvaluation_comp : correspondenceEvaluation π π' O ≫ ((toOver C').obj O).hom =
    pullback.snd _ _ ≫ π' :=
  Over.w ((toOver C').map ((correspondenceAdjunction π π').counit.app O))

variable {π π' O} {X Y : MarkedOver C.marked} {A B : MarkedOver C'.marked}
  {a : A.obj.left ⟶ ((toOver C).obj X).left} {b : A.obj.left ⟶ K}

private noncomputable def pullbackIso (sq : IsPullback a b ((toOver C).obj X).hom π)
    (hA : ((toOver C').obj A).hom = b ≫ π') : A ≅ (correspondenceLeftFunctor π π').obj X :=
  (markedOverEquiv C').fullyFaithfulFunctor.preimageIso (Over.isoMk sq.isoPullback (by
    refine Eq.trans ?_ hA.symm
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ π') sq.isoPullback_hom_snd))))

/-- If `A` is the pullback of `X` along the correspondence, then maps from `X` to the value of the
right adjoint at `O` are maps from `A` to `O`. -/
noncomputable def correspondenceHomEquiv (sq : IsPullback a b ((toOver C).obj X).hom π)
    (hA : ((toOver C').obj A).hom = b ≫ π') :
    (X ⟶ (correspondenceRightFunctor π π').obj O) ≃ (A ⟶ O) :=
  ((correspondenceAdjunction π π').homEquiv X O).symm.trans (pullbackIso sq hA).symm.homFromEquiv

/-- The bijection `correspondenceHomEquiv` is composition with the evaluation map. -/
theorem correspondenceHomEquiv_left (sq : IsPullback a b ((toOver C).obj X).hom π)
    (hA : ((toOver C').obj A).hom = b ≫ π') (g : X ⟶ (correspondenceRightFunctor π π').obj O)
    {k : A.obj.left ⟶ pullback (correspondenceRight π π' O).hom π}
    (h₁ : k ≫ pullback.fst _ _ = a ≫ ((toOver C).map g).left) (h₂ : k ≫ pullback.snd _ _ = b) :
    (correspondenceHomEquiv sq hA g).hom.left = k ≫ correspondenceEvaluation π π' O := by
  have h₃ : (((correspondenceAdjunction π π').homEquiv X O).symm g).hom.left =
      ((correspondenceLeftFunctor π π').map g).hom.left ≫ correspondenceEvaluation π π' O :=
    congrArg (fun k ↦ k.hom.left) ((correspondenceAdjunction π π').homEquiv_counit (g := g))
  have h₄ : k = sq.isoPullback.hom ≫ ((correspondenceLeftFunctor π π').map g).hom.left := by
    apply pullback.hom_ext
    · rw [h₁]
      refine ((congrArg (sq.isoPullback.hom ≫ ·) (pullback.lift_fst _ _ _)).trans ?_).symm
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ ((toOver C).map g).left) sq.isoPullback_hom_fst)
    · rw [h₂]
      exact ((congrArg (sq.isoPullback.hom ≫ ·) (pullback.lift_snd _ _ _)).trans
        sq.isoPullback_hom_snd).symm
  rw [h₄]
  exact (congrArg (sq.isoPullback.hom ≫ ·) h₃).trans (Category.assoc _ _ _).symm

/-- The bijection `correspondenceHomEquiv` is natural in the source. -/
theorem correspondenceHomEquiv_comp (sq : IsPullback a b ((toOver C).obj X).hom π)
    (hA : ((toOver C').obj A).hom = b ≫ π') {a' : B.obj.left ⟶ ((toOver C).obj Y).left}
    {b' : B.obj.left ⟶ K} (sq' : IsPullback a' b' ((toOver C).obj Y).hom π)
    (hB : ((toOver C').obj B).hom = b' ≫ π') (w : X ⟶ Y) (m : A ⟶ B)
    (h₁ : m.hom.left ≫ a' = a ≫ ((toOver C).map w).left) (h₂ : m.hom.left ≫ b' = b)
    (g : Y ⟶ (correspondenceRightFunctor π π').obj O) :
    correspondenceHomEquiv sq hA (w ≫ g) = m ≫ correspondenceHomEquiv sq' hB g := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  have h₃ (g : Y ⟶ (correspondenceRightFunctor π π').obj O) :
      ((toOver C).map g).left ≫ (correspondenceRight π π' O).hom = ((toOver C).obj Y).hom :=
    Over.w ((toOver C).map g)
  have h₄ : (a' ≫ ((toOver C).map g).left) ≫ (correspondenceRight π π' O).hom = b' ≫ π := by
    rw [Category.assoc, h₃, sq'.w]
  let k : B.obj.left ⟶ pullback (correspondenceRight π π' O).hom π := pullback.lift _ _ h₄
  have h₅ : m.hom.left ≫ k ≫ pullback.fst _ _ = a ≫ ((toOver C).map (w ≫ g)).left := by
    rw [pullback.lift_fst]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ((toOver C).map g).left) h₁).trans
      (Category.assoc _ _ _))
  have h₆ : m.hom.left ≫ k ≫ pullback.snd _ _ = b := by rw [pullback.lift_snd, h₂]
  refine (correspondenceHomEquiv_left sq hA (w ≫ g) (k := m.hom.left ≫ k)
    ((Category.assoc _ _ _).trans h₅) ((Category.assoc _ _ _).trans h₆)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (m.hom.left ≫ ·)
    (correspondenceHomEquiv_left sq' hB g (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)).symm)

end HigherAlgebra.MarkedOver
