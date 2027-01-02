module

public import HigherAlgebra.MarkedSimplicialSet.CorrespondenceEvaluation
public import HigherAlgebra.MarkedSimplicialSet.TensorCotensor

/-!
# Maps of correspondences and mapping spaces

Let `κ` be a map from a correspondence `C ⟵ K ⟶ C'` of marked simplicial sets to a correspondence
`C ⟵ L ⟶ C'`. It induces a map `X ×_C K ⟶ X ×_C L` for every `X` over `C`, and a map between the
right adjoints in the opposite direction, which we call `correspondenceRightMap`. For an object `O`
over `C'`, precomposition with the former map on mapping spaces into `O` is isomorphic to
composition with the latter map at `O` on mapping spaces out of `X`. In particular the first map is
a weak equivalence if the second one is.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open HigherAlgebra.MarkedOver HigherAlgebra.MarkedOver.CorrespondenceLeftQuillen
open HigherToposTheory (MarkedSSet simplicialGeometricWeakEquivalences)
open HigherToposTheory.MarkedSSet (sharp)

universe u

namespace HigherAlgebra.MarkedOver

variable {C C' K L : MarkedSSet.{u}} {π : K ⟶ C} {π' : K ⟶ C'} {ρ : L ⟶ C} {ρ' : L ⟶ C'}
  (κ : K ⟶ L) (hκ : κ ≫ ρ = π) (hκ' : κ ≫ ρ' = π') (O : MarkedOver C'.marked)

/-- A morphism of `MarkedOver C'.marked` from a map of marked simplicial sets over `C'`. -/
private def homOfLeft {A B : MarkedOver C'.marked} (k : A.obj.left ⟶ B.obj.left)
    (h : k ≫ ((toOver C').obj B).hom = ((toOver C').obj A).hom) : A ⟶ B :=
  ObjectProperty.homMk (Over.homMk k (by
    have h' := congrArg MarkedSSet.Hom.hom h
    exact MarkedSSet.hom_ext h'))

/-- The evaluation map after a change of the correspondence. -/
private noncomputable def evaluationAux :
    pullback (correspondenceRight ρ ρ' O).hom π ⟶ ((toOver C').obj O).left :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ κ)
    (by rw [pullback.condition, Category.assoc, hκ]) ≫ correspondenceEvaluation ρ ρ' O

include hκ' in
private theorem evaluationAux_comp : evaluationAux (ρ' := ρ') κ hκ O ≫ ((toOver C').obj O).hom =
    pullback.snd _ _ ≫ π' := by
  rw [evaluationAux, Category.assoc, correspondenceEvaluation_comp, pullback.lift_snd_assoc,
    Category.assoc, hκ']

/-- The map between the right adjoints that is induced by a map of correspondences. -/
noncomputable def correspondenceRightMap : (correspondenceRightFunctor ρ ρ').obj O ⟶
    (correspondenceRightFunctor π π').obj O :=
  (correspondenceHomEquiv (IsPullback.of_hasPullback (correspondenceRight ρ ρ' O).hom π)
    (A := (correspondenceLeftFunctor π π').obj ((correspondenceRightFunctor ρ ρ').obj O)) rfl).symm
      (homOfLeft (evaluationAux κ hκ O) (evaluationAux_comp κ hκ hκ' O))

variable {κ O} {X : MarkedOver C.marked} {A B : MarkedOver C'.marked}

/-- Composition with `correspondenceRightMap` corresponds to precomposition with the induced map of
pullbacks. -/
theorem correspondenceHomEquiv_comp_rightMap {a : A.obj.left ⟶ ((toOver C).obj X).left}
    {b : A.obj.left ⟶ K} (sq : IsPullback a b ((toOver C).obj X).hom π)
    (hA : ((toOver C').obj A).hom = b ≫ π') {a' : B.obj.left ⟶ ((toOver C).obj X).left}
    {b' : B.obj.left ⟶ L} (sq' : IsPullback a' b' ((toOver C).obj X).hom ρ)
    (hB : ((toOver C').obj B).hom = b' ≫ ρ') (m : A ⟶ B) (h₁ : m.hom.left ≫ a' = a)
    (h₂ : m.hom.left ≫ b' = b ≫ κ) (g : X ⟶ (correspondenceRightFunctor ρ ρ').obj O) :
    correspondenceHomEquiv sq hA (g ≫ correspondenceRightMap κ hκ hκ' O) =
      m ≫ correspondenceHomEquiv sq' hB g := by
  have h₃ : ((toOver C).map g).left ≫ (correspondenceRight ρ ρ' O).hom = ((toOver C).obj X).hom :=
    Over.w ((toOver C).map g)
  have h₄ : (a ≫ ((toOver C).map g).left) ≫ (correspondenceRight ρ ρ' O).hom = b ≫ π := by
    rw [Category.assoc, h₃, sq.w]
  let k : A.obj.left ⟶ pullback (correspondenceRight ρ ρ' O).hom π := pullback.lift _ _ h₄
  have hk : k ≫ pullback.fst _ _ = a ≫ ((toOver C).map g).left := pullback.lift_fst _ _ _
  have hk' : k ≫ pullback.snd _ _ = b := pullback.lift_snd _ _ _
  let n : A ⟶ (correspondenceLeftFunctor π π').obj ((correspondenceRightFunctor ρ ρ').obj O) :=
    homOfLeft k ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π') hk').trans hA.symm))
  rw [correspondenceHomEquiv_comp sq hA
    (IsPullback.of_hasPullback (correspondenceRight ρ ρ' O).hom π) rfl g n hk hk',
    correspondenceRightMap, Equiv.apply_symm_apply]
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  have h₅ : (a' ≫ ((toOver C).map g).left) ≫ (correspondenceRight ρ ρ' O).hom = b' ≫ ρ := by
    rw [Category.assoc, h₃, sq'.w]
  let l : B.obj.left ⟶ pullback (correspondenceRight ρ ρ' O).hom ρ := pullback.lift _ _ h₅
  have h₆ : k ≫ evaluationAux κ hκ O =
      (show A.obj.left ⟶ B.obj.left from m.hom.left) ≫ l ≫ correspondenceEvaluation ρ ρ' O := by
    rw [evaluationAux, ← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        ← h₁, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, h₂,
        ← Category.assoc, hk']
  exact h₆.trans (congrArg (m.hom.left ≫ ·)
    (correspondenceHomEquiv_left sq' hB g (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _)).symm)

/-- The pullback along a correspondence commutes with the product with a simplicial set. -/
private theorem isPullback_tensor {a : A.obj.left ⟶ ((toOver C).obj X).left} {b : A.obj.left ⟶ K}
    (sq : IsPullback a b ((toOver C).obj X).hom π) (S : SSet.{u}) :
    IsPullback (a ▷ sharp.obj S) (fst A.obj.left (sharp.obj S) ≫ b)
      (fst _ _ ≫ ((toOver C).obj X).hom) π := by
  refine IsPullback.paste_horiz ?_ sq.flip |>.flip
  refine ⟨⟨(whiskerRight_fst a (sharp.obj S)).symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c ↦ lift c.fst (c.snd ≫ snd _ _)) ?_ ?_ ?_⟩⟩
  · exact fun c ↦ lift_fst _ _
  · refine fun c ↦ CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, c.condition]
    · rw [Category.assoc, whiskerRight_snd, lift_snd]
  · refine fun c m h₁ h₂ ↦ CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, h₁]
    · rw [lift_snd, ← h₂, Category.assoc, whiskerRight_snd]

variable (O) in
/-- The mapping space out of a pullback along a correspondence. -/
private theorem exists_mappingSpace_iso {a : A.obj.left ⟶ ((toOver C).obj X).left}
    {b : A.obj.left ⟶ K} (sq : IsPullback a b ((toOver C).obj X).hom π)
    (hA : ((toOver C').obj A).hom = b ≫ π') :
    ∃ θ : (X ⟶[SSet.{u}] (correspondenceRightFunctor π π').obj O) ⟶ (A ⟶[SSet.{u}] O),
      IsIso θ ∧ ∀ {S : SSet.{u}} (t : S ⟶ (X ⟶[SSet.{u}] (correspondenceRightFunctor π π').obj O)),
        tensorHomEquiv S A O (t ≫ θ) = correspondenceHomEquiv (X := ((tensor _).obj X).obj S)
          (A := ((tensor _).obj A).obj S) (isPullback_tensor sq S)
            ((congrArg (fst A.obj.left (sharp.obj S) ≫ ·) hA).trans (Category.assoc _ _ _).symm)
              (tensorHomEquiv S _ _ t) := by
  let E (S : SSet.{u}) := correspondenceHomEquiv (X := ((tensor _).obj X).obj S) (O := O)
    (A := ((tensor _).obj A).obj S) (isPullback_tensor sq S)
      ((congrArg (fst A.obj.left (sharp.obj S) ≫ ·) hA).trans (Category.assoc _ _ _).symm)
  let θ := (tensorHomEquiv (X ⟶[SSet.{u}] (correspondenceRightFunctor π π').obj O) A O).symm
    (E _ (tensorHomEquiv _ _ _ (𝟙 _)))
  have hθ {S : SSet.{u}} (t : S ⟶ (X ⟶[SSet.{u}] (correspondenceRightFunctor π π').obj O)) :
      tensorHomEquiv S A O (t ≫ θ) = E S (tensorHomEquiv S _ _ t) := by
    rw [tensorHomEquiv_comp_left, Equiv.apply_symm_apply, ← Category.comp_id t,
      tensorHomEquiv_comp_left, Category.comp_id]
    refine (correspondenceHomEquiv_comp _ _ _ _ _ _ ?_ ?_ _).symm
    · exact whisker_exchange _ _
    · exact whiskerLeft_fst_assoc _ _ _
  refine ⟨θ, isIso_of_yoneda_map_bijective _ fun S ↦ ?_, hθ⟩
  have h : (fun t ↦ t ≫ θ) =
      ((tensorHomEquiv S _ _).trans (E S)).trans (tensorHomEquiv S A O).symm := by
    funext t
    exact (Equiv.eq_symm_apply _).2 (hθ t)
  exact h ▸ Equiv.bijective _

/-- Let `A` and `B` be the pullbacks of `X` along two correspondences. If composition with
`correspondenceRightMap` is a weak equivalence on the mapping spaces out of `X`, then precomposition
with the induced map `A ⟶ B` is a weak equivalence on the mapping spaces into `O`. -/
theorem simplicialGeometricWeakEquivalences_precomp_of_rightMap
    {a : A.obj.left ⟶ ((toOver C).obj X).left}
    {b : A.obj.left ⟶ K} (sq : IsPullback a b ((toOver C).obj X).hom π)
    (hA : ((toOver C').obj A).hom = b ≫ π') {a' : B.obj.left ⟶ ((toOver C).obj X).left}
    {b' : B.obj.left ⟶ L} (sq' : IsPullback a' b' ((toOver C).obj X).hom ρ)
    (hB : ((toOver C').obj B).hom = b' ≫ ρ') (m : A ⟶ B) (h₁ : m.hom.left ≫ a' = a)
    (h₂ : m.hom.left ≫ b' = b ≫ κ)
    (h : simplicialGeometricWeakEquivalences
      (eHomWhiskerLeft SSet.{u} X (correspondenceRightMap κ hκ hκ' O))) :
    simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} m O) := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_mappingSpace_iso O sq hA
  obtain ⟨θ₂, hθ₂, hθ₂'⟩ := exists_mappingSpace_iso O sq' hB
  refine (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (asIso θ₂) (asIso θ) ?_)).1 h
  let w := correspondenceRightMap κ hκ hκ' O
  have hw : tensorHomEquiv _ X _ (eHomWhiskerLeft SSet.{u} X w) =
      tensorHomEquiv _ X _ (𝟙 _) ≫ w := by
    rw [← tensorHomEquiv_comp_right, Category.id_comp]
  have hθ₃ := hθ₂' (𝟙 _)
  rw [Category.id_comp] at hθ₃
  change θ₂ ≫ eHomWhiskerRight SSet.{u} m O = eHomWhiskerLeft SSet.{u} X w ≫ θ
  apply (tensorHomEquiv _ A O).injective
  refine ((tensorHomEquiv_naturality_left _ m O θ₂).trans (congrArg (_ ≫ ·) hθ₃)).trans
    (Eq.trans ?_ ((hθ' _).trans (congrArg _ hw)).symm)
  refine (correspondenceHomEquiv_comp_rightMap hκ hκ' _ _ _ _ _ ?_ ?_ _).symm
  · exact (comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ _) h₁)
  · refine (whiskerRight_fst_assoc _ _ _).trans ?_
    exact (congrArg (fst _ _ ≫ ·) h₂).trans (Category.assoc _ _ _).symm

end HigherAlgebra.MarkedOver
