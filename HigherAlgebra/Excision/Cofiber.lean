module

public import HigherAlgebra.Excision.Defs
public import HigherAlgebra.Pointed.CofiberAdjunction
public import HigherToposTheory.Chapter7.PointedObjects
public import LeanFormalizations.Quasicategories.StableQuasicategories
import HigherAlgebra.Excision.FunctorCategory
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.PointedObjects.Colimits
import HigherAlgebra.Stable.FiniteLimits
import HigherAlgebra.Stable.FunctorCategory
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.PointedGroupEMDefinition
import HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# Reducing excisive functors on pointed objects by taking cofibers

Higher Algebra, Lemma 1.4.2.19 (p. 146). Given a coherent section `s` of the top edge of cofiber
sequences in `D`, evaluating a functor `F : C ⟶ D` on each pointed arrow of `C` and taking its
cofiber yields a simplicial map `Fun(C, D) ⟶ Fun(C∗, D)`. When `D` is stable, this map carries
every excisive functor `C ⟶ D` to a reduced excisive functor `C∗ ⟶ D`, giving the candidate
inverse on the full subcategories for HA 1.4.2.19 and its application to spectra in HA 1.4.2.21.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.PointedObjects HigherAlgebra.Stable
open LeanFormalizations.Quasicategories (IsFinal IsZero IsStableQuasicategory arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

/-- Evaluate a functor `C ⟶ D` on each pointed arrow of `C` and take its cofiber according to a
choice `s` of cofiber sequences in `D`. -/
@[expose] noncomputable def cofiberOnPointedObjects (C : SSet.{u}) {D : SSet.{u}}
    (s : (ihom (Δ[1] : SSet.{u})).obj D ⟶ (cofiberSequences D : SSet.{u})) :
    (ihom C).obj D ⟶ (ihom (pointedObjects C : SSet.{u})).obj D :=
  curry (curry ((α_ (Δ[1] : SSet.{u}) (pointedObjects C : SSet.{u}) ((ihom C).obj D)).inv ≫
    (uncurry (pointedObjects C).ι ▷ (ihom C).obj D) ≫ (ihom.ev C).app D)) ≫
    (ihom (pointedObjects C : SSet.{u})).map (cofiberFunctor s)

/-- On a vertex representing a functor `F : C ⟶ D`, `cofiberOnPointedObjects` evaluates `F` on
each pointed arrow of `C` and applies the chosen cofiber functor. -/
theorem cofiberOnPointedObjects_app {C D : SSet.{u}}
    (s : (ihom (Δ[1] : SSet.{u})).obj D ⟶ (cofiberSequences D : SSet.{u})) (F : C ⟶ D) :
    (cofiberOnPointedObjects C s).app (op ⦋0⦌) (functionSpaceVertexEquiv C D F) =
      functionSpaceVertexEquiv (pointedObjects C : SSet.{u}) D
        ((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F ≫ cofiberFunctor s) := by
  have hcurry : curry' F ≫
      curry (curry ((α_ (Δ[1] : SSet.{u}) (pointedObjects C : SSet.{u}) ((ihom C).obj D)).inv ≫
        (uncurry (pointedObjects C).ι ▷ (ihom C).obj D) ≫ (ihom.ev C).app D)) =
      curry' ((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F) := by
    apply uncurry_injective
    apply uncurry_injective
    rw [curry', curry', uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry,
      uncurry_curry, associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    have hev : (C ◁ curry ((ρ_ C).hom ≫ F)) ≫ (ihom.ev C).app D = (ρ_ C).hom ≫ F :=
      uncurry_curry ((ρ_ C).hom ≫ F)
    rw [hev]
    have hα : (α_ (Δ[1] : SSet.{u}) (pointedObjects C : SSet.{u}) (𝟙_ SSet.{u})).inv ≫
        (ρ_ ((Δ[1] : SSet.{u}) ⊗ (pointedObjects C : SSet.{u}))).hom =
        (Δ[1] : SSet.{u}) ◁ (ρ_ (pointedObjects C : SSet.{u})).hom := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have hρ : (α_ (Δ[1] : SSet.{u}) (pointedObjects C : SSet.{u}) (𝟙_ SSet.{u})).inv ≫
        (uncurry (pointedObjects C).ι ▷ 𝟙_ SSet.{u}) ≫ (ρ_ C).hom =
        ((Δ[1] : SSet.{u}) ◁ (ρ_ (pointedObjects C : SSet.{u})).hom) ≫
          uncurry (pointedObjects C).ι := by
      rw [rightUnitor_naturality, ← Category.assoc, hα]
    rw [← Category.assoc, ← Category.assoc, Category.assoc _ (_ ▷ _), hρ, Category.assoc,
      uncurry_natural_left, uncurry_natural_right]
  rw [cofiberOnPointedObjects, NatTrans.comp_app, ConcreteCategory.comp_apply]
  have h1 : (curry (curry ((α_ (Δ[1] : SSet.{u}) (pointedObjects C : SSet.{u})
      ((ihom C).obj D)).inv ≫ (uncurry (pointedObjects C).ι ▷ (ihom C).obj D) ≫
        (ihom.ev C).app D))).app (op ⦋0⦌) (functionSpaceVertexEquiv C D F) =
      functionSpaceVertexEquiv (pointedObjects C : SSet.{u}) ((ihom (Δ[1] : SSet.{u})).obj D)
        ((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F) := by
    simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, ← SSet.yonedaEquiv_comp, Category.assoc,
      hcurry]
  rw [h1]
  exact (functionSpaceVertexEquiv_post ((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F)
    (cofiberFunctor s)).trans (by rw [Category.assoc])

private theorem isEquivalenceEdge_of_isFinal {C : SSet.{u}} [C.Quasicategory]
    {e : (Δ[1] : SSet.{u}) ⟶ C}
    (h₀ : IsFinal C (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (h₁ : IsFinal C (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsEquivalenceEdge e := by
  have hsrc : C.δ 1 (SSet.yonedaEquiv e) = e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const]
  have htgt : C.δ 0 (SSet.yonedaEquiv e) = e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const]
  obtain ⟨t₀⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (hsrc ▸ h₀)).isTerminal_homotopyCategory
  obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 (htgt ▸ h₁)).isTerminal_homotopyCategory
  exact ⟨⟨t₀.from _, t₀.hom_ext _ _, t₁.hom_ext _ _⟩⟩

private theorem isZero_cofiber_of_isEquivalenceEdge {D : SSet.{u}} [D.Quasicategory]
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D} (hσ : IsCofiberSequence σ)
    (he : IsEquivalenceEdge (SSet.ι₀ ≫ σ)) :
    IsZero D (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
  have hbot : IsEquivalenceEdge (SSet.ι₁ ≫ σ) :=
    (isPushoutSquare_iff_isEquivalenceEdge_ι₁ σ he).1 hσ.2
  let e := SSet.Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ σ))
  have hsrc : D.δ 1 (SSet.yonedaEquiv (SSet.ι₁ ≫ σ)) = σ.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  have htgt : D.δ 0 (SSet.yonedaEquiv (SSet.ι₁ ≫ σ)) = σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  have : IsIso (HomotopyCategory.homMk e) := hbot
  exact isZero_of_nonempty_iso hσ.1
    ⟨eqToIso (congrArg HomotopyCategory.mk hsrc.symm) ≪≫ asIso (HomotopyCategory.homMk e) ≪≫
      eqToIso (congrArg HomotopyCategory.mk htgt)⟩

private theorem isExcisive_cofiberOnPointedObjects_vertex {C D : SSet.{u}} [C.Quasicategory]
    (hD : IsStableQuasicategory D)
    {s : (ihom (Δ[1] : SSet.{u})).obj D ⟶ (cofiberSequences D : SSet.{u})}
    (hs : s ≫ topEdge D = 𝟙 _) {F : C ⟶ D} (hF : IsExcisive F) :
    IsExcisive ((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F ≫ cofiberFunctor s) := by
  let : D.Quasicategory := hD.quasicategory
  have hDs : IsStable D := .of_isStableQuasicategory hD
  have hG : IsExcisive ((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F) := by
    rw [isExcisive_iff_evalAtVertex hDs.admitsPullbacks]
    intro k
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    rw [Category.assoc, ihom_map_comp_evalAtVertex]
    match i with
    | 0 =>
      intro σ _
      have hedge (e : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) :
          IsEquivalenceEdge (e ≫ σ ≫ (pointedObjects C).ι ≫
            evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C ≫ F) := by
        rw [← Category.assoc _ _ F, ← Category.assoc _ _ F, ← Category.assoc _ _ F]
        refine UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor ?_ F
        refine isEquivalenceEdge_of_isFinal ?_ ?_
        · exact PointedGroupEMDefinition.pointedObjects_source_isFinal
            ((e ≫ σ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        · exact PointedGroupEMDefinition.pointedObjects_source_isFinal
            ((e ≫ σ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
      exact isPullbackSquare_of_isEquivalenceEdge_ι _ (hedge SSet.ι₀) (hedge SSet.ι₁)
    | 1 =>
      intro σ hσ
      have ht : ∃ t, IsFinal C t :=
        ⟨_, PointedGroupEMDefinition.pointedObjects_source_isFinal
          (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))⟩
      have hσ' : IsPushoutSquare (σ ≫ pointedObjectsTarget C) :=
        (isPushoutSquare_iff_pointedObjectsTarget ht σ).1 hσ
      have htgt : evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) C = arrowEndpoint C 1 := rfl
      simpa only [pointedObjectsTarget, Category.assoc, htgt] using
        hF (σ ≫ pointedObjectsTarget C) hσ'
  let : ((ihom (Δ[1] : SSet.{u})).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hArr : IsStable ((ihom (Δ[1] : SSet.{u})).obj D) := IsStable.functorCategory _ hDs
  obtain ⟨r, hr⟩ := exists_section_of_trivialKanFibrations (trivialKanFibrations_arrowsFromZero hDs.1)
  have hadj := isQuasicategoryLeftAdjoint_cofiberFunctor hDs.1 hs (G := r ≫ (arrowsFromZero D).ι)
    (by rw [Category.assoc, hr]) fun x => (mem_fullSubcategory_obj_zero _ _).1 (r.app _ x).2
  intro σ hσ
  have hpb : IsPullbackSquare (σ ≫ (pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F) :=
    hG σ hσ
  have hpo : IsPushoutSquare (σ ≫ (pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F) :=
    (hArr.isPushoutSquare_iff_isPullbackSquare _).2 hpb
  have hpo' : IsPushoutSquare
      (σ ≫ (pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F ≫ cofiberFunctor s) := by
    unfold IsPushoutSquare at hpo ⊢
    simpa only [Category.assoc] using hadj.isColimitDiagram_comp _ hpo
  exact (hDs.isPushoutSquare_iff_isPullbackSquare _).1 hpo'

private theorem isReduced_cofiberOnPointedObjects_vertex {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {s : (ihom (Δ[1] : SSet.{u})).obj D ⟶ (cofiberSequences D : SSet.{u})}
    (hs : s ≫ topEdge D = 𝟙 _) (F : C ⟶ D) :
    IsReduced ((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F ≫ cofiberFunctor s) := by
  intro x hx
  let a : (Δ[1] : SSet.{u}) ⟶ C := (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm x.1
  have ha₀ : IsFinal C (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    have h := PointedGroupEMDefinition.pointedObjects_source_isFinal x
    rwa [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  have ha₁ : IsFinal C (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    have h := (isFinal_pointedObjects_iff x).1 hx
    rwa [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  have haF : IsEquivalenceEdge (a ≫ F) :=
    UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor
      (isEquivalenceEdge_of_isFinal ha₀ ha₁) F
  let y : ((ihom (Δ[1] : SSet.{u})).obj D) _⦋0⦌ :=
    ((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌) x
  have hy : y = functionSpaceVertexEquiv (Δ[1] : SSet.{u}) D (a ≫ F) := by
    dsimp only [y, a]
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ← functionSpaceVertexEquiv_post,
      Equiv.apply_symm_apply]
    rfl
  let σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D :=
    (functionSpaceVertexEquiv _ D).symm ((s ≫ (cofiberSequences D).ι).app (op ⦋0⦌) y)
  have hσ : IsCofiberSequence σ := (mem_fullSubcategory_obj_zero _ _).1 (s.app (op ⦋0⦌) y).2
  have htop : SSet.ι₀ ≫ σ = a ≫ F := by
    apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) D).injective
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply, ← hy]
    change (s ≫ topEdge D).app (op ⦋0⦌) y = y
    rw [hs]
    rfl
  have hz : IsZero D (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
    isZero_cofiber_of_isEquivalenceEdge hσ (htop.symm ▸ haF)
  have hval : ((pointedObjects C).ι ≫ (ihom (Δ[1] : SSet.{u})).map F ≫ cofiberFunctor s).app
      (op ⦋0⦌) x = σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv σ, Equiv.apply_symm_apply]
    rfl
  rw [hval]
  exact hz.2

/-- When `D` is stable, evaluating on pointed arrows and taking cofibers along a section `s` of
the top edge of cofiber sequences restricts to a map from excisive functors `C ⟶ D` to reduced
excisive functors `C∗ ⟶ D`. -/
noncomputable def cofiberReduction (C : SSet.{u}) [C.Quasicategory] {D : SSet.{u}}
    (hD : IsStableQuasicategory D)
    (s : (ihom (Δ[1] : SSet.{u})).obj D ⟶ (cofiberSequences D : SSet.{u}))
    (hs : s ≫ topEdge D = 𝟙 _) :
    (excisiveFunctors C D : SSet.{u}) ⟶ (reducedExcisiveFunctors (pointedObjects C) D : SSet.{u}) :=
  Subcomplex.lift ((excisiveFunctors C D).ι ≫ cofiberOnPointedObjects C s) <| by
    let : D.Quasicategory := hD.quasicategory
    refine le_inf ?_ ?_
    · refine range_le_fullSubcategory_of_vertices _ _ fun x => ?_
      obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv C D).surjective x.1
      have hFe : IsExcisive F := by
        have hx := (mem_fullSubcategory_obj_zero _ _).1 x.2
        change IsExcisive ((functionSpaceVertexEquiv C D).symm x.1) at hx
        rwa [← hF, Equiv.symm_apply_apply] at hx
      change IsExcisive ((functionSpaceVertexEquiv _ D).symm
        ((cofiberOnPointedObjects C s).app (op ⦋0⦌) x.1))
      rw [← hF, cofiberOnPointedObjects_app, Equiv.symm_apply_apply]
      exact isExcisive_cofiberOnPointedObjects_vertex hD hs hFe
    · refine range_le_fullSubcategory_of_vertices _ _ fun x => ?_
      obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv C D).surjective x.1
      change IsReduced ((functionSpaceVertexEquiv _ D).symm
        ((cofiberOnPointedObjects C s).app (op ⦋0⦌) x.1))
      rw [← hF, cofiberOnPointedObjects_app, Equiv.symm_apply_apply]
      exact isReduced_cofiberOnPointedObjects_vertex hs F

/-- On the ambient functor categories, `cofiberReduction` agrees with `cofiberOnPointedObjects`. -/
theorem cofiberReduction_ι (C : SSet.{u}) [C.Quasicategory] {D : SSet.{u}}
    (hD : IsStableQuasicategory D)
    (s : (ihom (Δ[1] : SSet.{u})).obj D ⟶ (cofiberSequences D : SSet.{u}))
    (hs : s ≫ topEdge D = 𝟙 _) :
    cofiberReduction C hD s hs ≫ (reducedExcisiveFunctors (pointedObjects C) D).ι =
      (excisiveFunctors C D).ι ≫ cofiberOnPointedObjects C s :=
  Subcomplex.lift_ι _ _

end HigherAlgebra.Excision
