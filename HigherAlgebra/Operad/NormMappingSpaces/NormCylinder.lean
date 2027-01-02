module

public import HigherAlgebra.Operad.NormMappingSpaces.NormComparison
public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherAlgebra.Quasicategory.SectionsOfCylinders
import HigherAlgebra.Operad.BaseChange
import HigherAlgebra.Quasicategory.SectionSpaceFibers
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Mapping spaces over an active edge in a norm

Let `E` be a norm of a fibration of ∞-operads `D` along a coCartesian fibration `C`. We describe the
sections of `E` over an active edge `φ` with fixed values `v₀` and `v₁` at the endpoints. A cylinder
of coCartesian edges in `C` over `φ` identifies them with a mapping space in the simplicial set of
functors to the base change of `D` along `φ` (`exists_normCylinder`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.Operad HigherAlgebra.Quasicategory
  HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.SimplicialMap LeanFormalizations.Quasicategories
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherAlgebra.Operad.Corolla
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.NormMappingSpaces

variable {O C D E P : SSet.{u}} {p : C ⟶ O} {q : D ⟶ O} {qE : E ⟶ O} {β : pullback qE p ⟶ D}

/-- The value of `normSections` at a map over `O`. -/
private theorem sectionAt_normSections (hβ : β ≫ q = pullback.snd qE p ≫ p) {A A' K : SSet.{u}}
    {d : A' ⟶ A} {f : A ⟶ O} {g : A' ⟶ C} {b : A' ⟶ O} (hd : d ≫ f = b) (hg : g ≫ p = b)
    (s : K ⟶ sectionSpace qE f) (x : K _⦋0⦌) {e : A' ⟶ E} (he : d ≫ sectionAt s x = e) :
    sectionAt (s ≫ normSections hβ hd hg hg) x =
      pullback.lift e g (by rw [← he, Category.assoc, sectionAt_comp, hd, hg]) ≫ β := by
  subst he
  rw [sectionAt, sectionSpaceHomEquiv_normSections, normFamily, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · simp

private theorem normSections_restrictTo (hβ : β ≫ q = pullback.snd qE p ≫ p) {A A' B : SSet.{u}}
    {d : A' ⟶ A} {f : A ⟶ O} {g : A' ⟶ C} {b : A' ⟶ O} (hd : d ≫ f = b) (hg : g ≫ p = b)
    {k : B ⟶ A'} {d' : B ⟶ A} {g' : B ⟶ C} {b' : B ⟶ O} (hk : k ≫ d = d') (hk' : k ≫ g = g')
    (hd' : d' ≫ f = b') (hg' : g' ≫ p = b') (h : k ≫ b = b') :
    normSections hβ hd hg hg ≫ sectionSpaceRestrictTo q k h = normSections hβ hd' hg' hg' := by
  rw [← sectionSpaceRestrictTo_normSections hβ hd hg hg hd' hg' hg' (k := 𝟙 A)
    (by rw [hk, Category.comp_id]) (Category.id_comp f) hk' h, sectionSpaceRestrictTo_id,
    Category.id_comp]

variable [O.Quasicategory] [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}}

/-- Let `m` be a cylinder of `p`-coCartesian edges over an active edge `φ` that begins with an
equivalence to the fiber of `p`. Then the simplicial set `R` of sections of `E` over `φ` with values
`v₀` and `v₁` at the endpoints is equivalent to a mapping space in the simplicial set of functors
from `P` to the base change of `D` along `φ`. The equivalence is given by `β` and `m`. -/
theorem exists_normCylinder (hO : IsInfinityOperad r) (hp : IsCocartesianFibration p)
    (hC : IsInfinityOperad (p ≫ r)) (hD : IsInfinityOperad (q ≫ r))
    (hq : IsOperadFibration (q ≫ r) r q) (hE : IsInfinityOperad (qE ≫ r))
    (hqE : IsOperadFibration (qE ≫ r) r qE) {hβ : β ≫ q = pullback.snd qE p ≫ p}
    (hN : ∀ {A : SSet.{u}} [A.Quasicategory] (f : A ⟶ O), IsInfinityOperad (f ≫ r) →
      IsOperadMap (f ≫ r) r f →
      ∃ Φ : (relativeAlgebraSubcomplex r f qE : SSet.{u}) ⟶
          (relativeAlgebraSubcomplex r (pullback.snd f p ≫ p) q : SSet.{u}),
        Φ ≫ (relativeAlgebraSubcomplex r (pullback.snd f p ≫ p) q).ι =
          (relativeAlgebraSubcomplex r f qE).ι ≫ normMap hβ f ∧ categoricalEquivalences Φ)
    {φ : (Δ[1] : SSet.{u}) ⟶ O} {N : FinitePointed.{u}} (hφ : φ ≫ r = activeEdge N ≫ corollaProj N)
    {m : P ⊗ Δ[1] ⟶ C} (hm : snd P Δ[1] ≫ φ = m ≫ p)
    (hmc : ∀ x, HigherToposTheory.IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ m))
    {e : P ⟶ strictFiber p (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))}
    (he : categoricalEquivalences e) (h₀ : e ≫ pullback.fst _ _ = ι₀ ≫ m)
    {v₀ : (strictFiber qE (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) _⦋0⦌}
    {v₁ : (strictFiber qE (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) _⦋0⦌}
    {f g : P ⟶ pullback φ q} (hf : f ≫ pullback.fst φ q = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (hg : g ≫ pullback.fst φ q = SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (hf' : ∀ w, f ≫ pullback.snd φ q =
      pullback.lift (SSet.const ((pullback.fst qE _).app (op ⦋0⦌) v₀)) (ι₀ ≫ m) w ≫ β)
    (hg' : ∀ w, g ≫ pullback.snd φ q =
      pullback.lift (SSet.const ((pullback.fst qE _).app (op ⦋0⦌) v₁)) (ι₁ ≫ m) w ≫ β)
    {ev₀ : sectionSpace qE φ ⟶ strictFiber qE _} {ev₁ : sectionSpace qE φ ⟶ strictFiber qE _}
    (he₀ : ev₀ ≫ pullback.fst _ _ =
      leftCylinderEndpoint 0 _ ≫ (sectionSpaceHomEquiv qE φ _ (𝟙 _)).val)
    (he₁ : ev₁ ≫ pullback.fst _ _ =
      leftCylinderEndpoint 1 _ ≫ (sectionSpaceHomEquiv qE φ _ (𝟙 _)).val)
    {R : SSet.{u}} {i : R ⟶ sectionSpace qE φ} {t : R ⟶ Δ[0]} (sq : IsPullback i t (lift ev₀ ev₁)
      (SSet.const (Y := strictFiber qE _ ⊗ strictFiber qE _) (v₀, v₁)))
    {G : P ⊗ ((Δ[1] : SSet.{u}) ⊗ R) ⟶ pullback φ q}
    (hG : G ≫ pullback.fst φ q = snd _ _ ≫ fst _ _)
    (hG' : (α_ _ _ _).hom ≫ G ≫ pullback.snd φ q = normFamily β rfl hm.symm
      (sectionSpaceHomEquiv qE φ R i).val (sectionSpaceHomEquiv qE φ R i).property) :
    ∃ ψ : R ⟶ cylinderMappingFiber (functionSpaceVertexEquiv P _ f)
        (functionSpaceVertexEquiv P _ g),
      (cylinderMappingFiberHomEquiv _ _ ψ).val = curry G ∧ R.KanComplex ∧
        HasSimplicialHomotopyInverse ψ := by
  have hX : SSet.const (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = stdSimplex.δ 1 ≫ φ := by
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp]
  obtain ⟨e₀, hec, h₀⟩ : ∃ e₀ : P ⟶ pullback (stdSimplex.δ 1 ≫ φ) p,
      categoricalEquivalences e₀ ∧ e₀ ≫ pullback.snd _ _ = ι₀ ≫ m :=
    ⟨e ≫ (pullbackSymmetry _ _).hom ≫ (pullback.congrHom hX rfl).hom,
      categoricalEquivalences.comp_mem _ _ he (MorphismProperty.of_isIso _ _), by simpa using h₀⟩
  have hv₀ := strictFiber_over v₀
  have hv₁ := strictFiber_over v₁
  obtain ⟨x, hx⟩ := exists_sectionAt_eq _ ((SSet.const_comp _ qE).trans (by rw [hv₀, hX]))
  obtain ⟨y, hy⟩ := exists_sectionAt_eq (a := stdSimplex.δ 0 ≫ φ) (SSet.const _)
    (by rw [SSet.const_comp, hv₁, stdSimplex.δ_zero_eq_const, SSet.const_comp])
  have sqE := isPullback_sectionSpaceRestrictTo_vertices (hx _) (hy _) he₀ he₁ sq
  let T : P ⟶ pullback (stdSimplex.δ 0 ≫ φ) p :=
    pullback.lift (stdSimplex.isTerminalObj₀.from _) (ι₁ ≫ m) (by
      rw [Category.assoc, ← hm, ι₁_snd_assoc, stdSimplex.δ_zero_eq_const,
        ← SSet.comp_const (stdSimplex.isTerminalObj₀.from P), Category.assoc])
  let L : P ⊗ Δ[1] ⟶ pullback φ p := pullback.lift (snd _ _) m hm
  have hT : ι₁ ≫ snd P Δ[1] ≫ φ = T ≫ pullback.snd _ _ ≫ p := by
    rw [pullback.lift_snd_assoc, Category.assoc, hm]
  have hT₀ : ι₀ ≫ snd P Δ[1] ≫ φ = e₀ ≫ pullback.snd _ _ ≫ p := by
    rw [reassoc_of% h₀, hm]
  have hL₀ : e₀ ≫ baseChangeMap (r := stdSimplex.δ 1) rfl p = ι₀ ≫ L := by
    apply pullback.hom_ext
    · simp only [L, baseChangeMap_fst, Category.assoc, pullback.lift_fst, stdSimplex.δ_one_eq_const,
        SSet.comp_const, ι₀_snd]
    · simp only [L, baseChangeMap_snd, Category.assoc, pullback.lift_snd, h₀]
  have hL₁ : T ≫ baseChangeMap (r := stdSimplex.δ 0) rfl p = ι₁ ≫ L := by
    apply pullback.hom_ext
    · simp only [L, baseChangeMap_fst, Category.assoc, pullback.lift_fst,
        stdSimplex.δ_zero_eq_const, SSet.comp_const, ι₁_snd]
    · simp only [L, baseChangeMap_snd, T, Category.assoc, pullback.lift_snd]
  have hL : L ≫ pullback.snd φ p ≫ p = snd _ _ ≫ φ := by rw [pullback.lift_snd_assoc, hm]
  obtain ⟨R', j, t', sqD⟩ : ∃ (R' : SSet.{u}) (j : R' ⟶ _) (t' : R' ⟶ Δ[0]), IsPullback j t' (lift
      (sectionSpaceRestrictTo q (baseChangeMap (r := stdSimplex.δ 1) rfl p)
        (baseChangeMap_snd_assoc rfl p p))
      (sectionSpaceRestrictTo q (baseChangeMap (r := stdSimplex.δ 0) rfl p)
        (baseChangeMap_snd_assoc rfl p p)))
      (lift (x ≫ normMap hβ (stdSimplex.δ 1 ≫ φ)) (y ≫ normMap hβ (stdSimplex.δ 0 ≫ φ))) :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  let m₁ : R ⟶ R' := sqD.lift (i ≫ normMap hβ φ) t (by
    rw [Category.assoc, comp_lift, ← restrictTo_normMap, ← restrictTo_normMap, ← lift_map,
      reassoc_of% sqE.w, lift_map])
  obtain ⟨ι, sqι, hι⟩ := exists_isPullback_cylinderMappingFiber hf hg hT₀ hT
    (x := (x ≫ normMap hβ _) ≫ sectionSpaceRestrictTo q e₀ rfl)
    (y := (y ≫ normMap hβ _) ≫ sectionSpaceRestrictTo q T rfl) (by
      rw [sectionAt_restrictTo, sectionAt_normSections hβ _ _ x _ rfl, hf' (by
        rw [Category.assoc, ← hm, ι₀_snd_assoc, SSet.const_comp, SSet.const_comp, hv₀]),
        ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [hx, h₀, SSet.comp_const]) (by
      rw [sectionAt_restrictTo, sectionAt_normSections hβ _ _ y _ rfl, hg' (by
        rw [Category.assoc, ← hm, ι₁_snd_assoc, SSet.const_comp, SSet.const_comp, hv₁]),
        ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [hy, T, SSet.comp_const])
  have hr : sectionSpaceRestrictTo q L hL ≫
      lift (sectionSpaceRestrictTo q ι₀ hT₀) (sectionSpaceRestrictTo q ι₁ hT) =
        lift (sectionSpaceRestrictTo q (baseChangeMap (r := stdSimplex.δ 1) rfl p)
            (baseChangeMap_snd_assoc rfl p p))
          (sectionSpaceRestrictTo q (baseChangeMap (r := stdSimplex.δ 0) rfl p)
            (baseChangeMap_snd_assoc rfl p p)) ≫
            (sectionSpaceRestrictTo q e₀ rfl ⊗ₘ sectionSpaceRestrictTo q T rfl) := by
    rw [lift_map, comp_lift]
    simp only [sectionSpaceRestrictTo_comp]
    exact congrArg₂ lift (sectionSpaceRestrictTo_congr q hL₀.symm _ _)
      (sectionSpaceRestrictTo_congr q hL₁.symm _ _)
  let m₂ := sqι.lift (j ≫ sectionSpaceRestrictTo q L hL) (stdSimplex.isTerminalObj₀.from _) (by
    rw [Category.assoc, hr, reassoc_of% sqD.w, lift_map]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hψ : (m₁ ≫ m₂) ≫ ι = i ≫ normSections hβ rfl hm.symm hm.symm := by
    rw [Category.assoc, sqι.lift_fst, sqD.lift_fst_assoc, Category.assoc]
    exact congrArg (i ≫ ·) (normSections_restrictTo hβ _ _ (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _) _ _ _)
  have hqE' := (isCategoricalFibration_iff_categoricalFibrations qE).1 hqE.2
  have : InnerFibration q := IsCategoricalFibration.innerFibration hq.2
  have : InnerFibration (pullback.fst φ q) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback φ q).flip (mem_innerFibrations q))
  have : (pullback φ q).Quasicategory := quasicategory_of_innerFibration (pullback.fst φ q)
  have := functorSimplicialSet_quasicategory P (pullback φ q)
  have := cylinderMappingFiber_kanComplex (functionSpaceVertexEquiv P _ f)
    (functionSpaceVertexEquiv P _ g)
  have : R.Quasicategory := by
    have hs := categoricalFibrations_lift_sectionSpaceRestrictTo (stdSimplex.δ 1) (stdSimplex.δ 0)
      (π := 𝟙 _) stdSimplex.δ_one_eq_const stdSimplex.δ_zero_eq_const hqE' (b := φ) rfl rfl
    have := IsCategoricalFibration.innerFibration
      ((isCategoricalFibration_iff_categoricalFibrations _).2 (categoricalFibrations.of_isPullback
        sqE hs))
    exact quasicategory_of_innerFibration t
  suffices h : categoricalEquivalences (m₁ ≫ m₂) by
    have : R.KanComplex := (kanComplex_iff_of_categoricalEquivalences h).2 inferInstance
    exact ⟨m₁ ≫ m₂, uncurry_injective (pullback.hom_ext (by rw [(hι _).2, uncurry_curry, hG]) (by
        rw [uncurry_curry, ← cancel_epi (α_ _ _ _).hom, ← (hι _).1, hψ, hG',
          sectionSpaceHomEquiv_normSections])), this,
      (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 h⟩
  refine categoricalEquivalences.comp_mem _ _ ?_ ?_
  · exact categoricalEquivalences_normMap_fiber hO hp hC hO
      (hO.1.isOperadFibration_of_isCocartesianFibration hp).1 hD hq hE hqE hN hφ sqE sqD
      (sqD.lift_fst _ _ _)
  · have hk (k : Fin 2) (d) (h : stdSimplex.δ.{u} k = d) :
        IsPullback (baseChangeMap (r := stdSimplex.δ k) rfl p) (pullback.fst _ _)
          (pullback.fst φ p) d :=
      h ▸ (isPullback_baseChangeMap rfl p).flip
    exact categoricalEquivalences_fiber_of_isCocartesianEdge
      ((isCategoricalFibration_iff_categoricalFibrations q).1 hq.2)
      (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback φ p).flip hp)
      (hk 1 _ stdSimplex.δ_one_eq_const) (hk 0 _ stdSimplex.δ_zero_eq_const)
      (pullback.lift_fst _ _ _) (fun c ↦ isCocartesianEdge_of_isPullback
        (IsPullback.of_hasPullback φ p).flip _ (by
          rw [Category.assoc, pullback.lift_snd]
          exact hmc c)) hec hL₀ hL₁ _ _ _ _ _ _ _ sqD sqι (sqι.lift_fst _ _ _)

end HigherAlgebra.Operad.NormMappingSpaces
