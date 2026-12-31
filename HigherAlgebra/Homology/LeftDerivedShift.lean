module

public import HigherAlgebra.Homology.DimensionShifting
public import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.Algebra.Homology.Augment

/-!
# Dimension shifting for left derived functors

Let `f : A ⥤ B` be a right exact functor between abelian categories, where `A` has enough projective
objects. We prove that the left derived functor `Lₙ₊₁ f` is a dimension shift of `Lₙ f`.

Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence with `X₂` projective. A projective resolution
of `X₁` followed by the map `X₁ ⟶ X₂` is a projective resolution of `X₃`. Both resolutions have the
same terms up to a shift of the degrees, and this gives the connecting maps.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v₁ v₂ u₁ u₂

namespace HigherAlgebra.Homology

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [EnoughProjectives A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]

/-- The augmentation of the chosen resolution, as a map between objects of `A`. -/
private noncomputable abbrev ε (a : A) : (projectiveResolution a).complex.X 0 ⟶ a :=
  (projectiveResolution a).π.f 0

private noncomputable abbrev lift {a b : A} (u : a ⟶ b) :
    (projectiveResolution a).complex ⟶ (projectiveResolution b).complex :=
  ProjectiveResolution.lift u (projectiveResolution a) (projectiveResolution b)

/- The next two statements are rules of `ProjectiveResolution`, stated for maps between objects
of `A`, so that they can be used for rewriting. -/

private theorem d_ε (a : A) : (projectiveResolution a).complex.d 1 0 ≫ ε a = 0 :=
  (projectiveResolution a).complex_d_comp_π_f_zero

private theorem lift_ε {a b : A} (u : a ⟶ b) : (lift u).f 0 ≫ ε b = ε a ≫ u :=
  ProjectiveResolution.lift_commutes_zero _ _ _

/-- The resolution of `X₁` followed by `X₁ ⟶ X₂`. -/
private noncomputable abbrev spliced (S : ShortComplex A) : ChainComplex A ℕ :=
  (projectiveResolution S.X₁).complex.augment (ε S.X₁ ≫ S.f)
    (by rw [← Category.assoc, d_ε, zero_comp])

private noncomputable abbrev splicedπ (S : ShortComplex A) :
    spliced S ⟶ (ChainComplex.single₀ A).obj S.X₃ :=
  (ChainComplex.toSingle₀Equiv (spliced S) S.X₃).symm ⟨S.g, by
    change (ε S.X₁ ≫ S.f) ≫ S.g = 0
    rw [Category.assoc, S.zero, comp_zero]⟩

private theorem splicedπ_f_zero (S : ShortComplex A) : (splicedπ S).f 0 = S.g :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := spliced S) (X := S.X₃) S.g _

private theorem spliced_exactAt (S : ShortComplex A) (hS : S.ShortExact) (n : ℕ) :
    (spliced S).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
  match n with
  | 0 =>
    have := hS.mono_f
    let ψ : ShortComplex.mk _ _ (d_ε S.X₁) ⟶ (spliced S).sc' 2 1 0 :=
      { τ₁ := 𝟙 _
        τ₂ := 𝟙 _
        τ₃ := S.f
        comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
        comm₂₃ := Category.id_comp _ }
    have : Epi ψ.τ₁ := inferInstanceAs (Epi (𝟙 _))
    have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have : Mono ψ.τ₃ := inferInstanceAs (Mono S.f)
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1 (projectiveResolution S.X₁).exact₀
  | n + 1 => exact (projectiveResolution S.X₁).exact_succ n

/-- The spliced complex is a resolution of `X₃`. -/
private noncomputable def splicedResolution (S : ShortComplex A) (hS : S.ShortExact)
    (hp : Projective S.X₂) : ProjectiveResolution S.X₃ where
  complex := spliced S
  projective n := match n with
    | 0 => hp
    | n + 1 => (projectiveResolution S.X₁).projective n
  π := splicedπ S
  quasiIso := ⟨fun n ↦ by
    have w : (ε S.X₁ ≫ S.f) ≫ S.g = 0 := by rw [Category.assoc, S.zero, comp_zero]
    match n with
    | 0 =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine (ShortComplex.exact_and_epi_g_iff_of_iso
          (S₂ := ShortComplex.mk _ _ w) ?_).2 ⟨?_, hS.epi_g⟩
        · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            ((Category.id_comp _).trans (Category.comp_id _).symm) ((Category.id_comp _).trans
              ((splicedπ_f_zero S).symm.trans (Category.comp_id _).symm))
        let ψ : ShortComplex.mk _ _ w ⟶ S :=
          { τ₁ := ε S.X₁
            τ₂ := 𝟙 _
            τ₃ := 𝟙 _
            comm₁₂ := (Category.comp_id _).symm
            comm₂₃ := (Category.id_comp _).trans (Category.comp_id _).symm }
        have : Epi ψ.τ₁ := inferInstanceAs (Epi ((projectiveResolution S.X₁).π.f 0))
        have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
        have : Mono ψ.τ₃ := inferInstanceAs (Mono (𝟙 _))
        exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2 hS.exact
      all_goals rfl
    | n + 1 =>
      rw [quasiIsoAt_iff_exactAt']
      · exact spliced_exactAt S hS n
      · apply ChainComplex.exactAt_succ_single_obj⟩

/-- A map of short exact sequences gives a map of the spliced complexes. -/
private noncomputable def splicedMap {S S' : ShortComplex A} (φ : S ⟶ S') :
    spliced S ⟶ spliced S' where
  f n := match n with
    | 0 => φ.τ₂
    | n + 1 => (lift φ.τ₁).f n
  comm' i j h := by
    obtain rfl : j + 1 = i := h
    match j with
    | 0 =>
      change (lift φ.τ₁).f 0 ≫ ε S'.X₁ ≫ S'.f = (ε S.X₁ ≫ S.f) ≫ φ.τ₂
      rw [← Category.assoc, lift_ε, Category.assoc, Category.assoc, φ.comm₁₂]
    | j + 1 => exact (lift φ.τ₁).comm (j + 1) j

variable (f : A ⥤ B) [f.Additive]

/-- The left derived functors, computed with the spliced complex. -/
private noncomputable def leftDerivedIsoSpliced (S : ShortComplex A) (hS : S.ShortExact)
    (hp : Projective S.X₂) (n : ℕ) : (f.leftDerived n).obj S.X₃ ≅
      ((f.mapHomologicalComplex (.down ℕ)).obj (spliced S)).homology n :=
  (splicedResolution S hS hp).isoLeftDerivedObj f n

private theorem leftDerivedIsoSpliced_naturality {S S' : ShortComplex A} (hS : S.ShortExact)
    (hp : Projective S.X₂) (hS' : S'.ShortExact) (hp' : Projective S'.X₂) (φ : S ⟶ S') (n : ℕ) :
    (f.leftDerived n).map φ.τ₃ ≫ (leftDerivedIsoSpliced f S' hS' hp' n).hom =
      (leftDerivedIsoSpliced f S hS hp n).hom ≫
        homologyMap ((f.mapHomologicalComplex (.down ℕ)).map (splicedMap φ)) n :=
  ProjectiveResolution.isoLeftDerivedObj_hom_naturality φ.τ₃ (splicedResolution S hS hp)
    (splicedResolution S' hS' hp') (splicedMap φ) (by
      change φ.τ₂ ≫ (splicedπ S').f 0 = (splicedπ S).f 0 ≫ φ.τ₃
      rw [splicedπ_f_zero, splicedπ_f_zero]
      exact φ.comm₂₃) f n

/-- The homology of the spliced complex in degree `n + 2` is that of the resolution of `X₁` in
degree `n + 1`. -/
private noncomputable def splicedHomologyIso (S : ShortComplex A) (n : ℕ) :
    ((f.mapHomologicalComplex (.down ℕ)).obj (spliced S)).homology (n + 2) ≅
      ((f.mapHomologicalComplex (.down ℕ)).obj
        (projectiveResolution S.X₁).complex).homology (n + 1) :=
  (homologyFunctorIso' B (.down ℕ) (n + 3) (n + 2) (n + 1) (by simp) (by simp)).app
      ((f.mapHomologicalComplex (.down ℕ)).obj (spliced S)) ≪≫
    ((homologyFunctorIso' B (.down ℕ) (n + 2) (n + 1) n (by simp) (by simp)).app
      ((f.mapHomologicalComplex (.down ℕ)).obj (projectiveResolution S.X₁).complex)).symm

private theorem splicedHomologyIso_naturality {S S' : ShortComplex A} (φ : S ⟶ S') (n : ℕ) :
    homologyMap ((f.mapHomologicalComplex (.down ℕ)).map (splicedMap φ)) (n + 2) ≫
        (splicedHomologyIso f S' n).hom =
      (splicedHomologyIso f S n).hom ≫
        homologyMap ((f.mapHomologicalComplex (.down ℕ)).map (lift φ.τ₁)) (n + 1) := by
  have h₁ := (homologyFunctorIso' B (.down ℕ) (n + 3) (n + 2) (n + 1) (by simp)
    (by simp)).hom.naturality ((f.mapHomologicalComplex (.down ℕ)).map (splicedMap φ))
  have h₂ := (homologyFunctorIso' B (.down ℕ) (n + 2) (n + 1) n (by simp)
    (by simp)).inv.naturality ((f.mapHomologicalComplex (.down ℕ)).map (lift φ.τ₁))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm

section RightExact

variable [PreservesFiniteColimits f]

omit [PreservesFiniteColimits f] in
private theorem d_map_ε (S : ShortComplex A) :
    ((f.mapHomologicalComplex (.down ℕ)).obj (spliced S)).d 2 1 ≫ f.map (ε S.X₁) = 0 := by
  change f.map ((projectiveResolution S.X₁).complex.d 1 0) ≫ _ = 0
  exact (f.map_comp _ _).symm.trans ((congrArg f.map (d_ε S.X₁)).trans (f.map_zero _ _))

/-- The first homology of the spliced complex maps to `f X₁`. -/
private noncomputable def splicedHomologyOne (S : ShortComplex A) :
    ((f.mapHomologicalComplex (.down ℕ)).obj (spliced S)).homology 1 ⟶ f.obj S.X₁ :=
  homologyι _ 1 ≫ descOpcycles _ (f.map (ε S.X₁)) 2 (by simp) (d_map_ε f S)

omit [PreservesFiniteColimits f] in
private theorem splicedHomologyOne_naturality {S S' : ShortComplex A} (φ : S ⟶ S') :
    homologyMap ((f.mapHomologicalComplex (.down ℕ)).map (splicedMap φ)) 1 ≫
        splicedHomologyOne f S' = splicedHomologyOne f S ≫ f.map φ.τ₁ := by
  unfold splicedHomologyOne
  rw [homologyι_naturality_assoc, Category.assoc]
  congr 1
  rw [← cancel_epi (pOpcycles _ _), p_opcyclesMap_assoc, p_descOpcycles, p_descOpcycles_assoc]
  change f.map ((lift φ.τ₁).f 0) ≫ _ = _
  exact (f.map_comp _ _).symm.trans ((congrArg f.map (lift_ε φ.τ₁)).trans (f.map_comp _ _))

/-- The first homology of the spliced complex is the kernel of `f X₁ ⟶ f X₂`. -/
private theorem splicedHomologyOne_exact (S : ShortComplex A) :
    Mono (splicedHomologyOne f S) ∧ ∃ w : splicedHomologyOne f S ≫ f.map S.f = 0,
      (ShortComplex.mk _ _ w).Exact := by
  let C := (f.mapHomologicalComplex (.down ℕ)).obj (spliced S)
  let t : C.opcycles 1 ⟶ f.obj S.X₁ :=
    descOpcycles _ (f.map (ε S.X₁)) 2 (by simp) (d_map_ε f S)
  have ht : IsIso t := by
    have l₁ := C.opcyclesIsCokernel 2 1 (by simp)
    have l₂ := isColimitCoforkMapOfIsColimit' f (d_ε S.X₁)
      (projectiveResolution S.X₁).isColimitCokernelCofork
    have : t = (l₁.coconePointUniqueUpToIso l₂).hom := by
      rw [← cancel_epi (pOpcycles C 1)]
      refine (p_descOpcycles _ _ _ _ _).trans ?_
      exact (l₁.comp_coconePointUniqueUpToIso_hom l₂ WalkingParallelPair.one).symm
    rw [this]
    infer_instance
  have hf : t ≫ f.map S.f = C.fromOpcycles 1 0 :=
    (cancel_epi (pOpcycles C 1)).1 ((p_descOpcycles_assoc C _ _ _ _ _).trans
      ((f.map_comp _ _).symm.trans (p_fromOpcycles C 1 0).symm))
  have hd : splicedHomologyOne f S = homologyι C 1 ≫ t := rfl
  have w : splicedHomologyOne f S ≫ f.map S.f = 0 := by
    rw [hd, Category.assoc, hf]
    exact homologyι_comp_fromOpcycles C 1 0
  refine ⟨by rw [hd]; infer_instance, w, ?_⟩
  have e : (ShortComplex.mk _ _ (homologyι_comp_fromOpcycles C 1 0)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (C.homologyIsKernel 1 0 (by simp))
  refine (ShortComplex.exact_iff_of_iso ?_).1 e
  exact ShortComplex.isoMk (Iso.refl _) (@asIso _ _ _ _ t ht) (Iso.refl _) (Category.id_comp _)
    (hf.trans (Category.comp_id _).symm)

private noncomputable def leftDerivedShiftOne : DimensionShift (f.leftDerived 1) f where
  δ S hS hp := (leftDerivedIsoSpliced f S hS hp 1).hom ≫ splicedHomologyOne f S
  naturality hS hp hS' hp' φ := by
    rw [reassoc_of% (leftDerivedIsoSpliced_naturality f hS hp hS' hp' φ 1), Category.assoc,
      splicedHomologyOne_naturality]
  mono S hS hp := by
    have := (splicedHomologyOne_exact f S).1
    exact mono_comp _ _
  comp_eq_zero S hS hp := by
    obtain ⟨w, -⟩ := (splicedHomologyOne_exact f S).2
    rw [Category.assoc, w, comp_zero]
  exact S hS hp := by
    obtain ⟨w, h⟩ := (splicedHomologyOne_exact f S).2
    refine (ShortComplex.exact_iff_of_iso ?_).1 h
    exact ShortComplex.isoMk (leftDerivedIsoSpliced f S hS hp 1).symm (Iso.refl _) (Iso.refl _)
      ((Iso.inv_hom_id_assoc _ _).trans (Category.comp_id _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The left derived functor `Lₙ₊₁ f` of a right exact functor is a dimension shift of `Lₙ f`. -/
theorem nonempty_dimensionShift_leftDerived (n : ℕ) :
    Nonempty (DimensionShift (f.leftDerived (n + 1)) (f.leftDerived n)) := by
  match n with
  | 0 => exact ⟨(leftDerivedShiftOne f).ofIso f.leftDerivedZeroIsoSelf.symm⟩
  | n + 1 =>
    refine ⟨.ofIsIso (fun S hS hp ↦ (leftDerivedIsoSpliced f S hS hp (n + 2)).hom ≫
      (splicedHomologyIso f S n).hom ≫
        ((projectiveResolution S.X₁).isoLeftDerivedObj f (n + 1)).inv) ?_
        (fun S hS hp ↦ inferInstance) fun X hX ↦ f.isZero_leftDerived_obj_projective_succ n X⟩
    intro S S' hS hp hS' hp' φ
    rw [reassoc_of% (leftDerivedIsoSpliced_naturality f hS hp hS' hp' φ (n + 2)), Category.assoc,
      Category.assoc, ProjectiveResolution.isoLeftDerivedObj_inv_naturality φ.τ₁ _
        (projectiveResolution S'.X₁) _ (ProjectiveResolution.lift_commutes_zero _ _ _),
      reassoc_of% (splicedHomologyIso_naturality f φ n)]
    rfl

end RightExact

end HigherAlgebra.Homology
