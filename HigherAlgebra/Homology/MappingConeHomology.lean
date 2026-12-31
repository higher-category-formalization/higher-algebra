module

public import HigherAlgebra.Homology.MappingCone
public import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.CommSq

/-!
# The homology of a mapping cone

Let `K` be a mapping cone of a map `f : X ⟶ Y` of chain complexes in an abelian category. We prove
that the homology of `X`, `Y` and `K` forms a long exact sequence.

Let `E` be a mapping cone of the identity of `X`. Then `K` is the pushout of `f` along the inclusion
of `X` in `E`. So there is a short exact sequence `X ⟶ Y ⊞ E ⟶ K`. The complex `E` is contractible,
and hence the homology of `Y ⊞ E` is that of `Y`.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherAlgebra.IsMappingCone

/-- Additive functors preserve mapping cones. -/
theorem map {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    [HasBinaryBiproducts A] {X Y K : ChainComplex A ℤ} {f : X ⟶ Y} {i : Y ⟶ K}
    {j : ∀ n : ℤ, X.X (n - 1) ⟶ K.X n} (h : IsMappingCone f i j) (F : A ⥤ B) [F.Additive] :
    IsMappingCone ((F.mapHomologicalComplex (.down ℤ)).map f)
      ((F.mapHomologicalComplex (.down ℤ)).map i) fun n => F.map (j n) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have (P Q : A) : PreservesColimit (pair P Q) F := inferInstance
  refine fun n => ⟨⟨mapIsColimitOfPreservesOfIsColimit F _ _ (h n).1.some⟩, ?_⟩
  have := congrArg F.map (h n).2
  simpa using this

variable {A : Type*} [Category* A] [Abelian A] {X Y K : ChainComplex A ℤ} {f : X ⟶ Y} {i : Y ⟶ K}
  {j : ∀ n : ℤ, X.X (n - 1) ⟶ K.X n}

/-- The long exact homology sequence of a mapping cone. -/
theorem exists_homology_exact (h : IsMappingCone f i j) :
    ∃ (w : ∀ n, homologyMap f n ≫ homologyMap i n = 0)
      (δ : ∀ n, K.homology n ⟶ X.homology (n - 1)) (w' : ∀ n, homologyMap i n ≫ δ n = 0)
      (w'' : ∀ n, δ n ≫ homologyMap f (n - 1) = 0),
      (∀ n, (ShortComplex.mk _ _ (w n)).Exact) ∧ (∀ n, (ShortComplex.mk _ _ (w' n)).Exact) ∧
        ∀ n, (ShortComplex.mk _ _ (w'' n)).Exact := by
  obtain ⟨E, i₀, j₀, h₀⟩ := exists_isMappingCone (𝟙 X)
  obtain ⟨g, -, sq⟩ := h₀.exists_isPushout h
  have hi₀ : Mono i₀ := by
    have (n : ℤ) : Mono (i₀.f n) := by
      obtain ⟨r, hr⟩ := h₀.exists_retraction n
      exact mono_of_mono_fac hr
    exact mono_of_mono_f _ this
  let p : Y ⊞ E ⟶ Y := biprod.fst
  let s : Y ⟶ Y ⊞ E := biprod.inl
  let a : X ⟶ Y ⊞ E := biprod.lift f (-i₀)
  let b : Y ⊞ E ⟶ K := biprod.desc i g
  have hab : a ≫ b = 0 := sq.shortComplex.zero
  have hS : (ShortComplex.mk a b hab).ShortExact :=
    { exact := sq.exact_shortComplex
      mono_f := mono_of_mono_fac (show a ≫ (-(biprod.snd : Y ⊞ E ⟶ E)) = i₀ by simp [a])
      epi_g := sq.epi_shortComplex_g }
  obtain ⟨H⟩ := h₀.nonempty_homotopy_id_zero
  let e : HomotopyEquiv Y (Y ⊞ E) :=
    { hom := s
      inv := p
      homotopyHomInvId := Homotopy.ofEq (by simp [s, p])
      homotopyInvHomId :=
        (Homotopy.ofEq (by simp :
          p ≫ s = p ≫ s + biprod.snd ≫ (0 : E ⟶ E) ≫ biprod.inr)).trans
        (((Homotopy.refl (p ≫ s)).add ((H.symm.compRight biprod.inr).compLeft biprod.snd)).trans
          (Homotopy.ofEq (by simp [s, p, biprod.total]))) }
  have hs (n : ℤ) : IsIso (homologyMap s n) := (e.toHomologyIso n).isIso_hom
  have hsp (n : ℤ) : homologyMap s n ≫ homologyMap p n = 𝟙 _ := by
    rw [← homologyMap_comp, biprod.inl_fst, homologyMap_id]
  have hp (n : ℤ) : IsIso (homologyMap p n) := (e.toHomologyIso n).isIso_inv
  have hf (n : ℤ) : homologyMap a n ≫ homologyMap p n = homologyMap f n := by
    rw [← homologyMap_comp, biprod.lift_fst]
  have hi (n : ℤ) : homologyMap p n ≫ homologyMap i n = homologyMap b n := by
    rw [← cancel_epi (homologyMap s n), reassoc_of% hsp n, ← homologyMap_comp, biprod.inl_desc]
  let δ (n : ℤ) : K.homology n ⟶ X.homology (n - 1) := hS.δ n (n - 1) (by simp)
  have hδ (n : ℤ) : homologyMap b n ≫ δ n = 0 := hS.comp_δ _ _ _
  have hδ' (n : ℤ) : δ n ≫ homologyMap a (n - 1) = 0 := hS.δ_comp _ _ _
  have h₁ (n : ℤ) : homologyMap a n ≫ homologyMap b n = 0 := by
    rw [← homologyMap_comp, hab, homologyMap_zero]
  have e₁ (n : ℤ) : (ShortComplex.mk _ _ (h₁ n)).Exact := hS.homology_exact₂ n
  have e₂ (n : ℤ) : (ShortComplex.mk _ _ (hδ n)).Exact := hS.homology_exact₃ n (n - 1) (by simp)
  have e₃ (n : ℤ) : (ShortComplex.mk _ _ (hδ' n)).Exact := hS.homology_exact₁ n (n - 1) (by simp)
  refine ⟨fun n => ?_, δ, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · rw [← hf, Category.assoc, hi, h₁]
  · rw [← cancel_epi (homologyMap p n), reassoc_of% hi n, hδ, comp_zero]
  · rw [← hf, reassoc_of% hδ' n, zero_comp]
  · refine ShortComplex.exact_of_iso (S₁ := .mk _ _ (h₁ n))
      (ShortComplex.isoMk (Iso.refl _) (asIso (homologyMap p n)) (Iso.refl _) ?_ ?_) (e₁ n)
    · exact (Category.id_comp _).trans (hf n).symm
    · exact (hi n).trans (Category.comp_id _).symm
  · refine ShortComplex.exact_of_iso (S₁ := .mk _ _ (hδ n))
      (ShortComplex.isoMk (asIso (homologyMap p n)) (Iso.refl _) (Iso.refl _) ?_ ?_) (e₂ n)
    · exact (hi n).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · refine ShortComplex.exact_of_iso (S₁ := .mk _ _ (hδ' n))
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso (homologyMap p (n - 1))) ?_ ?_) (e₃ n)
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (hf (n - 1)).symm

end HigherAlgebra.IsMappingCone
