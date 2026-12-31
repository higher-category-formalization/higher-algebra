module

public import HigherAlgebra.Quasicategory.FiberwiseRightAdjoints
public import HigherAlgebra.Spectra.Fiberwise
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Spectra.ExcisiveUniversal
import HigherAlgebra.Spectra.PointwiseExactness
import HigherAlgebra.Spectra.Stability
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PresentableSmallLimits

/-!
# Functoriality of the spectrum objects in the fibers

Let `r : Y ⟶ S` and `p : X ⟶ S` be maps and let `u : Y ⟶ X` be a map over `S` that has a left
adjoint on each fiber. Composition with `u` takes spectrum objects in the fibers of `r` to spectrum
objects in the fibers of `p`.

We apply this to the evaluation `u` of the spectrum objects in the fibers of a presentable fibration
`p` at a zero-sphere. In this case composition with `u` is a categorical equivalence. On a fiber `C`
of `p`, it is the functor from the spectrum objects of the spectrum objects of `C` to the spectrum
objects of `C` that is given by composition with `Ω^∞`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Quasicategory
open HigherToposTheory.PresentableFibrations (IsPresentableFibration strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

section Absolute

variable {C D : SSet.{u + 1}}

/-- An isomorphism induces an isomorphism between the spectrum objects. -/
theorem exists_iso_spectrumObjects [C.Quasicategory] [D.Quasicategory] (e : C ≅ D) :
    ∃ φ : (spectrumObjects C : SSet.{u + 1}) ≅ (spectrumObjects D : SSet.{u + 1}),
      φ.hom ≫ (spectrumObjects D).ι = (spectrumObjects C).ι ≫ (ihom _).map e.hom := by
  have key {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory] (e : C ≅ D) :
      ∃ φ : (spectrumObjects C : SSet.{u + 1}) ⟶ (spectrumObjects D : SSet.{u + 1}),
        φ ≫ (spectrumObjects D).ι = (spectrumObjects C).ι ≫ (ihom _).map e.hom := by
    refine ⟨Subcomplex.lift _ ((range_le_spectrumObjects_iff _).2 fun x ↦ ?_),
      Subcomplex.lift_ι _ _⟩
    have h := ((range_le_spectrumObjects_iff (spectrumObjects C).ι).1 (by simp) x).comp
      (preservesFiniteLimits_of_isQuasicategoryLeftAdjoint
        (isQuasicategoryLeftAdjoint_of_iso e.symm))
    refine (congrArg IsSpectrumObject ?_).mp h
    rw [Equiv.eq_symm_apply, ← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
    rfl
  obtain ⟨φ, hφ⟩ := key e
  obtain ⟨φ', hφ'⟩ := key e.symm
  refine ⟨⟨φ, φ', ?_, ?_⟩, hφ⟩
  · rw [← cancel_mono (spectrumObjects C).ι, Category.assoc, hφ', reassoc_of% hφ,
      ← Functor.map_comp]
    simp
  · rw [← cancel_mono (spectrumObjects D).ι, Category.assoc, hφ, reassoc_of% hφ',
      ← Functor.map_comp]
    simp

/-- Let `D` be a presentable ∞-category and let `u : C ⟶ D` be isomorphic to the functor `Ω^∞` from
the spectrum objects of `D` to `D`. Composition with `u` is an equivalence between the spectrum
objects of `C` and the spectrum objects of `D`. -/
theorem exists_categoricalEquivalences_spectrumObjects [C.Quasicategory] [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x})
    (e : C ≅ (spectrumObjects D : SSet.{u + 1})) :
    ∃ φ : (spectrumObjects C : SSet.{u + 1}) ⟶ (spectrumObjects D : SSet.{u + 1}),
      φ ≫ (spectrumObjects D).ι =
        (spectrumObjects C).ι ≫ (ihom _).map (e.hom ≫ omegaInfinity D z) ∧
          SSet.categoricalEquivalences φ := by
  have := pointedFiniteSpaces_quasicategory.{u}
  have := quasicategory_spectrumObjects D
  obtain ⟨φ, hφ⟩ := exists_iso_spectrumObjects e
  obtain ⟨θ, hθ, hθe⟩ :
      ∃ θ : (spectrumObjects (spectrumObjects D : SSet.{u + 1}) : SSet.{u + 1}) ⟶
          (spectrumObjects D : SSet.{u + 1}),
        θ ≫ (spectrumObjects D).ι = (spectrumObjects _).ι ≫ (ihom _).map (omegaInfinity D z) ∧
          SimplicialMap.IsCategoricalEquivalence θ :=
    exists_categoricalEquivalence_reducedExcisive_spectrumObjects
    isPointed_pointedFiniteSpaces.{u} (fun p ↦ admitsFiniteColimits_pointedFiniteSpaces _ p)
    (IsPresentableQuasicategory.exists_final.{u, 0} hD)
    (fun p ↦ exists_limitDiagram_of_finite hD p) z.2
  refine ⟨φ.hom ≫ θ, ?_, SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalences.of_isIso _)
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 hθe)⟩
  rw [Category.assoc, hθ, Functor.map_comp, reassoc_of% hφ]

end Absolute

variable {X Y S : SSet.{u + 1}} {p : X ⟶ S} {r : Y ⟶ S}

/-- Composition with a map over the base that has left adjoints on the fibers takes spectrum objects
in the fibers to spectrum objects in the fibers. -/
theorem IsFiberSpectrum.comp {f : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ Y}
    (hf : IsFiberSpectrum r f) {v : Y ⟶ X} (hv : IsFiberwiseRightAdjoint r p v) :
    IsFiberSpectrum p (f ≫ v) := by
  obtain ⟨s, F, rfl, hF⟩ := hf
  obtain ⟨w, -, h⟩ := hv
  obtain ⟨L, hL⟩ := h s
  exact ⟨s, F ≫ mapOnFibers w s, by rw [Category.assoc, baseChangeMap_fst, Category.assoc],
    hF.comp (preservesFiniteLimits_of_isQuasicategoryLeftAdjoint hL)⟩

namespace fiberwiseSpectra

/-- A map over the base that has left adjoints on the fibers induces a map between the spectrum
objects in the fibers. -/
theorem exists_map {v : Y ⟶ X} (hv : IsFiberwiseRightAdjoint r p v) :
    ∃ V : fiberwiseSpectra r ⟶ fiberwiseSpectra p,
      _ ◁ V ≫ fiberwiseSubdiagrams.ev _ p (IsFiberSpectrum p) =
          fiberwiseSubdiagrams.ev _ r (IsFiberSpectrum r) ≫ v ∧ V ≫ proj p = proj r := by
  refine fiberwiseSubdiagrams.exists_lift _ _ ?_ fun a ↦ ?_
  · rw [Category.assoc, hv.choose, fiberwiseSubdiagrams.ev_comp]
  · rw [← Category.assoc]
    exact IsFiberSpectrum.comp (fiberwiseSubdiagrams.prop_ev a) hv

/-- The evaluation of the spectrum objects in the fibers of a presentable fibration at a pointed
finite space has a left adjoint on each fiber. -/
theorem isFiberwiseRightAdjoint_eval [S.Quasicategory] (hp : IsPresentableFibration.{u, u + 1} p)
    (x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsFiberwiseRightAdjoint (proj p) p (eval p x) :=
  ⟨fiberwiseSubdiagrams.eval_comp x, fun _ he ↦ isCartesianEdge_comp_eval hp x he,
    fun s ↦ exists_leftAdjoint_fiberEval hp s x⟩

/-- Let `p` be a presentable fibration. Composition with the evaluation at a zero-sphere is an
equivalence from the spectrum objects in the fibers of `fiberwiseSpectra p` to `fiberwiseSpectra p`.
-/
theorem categoricalEquivalences_of_whiskerLeft_ev [S.Quasicategory]
    (hp : IsPresentableFibration.{u, u + 1} p)
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x})
    {V : fiberwiseSpectra (proj p) ⟶ fiberwiseSpectra p}
    (hV : _ ◁ V ≫ fiberwiseSubdiagrams.ev _ p (IsFiberSpectrum p) =
      fiberwiseSubdiagrams.ev _ _ (IsFiberSpectrum (proj p)) ≫ eval p z.1)
    (w : V ≫ proj p = proj (proj p)) : SSet.categoricalEquivalences V := by
  have hσ := isPresentableFibration_proj hp
  have hVe (x) : V ≫ eval p x = eval (proj p) x ≫ eval p z.1 := by
    rw [fiberwiseSubdiagrams.comp_eval, hV]
    exact (Category.assoc _ _ _).symm
  refine categoricalEquivalences_of_mapOnFibers w (isCartesianFibration_proj hσ)
    (isCartesianFibration_proj hp) (fun e he ↦ ?_) fun s ↦ ?_
  · refine (fiberwiseSubdiagrams.isCartesianEdge_proj_iff hp.isCartesian
      (isClosedUnderCartesianSources hp) _).2 fun x ↦ ?_
    change IsCartesianEdge p ((e ≫ V) ≫ eval p x)
    rw [Category.assoc, hVe, ← Category.assoc]
    exact isCartesianEdge_comp_eval hp _ (isCartesianEdge_comp_eval hσ x he)
  · have := hp.fiberQuasicategory s
    have := quasicategory_strictFiber hp s
    obtain ⟨e, he, he'⟩ := exists_strictFiber_iso p s
    obtain ⟨e₂, he₂, -⟩ := exists_strictFiber_iso (proj p) s
    obtain ⟨φ, hφ, hφe⟩ :=
      exists_categoricalEquivalences_spectrumObjects (hp.fiberPresentable s) z e
    have h : mapOnFibers w s = e₂.hom ≫ φ ≫ e.inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, ← cancel_mono (spectrumObjects _).ι]
      refine uncurry_injective (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
      have h₁ : e.hom ≫ omegaInfinity (strictFiber p s) z = fiberEval p z.1 s := he' z.1
      have h₂ : uncurry ((e₂.hom ≫ φ) ≫ (spectrumObjects _).ι) =
          uncurry (e₂.hom ≫ (spectrumObjects _).ι) ≫ fiberEval p z.1 s := by
        rw [← uncurry_natural_right, Category.assoc, Category.assoc, hφ, h₁]
      rw [h₂, Category.assoc, Category.assoc (uncurry _), baseChangeMap_fst, reassoc_of% he₂,
        ← hV, uncurry_natural_left, Category.assoc, he, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, baseChangeMap_fst]
    rw [h]
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hφe (SSet.categoricalEquivalences.of_isIso _))

end fiberwiseSpectra

end HigherAlgebra.Spectra
