module

public import HigherAlgebra.Quasicategory.FiberwiseDiagramSubcategory
public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter5.PresentableFibrations
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import LeanFormalizations.Quasicategories.StableQuasicategories
import HigherAlgebra.FiniteSpaces.PointedInduction
import HigherAlgebra.Quasicategory.CartesianFamilies
import HigherAlgebra.Spectra.PointwiseExactness
import HigherAlgebra.Spectra.Stability
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter6.ToposSectionProperties

/-!
# Spectrum objects in the fibers of a presentable fibration

Let `p : X ⟶ S` be a presentable fibration. The simplicial set `fiberwiseSpectra p` consists of the
spectrum objects in the fibers of `p`. Its fiber over a vertex `s` of `S` is the ∞-category of
spectrum objects of the fiber of `p` over `s`.

The transport functors of `p` along the edges of `S` have left adjoints, and so they take spectrum
objects to spectrum objects. This shows that the projection from `fiberwiseSpectra p` to `S` is a
Cartesian fibration and that the evaluation at a pointed finite space takes Cartesian edges to
Cartesian edges.

A functor from a presentable stable ∞-category to a fiber of `fiberwiseSpectra p` has a left adjoint
if its composite with the evaluation at each pointed finite space has one. The transport functors of
the projection have this property, and so the projection is a presentable fibration.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Quasicategory HigherAlgebra.Stable
open HigherToposTheory.PresentableFibrations (IsPresentableFibration strictFiber
  isPresentableFibration_iff_of_cartesian_associatedRight_hasLeftAdjoint)
open LeanFormalizations.Quasicategories (IsStableQuasicategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

variable {X S : SSet.{u + 1}} (p : X ⟶ S)

/-- A map from the pointed finite spaces to `X` is a spectrum object in a fiber of `p`. -/
@[expose] def IsFiberSpectrum (f : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ X) : Prop :=
  ∃ (s : S _⦋0⦌) (F : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ strictFiber p s),
    F ≫ pullback.fst _ _ = f ∧ IsSpectrumObject F

/-- The spectrum objects in the fibers of `p`. -/
noncomputable abbrev fiberwiseSpectra : SSet.{u + 1} :=
  fiberwiseSubdiagrams pointedFiniteSpaces.{u} p (IsFiberSpectrum p)

namespace fiberwiseSpectra

/-- The projection from the spectrum objects in the fibers of `p` to the base. -/
noncomputable abbrev proj : fiberwiseSpectra p ⟶ S :=
  fiberwiseSubdiagrams.proj _ p (IsFiberSpectrum p)

/-- The value of the spectrum objects in the fibers of `p` at a pointed finite space. -/
noncomputable abbrev eval (x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    fiberwiseSpectra p ⟶ X :=
  fiberwiseSubdiagrams.eval _ p (IsFiberSpectrum p) x

variable {p}

/-- Two vertices of the base are equal if the constant maps from the pointed finite spaces are. -/
private theorem const_injective {s t : S _⦋0⦌}
    (h : (SSet.const s : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ S) = SSet.const t) :
    s = t := by
  obtain ⟨z⟩ := HigherAlgebra.FiniteSpaces.nonempty_zeroSphere.{u}
  simpa using ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) z.1

private theorem comp_fst_comp {A : SSet.{u + 1}} {s : S _⦋0⦌} (F : A ⟶ strictFiber p s) :
    (F ≫ pullback.fst _ _) ≫ p = SSet.const s := by
  rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]

/-- A diagram in the fiber over `s` is a spectrum object in a fiber of `p` if and only if it is a
spectrum object of the fiber over `s`. -/
theorem isFiberSpectrum_comp_fst_iff {s : S _⦋0⦌}
    (F : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ strictFiber p s) :
    IsFiberSpectrum p (F ≫ pullback.fst _ _) ↔ IsSpectrumObject F := by
  refine ⟨fun ⟨t, F', h, hF'⟩ ↦ ?_, fun h ↦ ⟨s, F, rfl, h⟩⟩
  obtain rfl : s = t := const_injective (by rw [← comp_fst_comp F, ← comp_fst_comp F', h])
  rwa [← pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)]

/-- The source of a Cartesian edge of diagrams is a spectrum object in a fiber if the target is
one. -/
theorem isClosedUnderCartesianSources (hp : IsPresentableFibration.{u, u + 1} p) :
    fiberwiseSubdiagrams.IsClosedUnderCartesianSources p (IsFiberSpectrum p) := by
  rintro h g hg hc ⟨s, F₁, h₁, hF₁⟩
  have hend (i : Fin 2) : (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h) ≫ p =
      SSet.const (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
    rw [Category.assoc, hg, lift_snd_assoc, SSet.const_comp]
  obtain rfl : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = s :=
    const_injective ((hend 1).symm.trans ((congrArg (· ≫ p) h₁.symm).trans (comp_fst_comp F₁)))
  obtain ⟨L, G, -, hG, hLG⟩ := hp.exists_edge_adjointPair g
  let F₀ : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶
      strictFiber p (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
    pullback.lift (ι₀ ≫ h) (stdSimplex.isTerminalObj₀.from _) (by
      rw [SSet.comp_const]
      exact hend 0)
  have h₀ : ι₀ ≫ h = F₀ ≫ pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
  have := hp.fiberQuasicategory (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  exact ⟨_, F₀, h₀.symm, (hF₁.comp
    (preservesFiniteLimits_of_isQuasicategoryLeftAdjoint hLG)).of_areHomotopic
      (areHomotopic_comp_of_isAssociatedRight hp.isCartesian hG hg hc h₀ h₁.symm).symm⟩

/-- The spectrum objects in the fibers of a presentable fibration form a Cartesian fibration. -/
theorem isCartesianFibration_proj (hp : IsPresentableFibration.{u, u + 1} p) :
    IsCartesianFibration (proj p) :=
  fiberwiseSubdiagrams.isCartesianFibration_proj hp.isCartesian (isClosedUnderCartesianSources hp)

/-- The value at a pointed finite space `x` of the spectrum objects of the fiber of `p` over `s`, as
a functor from the fiber of `fiberwiseSpectra p` over `s` to the fiber of `p` over `s`. -/
noncomputable abbrev fiberEval (p : X ⟶ S)
    (x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) (s : S _⦋0⦌) :
    strictFiber (proj p) s ⟶ strictFiber p s :=
  baseChangeMap (fiberwiseSubdiagrams.eval_comp x) (SSet.const s)

/-- The fiber of the spectrum objects in the fibers of `p` over a vertex `s` consists of the
spectrum objects of the fiber of `p` over `s`. The isomorphism is compatible with the universal
families and with the evaluation functors. -/
theorem exists_strictFiber_iso (p : X ⟶ S) (s : S _⦋0⦌) :
    ∃ e : strictFiber (proj p) s ≅ (spectrumObjects (strictFiber p s) : SSet.{u + 1}),
      uncurry (e.hom ≫ (spectrumObjects (strictFiber p s)).ι) ≫ pullback.fst _ _ =
          _ ◁ pullback.fst _ _ ≫ fiberwiseSubdiagrams.ev _ p (IsFiberSpectrum p) ∧
        ∀ x, e.hom ≫ (spectrumObjects (strictFiber p s)).ι ≫ evalAtVertex x _ =
          fiberEval p x s := by
  obtain ⟨e, he⟩ := fiberwiseSubdiagrams.exists_strictFiber_iso (Q := IsFiberSpectrum p) s
    (spectrumObjects (strictFiber p s)) fun f ↦ (range_le_spectrumObjects_iff f).trans
      (forall_congr' fun x ↦ (isFiberSpectrum_comp_fst_iff _).symm)
  refine ⟨e, ?_, fun x ↦ pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  · rw [← uncurry_natural_right, Category.assoc, he, uncurry_natural_left]
    rfl
  · rw [baseChangeMap_fst, fiberwiseSubdiagrams.eval_eq, Category.assoc, Category.assoc,
      ← ihom_map_comp_evalAtVertex, reassoc_of% he]

section Fibers

variable (hp : IsPresentableFibration.{u, u + 1} p) (s : S _⦋0⦌)

include hp

/-- The fibers of `fiberwiseSpectra p` are quasicategories. -/
theorem quasicategory_strictFiber : (strictFiber (proj p) s).Quasicategory := by
  obtain ⟨e, -, -⟩ := exists_strictFiber_iso p s
  have := hp.fiberQuasicategory s
  have := quasicategory_spectrumObjects (strictFiber p s)
  exact quasicategory_of_iso e

/-- The fibers of `fiberwiseSpectra p` are presentable. -/
theorem isPresentableQuasicategory_strictFiber :
    IsPresentableQuasicategory.{u, u + 1} (strictFiber (proj p) s) := by
  obtain ⟨e, -, -⟩ := exists_strictFiber_iso p s
  have := hp.fiberQuasicategory s
  have := quasicategory_spectrumObjects (strictFiber p s)
  have := quasicategory_strictFiber hp s
  exact IsPresentableQuasicategory.of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso e.inv)
    (isPresentableQuasicategory_spectrumObjects (hp.fiberPresentable s))

/-- The fibers of `fiberwiseSpectra p` are stable. -/
theorem isStable_strictFiber : IsStable (strictFiber (proj p) s) := by
  obtain ⟨e, -, -⟩ := exists_strictFiber_iso p s
  have := hp.fiberQuasicategory s
  have := quasicategory_spectrumObjects (strictFiber p s)
  have := quasicategory_strictFiber hp s
  exact (isStable_iff_of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso e.hom)).2
    (isStable_spectrumObjects_of_isPresentable (hp.fiberPresentable s))

/-- The evaluation functors on the fibers of `fiberwiseSpectra p` have left adjoints. -/
theorem exists_leftAdjoint_fiberEval (x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ L, IsQuasicategoryLeftAdjoint L (fiberEval p x s) := by
  obtain ⟨e, -, he⟩ := exists_strictFiber_iso p s
  have := hp.fiberQuasicategory s
  have := quasicategory_spectrumObjects (strictFiber p s)
  have := quasicategory_strictFiber hp s
  obtain ⟨L, hL⟩ := exists_leftAdjoint_ι_evalAtVertex (hp.fiberPresentable s) x
  exact ⟨L ≫ e.inv, hL.of_endpointIso (Iso.refl _) e (by simp) (by simp [he])⟩

/-- Let `G` be a functor from a presentable stable ∞-category to a fiber of `fiberwiseSpectra p`. If
the value of `G` at each pointed finite space preserves finite limits and its value at a
zero-sphere has a left adjoint, then `G` has a left adjoint. -/
theorem exists_leftAdjoint_of_forall_fiberEval {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, u + 1} D) (hDs : IsStableQuasicategory D)
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x})
    (G : D ⟶ strictFiber (proj p) s)
    (hG : ∀ x, HigherToposTheory.PreservesFiniteLimits (G ≫ fiberEval p x s))
    (h : ∃ L, IsQuasicategoryLeftAdjoint L (G ≫ fiberEval p z.1 s)) :
    ∃ L, IsQuasicategoryLeftAdjoint L G := by
  obtain ⟨e, -, he⟩ := exists_strictFiber_iso p s
  have := hp.fiberQuasicategory s
  have := quasicategory_spectrumObjects (strictFiber p s)
  have := quasicategory_strictFiber hp s
  obtain ⟨L, hL⟩ := exists_leftAdjoint_of_forall_evalAtVertex (hp.fiberPresentable s) hD hDs z
    (G ≫ e.hom) (fun x ↦ by simpa only [Category.assoc, he] using hG x)
    (by simpa only [Category.assoc, omegaInfinity, he] using h)
  exact ⟨e.hom ≫ L, hL.of_endpointIso e (Iso.refl _) (by simp) (by simp)⟩

end Fibers

/-- The evaluation at a pointed finite space takes Cartesian edges to Cartesian edges. -/
theorem isCartesianEdge_comp_eval [S.Quasicategory] (hp : IsPresentableFibration.{u, u + 1} p)
    (x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌)
    {e : (Δ[1] : SSet.{u + 1}) ⟶ fiberwiseSpectra p} (he : IsCartesianEdge (proj p) e) :
    IsCartesianEdge p (e ≫ eval p x) :=
  (fiberwiseSubdiagrams.isCartesianEdge_proj_iff hp.isCartesian
    (isClosedUnderCartesianSources hp) e).1 he x

/-- The spectrum objects in the fibers of a presentable fibration form a presentable fibration. -/
theorem isPresentableFibration_proj [S.Quasicategory] (hp : IsPresentableFibration.{u, u + 1} p) :
    IsPresentableFibration.{u, u + 1} (proj p) := by
  have hσ := isCartesianFibration_proj hp
  refine (isPresentableFibration_iff_of_cartesian_associatedRight_hasLeftAdjoint hσ).2
    ⟨isPresentableQuasicategory_strictFiber hp, fun e g' hg' ↦ ?_⟩
  obtain ⟨L, g, -, hg, hLg⟩ := hp.exists_edge_adjointPair e
  obtain ⟨h, hh, h₀, h₁, hc⟩ := exists_cartesianFamily_of_isAssociatedRight hσ hg'
  have key (x) : AreHomotopic (g' ≫ fiberEval p x _) (fiberEval p x _ ≫ g) := by
    refine areHomotopic_comp_of_isAssociatedRight hp.isCartesian hg (h := h ≫ eval p x) ?_
      (fun y ↦ ?_) ?_ ?_
    · rw [Category.assoc, fiberwiseSubdiagrams.eval_comp, hh]
    · rw [← Category.assoc]
      exact isCartesianEdge_comp_eval hp x (hc y)
    · rw [reassoc_of% h₀, Category.assoc, baseChangeMap_fst]
    · rw [reassoc_of% h₁, baseChangeMap_fst]
  let s₀ := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let s₁ := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  have := hp.fiberQuasicategory s₀
  have := hp.fiberQuasicategory s₁
  have := quasicategory_strictFiber hp s₁
  have hadj (x) : ∃ L', IsQuasicategoryLeftAdjoint L' (g' ≫ fiberEval p x s₀) := by
    obtain ⟨M, hM⟩ := exists_leftAdjoint_fiberEval hp s₁ x
    exact ⟨_, ((key x).isQuasicategoryLeftAdjoint_iff_right _).2
      (isQuasicategoryLeftAdjoint_comp L M g _ hLg hM)⟩
  obtain ⟨z⟩ := HigherAlgebra.FiniteSpaces.nonempty_zeroSphere.{u}
  exact exists_leftAdjoint_of_forall_fiberEval hp s₀ (isPresentableQuasicategory_strictFiber hp s₁)
    (isStable_iff_isStableQuasicategory.1 (isStable_strictFiber hp s₁)) z g'
    (fun x ↦ preservesFiniteLimits_of_isQuasicategoryLeftAdjoint (hadj x).choose_spec) (hadj z.1)

end fiberwiseSpectra

end HigherAlgebra.Spectra
