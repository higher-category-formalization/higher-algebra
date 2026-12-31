module

public import HigherAlgebra.Operad.AlgebraLimits.Reflection
public import HigherAlgebra.Operad.RelativeAlgebras
-- The criterion with joined boundaries, `of_boundary_lifts`, is private in this file.
import all HigherAlgebra.Quasicategory.FunctorRelativeLimits

/-!
# Restriction of relative algebras to a reflective suboperad

Let `p : X ⟶ O` be a fibration of ∞-operads and let `i : P ⟶ O` be a map of ∞-operads. An algebra
over `O` with values in `X` restricts to an algebra over `P` relative to `O`
(`exists_restriction_relativeAlgebra`).

Suppose that `O` has an operadic reflection onto `P`. Then limits relative to this restriction are
computed at the objects over `⟨1⟩` that do not come from `P`, the exterior colors. If the values of
a diagram at the exterior colors have limits relative to `p`, then the diagram has a limit
relative to the restriction with a prescribed image, and the values of this limit at the exterior
colors are limits relative to `p`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherAlgebra.Quasicategory
open CartesianMonoidalCategory
open HigherAlgebra.Limits (transpose transpose_bijective comp_transpose transpose_pre
  transpose_evalAtVertex functionSpaceVertexEquiv_symm_transpose_app)
open HigherToposTheory (evalAtVertex simplicialJoinBifunctor simplicialLeftCone
  simplicialLeftConeDiagram)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram boundaryFamilyComparison)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {O P X K : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O} {i : P ⟶ O}

private theorem sliceRight_whiskerRight {T T' : SSet.{u}} (e : T' ⟶ T) (F : T ⊗ P ⟶ X)
    (t : T' _⦋0⦌) : sliceRight (e ▷ P ≫ F) t = sliceRight F (e.app (op ⦋0⦌) t) := by
  rw [sliceRight, sliceRight, lift_whiskerRight_assoc, SSet.const_comp]

private theorem transpose_post {T C D : SSet.{u}} (F : T ⊗ P ⟶ C) (q : C ⟶ D) :
    transpose (F ≫ q) = transpose F ≫ (ihom P).map q := by
  rw [transpose, transpose, ← curry_natural_right, Category.assoc]

private theorem transpose_snd (T : SSet.{u}) (i : P ⟶ O) :
    transpose (snd T P ≫ i) =
      stdSimplex.isTerminalObj₀.from T ≫ functionSpaceDiagramPoint i := by
  have : functionSpaceDiagramPoint i = transpose (snd Δ[0] P ≫ i) := by
    apply SSet.yonedaEquiv.injective
    apply (functionSpaceVertexEquiv P O).symm.injective
    refine Eq.trans ?_ (functionSpaceVertexEquiv_symm_transpose_app _
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).symm
    rw [sliceRight, lift_snd_assoc, Category.id_comp]
    exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans (Equiv.symm_apply_apply _ _)
  rw [this, comp_transpose, whiskerRight_snd_assoc]

/-- The inclusion of the relative algebras into the simplicial set of all maps. -/
noncomputable abbrev relativeAlgebraInclusion (r : O ⟶ FinitePointed.nerve.{u}) (i : P ⟶ O)
    (p : X ⟶ O) : (relativeAlgebraSubcomplex r i p : SSet.{u}) ⟶ (ihom P).obj X :=
  mapsOverInclusion i p (IsOperadMap (i ≫ r) (p ≫ r))

/-- The inclusion of the relative algebras is a monomorphism. -/
instance mono_relativeAlgebraInclusion (r : O ⟶ FinitePointed.nerve.{u}) (i : P ⟶ O)
    (p : X ⟶ O) : Mono (relativeAlgebraInclusion r i p) :=
  mono_mapsOverInclusion _ _ _

/-- A family of relative algebras is a family of maps over the base. -/
theorem exists_transpose_eq_relativeAlgebra {T : SSet.{u}}
    (g : T ⟶ (relativeAlgebraSubcomplex r i p : SSet.{u})) :
    ∃ G : T ⊗ P ⟶ X, transpose G = g ≫ relativeAlgebraInclusion r i p ∧ G ≫ p = snd T P ≫ i ∧
      ∀ t, IsOperadMap (i ≫ r) (p ≫ r) (sliceRight G t) := by
  obtain ⟨G, hG⟩ := transpose_bijective.2 (g ≫ relativeAlgebraInclusion r i p)
  refine ⟨G, hG, transpose_bijective.1 ?_, fun t ↦ ?_⟩
  · rw [transpose_post, hG, transpose_snd, Category.assoc]
    refine (congrArg (g ≫ ·) (mapsOverInclusion_comp_map _ _ _)).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  · rw [← functionSpaceVertexEquiv_symm_transpose_app, hG]
    exact prop_of_mapsOverSubcomplex (g.app _ t)

/-- A family of maps over the base whose members are maps of ∞-operads is a family of relative
algebras. -/
theorem exists_relativeAlgebra_of_family {T : SSet.{u}} (G : T ⊗ P ⟶ X) (hG : G ≫ p = snd T P ≫ i)
    (hG' : ∀ t, IsOperadMap (i ≫ r) (p ≫ r) (sliceRight G t)) :
    ∃ g : T ⟶ (relativeAlgebraSubcomplex r i p : SSet.{u}),
      g ≫ relativeAlgebraInclusion r i p = transpose G := by
  refine exists_comp_mapsOverInclusion _ ?_ fun t ↦ ?_
  · rw [← transpose_post, hG, transpose_snd]
  · rw [functionSpaceVertexEquiv_symm_transpose_app]
    exact hG' t

/-- A map of ∞-operads `i : P ⟶ O` restricts algebras over `O` to algebras over `P`. -/
theorem exists_restriction_relativeAlgebra (p : X ⟶ O) (hi : IsOperadMap (i ≫ r) r i) :
    ∃ θ : (relativeAlgebraSubcomplex r (𝟙 O) p : SSet.{u}) ⟶
        (relativeAlgebraSubcomplex r i p : SSet.{u}),
      θ ≫ relativeAlgebraInclusion r i p =
        relativeAlgebraInclusion r (𝟙 O) p ≫ (pre i).app X := by
  obtain ⟨G, hG, hG', hG''⟩ := exists_transpose_eq_relativeAlgebra
    (𝟙 (relativeAlgebraSubcomplex r (𝟙 O) p : SSet.{u}))
  obtain ⟨θ, hθ⟩ := exists_relativeAlgebra_of_family (r := r) (i := i) (_ ◁ i ≫ G)
    (by rw [Category.assoc, hG', Category.comp_id, whiskerLeft_snd]) fun t ↦ by
      have h := hG'' t
      rw [Category.id_comp] at h
      have h := hi.comp h
      rw [sliceRight, lift_whiskerLeft_assoc, Category.id_comp]
      rw [sliceRight, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id] at h
      exact h
  refine ⟨θ, ?_⟩
  rw [hθ, ← transpose_pre, hG, Category.id_comp]

/-- The value of a relative algebra at a color lies over the image of this color. -/
theorem relativeAlgebraInclusion_evalAtVertex_comp (r : O ⟶ FinitePointed.nerve.{u}) (i : P ⟶ O)
    (p : X ⟶ O) (x : P _⦋0⦌) :
    (relativeAlgebraInclusion r i p ≫ evalAtVertex x X) ≫ p =
      SSet.const (i.app (op ⦋0⦌) x) := by
  obtain ⟨G, hG, hG', -⟩ := exists_transpose_eq_relativeAlgebra
    (𝟙 (relativeAlgebraSubcomplex r i p : SSet.{u}))
  rw [Category.id_comp] at hG
  rw [← hG, transpose_evalAtVertex, sliceLeft, Category.assoc, hG', lift_snd_assoc, SSet.const_comp]

/-- Restriction of relative algebras along a monomorphism is an inner fibration. -/
theorem innerFibration_restriction [Mono i] (hp : IsOperadFibration (p ≫ r) r p)
    {θ : (relativeAlgebraSubcomplex r (𝟙 O) p : SSet.{u}) ⟶
      (relativeAlgebraSubcomplex r i p : SSet.{u})}
    (hθ : θ ≫ relativeAlgebraInclusion r i p =
      relativeAlgebraInclusion r (𝟙 O) p ≫ (pre i).app X) : InnerFibration θ := by
  have hπ : InnerFibration (boundaryFamilyComparison i p).π :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration
      (isCategoricalFibration_boundaryFamilyComparison i hp.2)
  rw [innerFibration_iff]
  rintro _ _ _ @⟨n, k, h₀, hn⟩
  refine ⟨fun {a t} sq ↦ ?_⟩
  obtain ⟨A, hA, hA', hA''⟩ := exists_transpose_eq_relativeAlgebra a
  obtain ⟨β, hβ, hβ', hβ''⟩ := exists_transpose_eq_relativeAlgebra t
  have hb : β ≫ p = _ ◁ i ≫ snd _ O := by rw [hβ', whiskerLeft_snd]
  have w : transpose A ≫ (boundaryFamilyComparison i p).π =
      Λ[n + 2, k].ι ≫ familyBase i p β (snd _ O) hb := by
    rw [comp_familyBase, transpose_comp_boundaryFamilyComparison_iff]
    refine ⟨?_, by rw [hA', whiskerRight_snd, Category.comp_id]⟩
    apply transpose_bijective.1
    rw [← transpose_pre, ← comp_transpose, hA, hβ, Category.assoc, ← hθ]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ relativeAlgebraInclusion r i p) sq.w).trans (Category.assoc _ _ _))
  obtain ⟨L, hL₁, hL₂⟩ := (((innerFibration_iff _).1 hπ) _ ⟨k, h₀, hn⟩).sq_hasLift
    (CommSq.mk w) |>.exists_lift.some
  obtain ⟨l, rfl⟩ := transpose_bijective.2 L
  obtain ⟨hl₂, hl₃⟩ := (transpose_comp_boundaryFamilyComparison_iff hb).1 hL₂
  have hl₁ : Λ[n + 2, k].ι ▷ O ≫ l = A := by
    exact transpose_bijective.1 ((comp_transpose _ _).symm.trans hL₁)
  obtain ⟨g, hg⟩ := exists_relativeAlgebra_of_family (r := r) (i := 𝟙 O) l
    (by rw [hl₃, Category.comp_id]) fun v ↦ by
      have hv : v ∈ (Λ[n + 2, k] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        rw [horn_obj_zero]
        trivial
      have h := hA'' ⟨v, hv⟩
      rw [← hl₁, sliceRight_whiskerRight] at h
      exact h
  refine ⟨⟨g, ?_, ?_⟩⟩
  · rw [← cancel_mono (relativeAlgebraInclusion r (𝟙 O) p), ← hA, ← hl₁, ← comp_transpose, ← hg]
    exact Category.assoc _ _ _
  · rw [← cancel_mono (relativeAlgebraInclusion r i p), ← hβ, ← hl₂, ← transpose_pre, ← hg,
      Category.assoc, Category.assoc, hθ]

variable [O.Quasicategory] [X.Quasicategory] {h : ReflectionHomotopy i}
  {θ : (relativeAlgebraSubcomplex r (𝟙 O) p : SSet.{u}) ⟶
    (relativeAlgebraSubcomplex r i p : SSet.{u})}

/-- A cone of algebras over `O` is a limit relative to the restriction to `P` if its values at the
exterior colors are limits relative to `p`. -/
theorem IsOperadicReflection.isRelativeLimitDiagram_restriction [Mono i]
    (H : IsOperadicReflection r h) (hr : IsInfinityOperad r) (hp : IsOperadFibration (p ≫ r) r p)
    (hX : IsInfinityOperad (p ≫ r))
    (hθ : θ ≫ relativeAlgebraInclusion r i p =
      relativeAlgebraInclusion r (𝟙 O) p ≫ (pre i).app X)
    (g : simplicialLeftCone K ⟶ (relativeAlgebraSubcomplex r (𝟙 O) p : SSet.{u}))
    (hx : ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      (h.retraction ≫ i ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      IsRelativeLimitDiagram p (g ≫ relativeAlgebraInclusion r (𝟙 O) p ≫ evalAtVertex x X)) :
    IsRelativeLimitDiagram θ g := by
  obtain ⟨G, hG, hG', hG''⟩ := exists_transpose_eq_relativeAlgebra g
  simp only [Category.id_comp, Category.comp_id] at hG' hG''
  have lim := isRelativeLimitDiagram_of_arrows h hp.2 G fun x ↦
    H.isArrowLimitDiagram_unit hr hp hX hr G hG'' (fun x h₁ h₀ ↦ by
      rw [← transpose_evalAtVertex, hG]
      exact hx x h₁ h₀) x
  rw [isRelativeLimitDiagram_boundaryFamilyComparison_iff] at lim
  refine of_boundary_lifts _ _ fun n a t ht ha ↦ ?_
  obtain ⟨A, hA, hA', hA''⟩ := exists_transpose_eq_relativeAlgebra a
  obtain ⟨β, hβ, hβ', hβ''⟩ := exists_transpose_eq_relativeAlgebra t
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := lim n A β (snd _ _) (by rw [hβ', whiskerLeft_snd]) (by
      apply transpose_bijective.1
      rw [← transpose_pre, ← comp_transpose, hA, hβ, Category.assoc, ← hθ]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ relativeAlgebraInclusion r i p) ht).trans (Category.assoc _ _ _)))
    (by rw [hA', whiskerRight_snd, Category.comp_id]) (by
      apply transpose_bijective.1
      rw [← comp_transpose, hA]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ relativeAlgebraInclusion r (𝟙 O) p) ha).trans hG.symm))
  obtain ⟨L, hL⟩ := exists_relativeAlgebra_of_family (r := r) (i := 𝟙 O) l
    (by rw [hl₃, Category.comp_id]) fun v ↦ by
      obtain ⟨w, rfl⟩ := joinBoundary_surjective_zero n K v
      rw [← sliceRight_whiskerRight, hl₁]
      exact hA'' w
  refine ⟨L, ?_, ?_⟩
  · rw [← cancel_mono (relativeAlgebraInclusion r (𝟙 O) p), ← hA, ← hl₁, ← comp_transpose, ← hL]
    exact Category.assoc _ _ _
  · rw [← cancel_mono (relativeAlgebraInclusion r i p), ← hβ, ← hl₂, ← transpose_pre, ← hL,
      Category.assoc, Category.assoc, hθ]

/-- Consider a diagram of algebras over `O` and a cone on its restriction to `P`. If the values of
the diagram at the exterior colors have limits relative to `p`, then the diagram has a limit
relative to the restriction with the given image. The values of this limit at the exterior colors
are limits relative to `p`. -/
theorem IsOperadicReflection.exists_isRelativeLimitDiagram_restriction [Mono i]
    (H : IsOperadicReflection r h) (hr : IsInfinityOperad r) (hp : IsOperadFibration (p ≫ r) r p)
    (hX : IsInfinityOperad (p ≫ r))
    (hθ : θ ≫ relativeAlgebraInclusion r i p =
      relativeAlgebraInclusion r (𝟙 O) p ≫ (pre i).app X)
    (d : K ⟶ (relativeAlgebraSubcomplex r (𝟙 O) p : SSet.{u}))
    (b : simplicialLeftCone K ⟶ (relativeAlgebraSubcomplex r i p : SSet.{u}))
    (hb : simplicialLeftConeDiagram.app K ≫ b = d ≫ θ)
    (hx : ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      (h.retraction ≫ i ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
      ∃ c : simplicialLeftCone K ⟶ X, simplicialLeftConeDiagram.app K ≫ c =
        d ≫ relativeAlgebraInclusion r (𝟙 O) p ≫ evalAtVertex x X ∧ c ≫ p = SSet.const x ∧
        IsRelativeLimitDiagram p c) :
    ∃ g : simplicialLeftCone K ⟶ (relativeAlgebraSubcomplex r (𝟙 O) p : SSet.{u}),
      simplicialLeftConeDiagram.app K ≫ g = d ∧ g ≫ θ = b ∧ IsRelativeLimitDiagram θ g ∧
      ∀ x : O _⦋0⦌, r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        (h.retraction ≫ i ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0) →
        IsRelativeLimitDiagram p (g ≫ relativeAlgebraInclusion r (𝟙 O) p ≫ evalAtVertex x X) := by
  obtain ⟨F, hF, hF', hF''⟩ := exists_transpose_eq_relativeAlgebra d
  obtain ⟨β, hβ, hβ', hβ''⟩ := exists_transpose_eq_relativeAlgebra b
  simp only [Category.id_comp, Category.comp_id] at hF' hF''
  obtain ⟨G, hG₁, hG₂, hG₃, hG₄, hG₅⟩ := H.exists_algebraCone hr hp hX hr F β (snd _ _)
    (by rw [hF', whiskerRight_snd]; rfl) (by rw [hβ', whiskerLeft_snd]) (by
      apply transpose_bijective.1
      rw [← transpose_pre, ← comp_transpose, hF, hβ, Category.assoc, ← hθ]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ relativeAlgebraInclusion r i p) hb.symm).trans (Category.assoc _ _ _)))
    hF'' hβ'' (fun v ↦ by
      rw [sliceRight, lift_snd]
      exact IsOperadMap.id r) (fun x h₁ h₀ ↦ by
      obtain ⟨c, hc₁, hc₂, hc₃⟩ := hx x h₁ h₀
      refine ⟨c, ?_, ?_, hc₃⟩
      · rw [hc₁, ← transpose_evalAtVertex, hF, Category.assoc]
      · rw [hc₂, sliceLeft, lift_snd])
  obtain ⟨g, hg⟩ := exists_relativeAlgebra_of_family (r := r) (i := 𝟙 O) G
    (by rw [hG₃, Category.comp_id]) fun v ↦ by
      rw [Category.id_comp]
      exact hG₄ v
  have lim (x : O _⦋0⦌) (h₁ : r.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1))
      (h₀ : (h.retraction ≫ i ≫ r).app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 0)) :
      IsRelativeLimitDiagram p
        (g ≫ relativeAlgebraInclusion r (𝟙 O) p ≫ evalAtVertex x X) := by
    rw [← Category.assoc, hg, transpose_evalAtVertex]
    exact hG₅ x h₁ h₀
  refine ⟨g, ?_, ?_, H.isRelativeLimitDiagram_restriction hr hp hX hθ g lim, lim⟩
  · rw [← cancel_mono (relativeAlgebraInclusion r (𝟙 O) p), ← hF, ← hG₁, ← comp_transpose, ← hg]
    exact Category.assoc _ _ _
  · rw [← cancel_mono (relativeAlgebraInclusion r i p), ← hβ, ← hG₂, ← transpose_pre, ← hg,
      Category.assoc, Category.assoc, hθ]

end HigherAlgebra.Operad
