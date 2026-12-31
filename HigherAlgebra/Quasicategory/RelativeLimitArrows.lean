module

public import HigherAlgebra.Quasicategory.RelativeLimitExponent
import HigherAlgebra.Fibrations.EdgeHomotopies
import HigherAlgebra.Operad.AlgebraLimits.Assembly
import HigherAlgebra.Quasicategory.RelativeLimitFamilies
-- The simplicial set with two points, `twoPoints`, is private in this file.
import all LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Relative limits of arrows with prescribed targets

For a map `q : X ⟶ S`, an arrow of `X` gives its target and its image in `S`. We study cones of
arrows that are limits relative to this map. Such a cone is given by a map
`c : simplicialLeftCone K ⊗ Δ[1] ⟶ X`, and the property is `IsArrowLimitDiagram q c`.

If `q` is a categorical fibration, then a cone of arrows has this property if its cones of sources
and of targets are limits relative to `q`. A cone of identities always has it. If the relative
limits of sources and targets exist, then a diagram of arrows has a limit cone with these ends, and
the cone of sources of any other limit cone is a limit relative to `q`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (AreHomotopic evalAtVertex leftConeBaseVertex simplicialLeftCone
  simplicialLeftConeDiagram simplicialLeftConeVertex)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceRight)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram boundaryFamilyComparison)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HigherAlgebra.Limits (transpose transpose_bijective comp_transpose transpose_evalAtVertex)
open HigherAlgebra.Operad.AlgebraLimits (assemble)
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

variable {K X S Z : SSet.{u}}

/-- The map that sends an arrow of `X` to its target and its image in `S`. -/
abbrev arrowTargetComparison (q : X ⟶ S) :
    (ihom (Δ[1] : SSet.{u})).obj X ⟶ (boundaryFamilyComparison (stdSimplex.δ (0 : Fin 2)) q).pt :=
  (boundaryFamilyComparison (stdSimplex.δ (0 : Fin 2)) q).π

section Base

private theorem whiskerLeft_δ_zero (Z : SSet.{u}) :
    Z ◁ stdSimplex.δ (0 : Fin 2) = fst Z Δ[0] ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]

/-- A map to the base of `arrowTargetComparison q`, given by the targets `t` and arrows `σ` in `S`
that end at the images of `t`. -/
def arrowTargetBase (q : X ⟶ S) (t : Z ⟶ X) (σ : Z ⊗ (Δ[1] : SSet.{u}) ⟶ S)
    (h : t ≫ q = ι₁ ≫ σ) : Z ⟶ (boundaryFamilyComparison (stdSimplex.δ (0 : Fin 2)) q).pt :=
  familyBase _ q (fst Z Δ[0] ≫ t) σ (by
    rw [whiskerLeft_δ_zero, Category.assoc, Category.assoc, h])

variable {q : X ⟶ S}

private theorem fst_comp_injective {f g : Z ⟶ X}
    (h : fst Z (Δ[0] : SSet.{u}) ≫ f = fst Z Δ[0] ≫ g) :
    f = g := by
  have := congrArg (lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·) h
  simpa using this

/-- The target and the image in `S` of a family of arrows. -/
theorem transpose_comp_arrowTargetComparison_iff {F : Z ⊗ (Δ[1] : SSet.{u}) ⟶ X} {t : Z ⟶ X}
    {σ : Z ⊗ (Δ[1] : SSet.{u}) ⟶ S} (h : t ≫ q = ι₁ ≫ σ) :
    transpose F ≫ arrowTargetComparison q = arrowTargetBase q t σ h ↔ ι₁ ≫ F = t ∧ F ≫ q = σ := by
  refine (transpose_comp_boundaryFamilyComparison_iff _).trans (and_congr_left' ?_)
  rw [whiskerLeft_δ_zero, Category.assoc]
  exact ⟨fst_comp_injective, fun h ↦ by rw [h]⟩

/-- Every map to the base of `arrowTargetComparison q` is given by targets and arrows in `S`. -/
theorem exists_eq_arrowTargetBase
    (z : Z ⟶ (boundaryFamilyComparison (stdSimplex.δ (0 : Fin 2)) q).pt) :
    ∃ t σ h, z = arrowTargetBase q t σ h := by
  obtain ⟨β, σ, hσ, rfl⟩ := exists_eq_familyBase z
  have hβ : β = fst Z Δ[0] ≫ lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ β := by
    rw [← Category.assoc]
    refine (Category.id_comp β).symm.trans (congrArg (· ≫ β) ?_)
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h : (lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ β) ≫ q = ι₁ ≫ σ := by
    apply fst_comp_injective
    rw [← Category.assoc, ← hβ, hσ, whiskerLeft_δ_zero, Category.assoc]
  refine ⟨_, σ, h, ?_⟩
  simp only [arrowTargetBase, ← hβ]

/-- Maps to the base of `arrowTargetComparison q` are natural in the source. -/
theorem comp_arrowTargetBase {Z' : SSet.{u}} (e : Z' ⟶ Z) {t : Z ⟶ X}
    {σ : Z ⊗ (Δ[1] : SSet.{u}) ⟶ S} (h : t ≫ q = ι₁ ≫ σ) :
    e ≫ arrowTargetBase q t σ h = arrowTargetBase q (e ≫ t) (e ▷ Δ[1] ≫ σ)
      (by rw [Category.assoc, h, ι₁_comp_assoc]) := by
  rw [arrowTargetBase, comp_familyBase]
  simp only [arrowTargetBase, whiskerRight_fst_assoc]

end Base

/-- A cone of arrows is a limit relative to the target and the image in `S`. -/
def IsArrowLimitDiagram (q : X ⟶ S) (c : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  IsRelativeLimitDiagram (arrowTargetComparison q) (transpose c)

/-- The definition of a limit cone of arrows. -/
theorem isArrowLimitDiagram_iff (q : X ⟶ S) (c : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ X) :
    IsArrowLimitDiagram q c ↔ IsRelativeLimitDiagram (arrowTargetComparison q) (transpose c) :=
  Iff.rfl

/-- A cone of arrows is a limit relative to targets and images if its cones of sources and of
targets are limits relative to `q`. -/
theorem isArrowLimitDiagram_of_ends {q : X ⟶ S} (hq : IsCategoricalFibration q)
    {c : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ X} (h₀ : IsRelativeLimitDiagram q (ι₀ ≫ c))
    (h₁ : IsRelativeLimitDiagram q (ι₁ ≫ c)) : IsArrowLimitDiagram q c := by
  refine isRelativeLimitDiagram_boundaryFamilyComparison _ hq _ fun e ↦ ?_
  rw [transpose_evalAtVertex]
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
  fin_cases i
  · exact h₀
  · exact h₁

/-- A simplex that does not lie in the boundary has the last vertex of `Δ[n + 1]`. -/
private theorem eq_boundaryLastVertex {n m : ℕ} (τ : (Δ[m + 1] : SSet.{u}) ⟶ Δ[n + 1])
    (hτ : SSet.yonedaEquiv τ ∉ (boundary (n + 1)).obj _) :
    τ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last (m + 1))) = (boundaryLastVertex n).1 := by
  obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  rw [Equiv.apply_symm_apply] at hτ
  obtain ⟨i, hi⟩ : Fin.last (n + 1) ∈ Set.range (stdSimplex.asOrderHom a) := by
    by_contra h
    exact hτ fun h' ↦ h (h' _)
  apply stdSimplex.ext
  intro j
  fin_cases j
  exact le_antisymm (Fin.le_last _) (hi.symm.trans_le
    ((stdSimplex.asOrderHom a).monotone (Fin.le_last i)))

/-- A cone of identities is a limit relative to targets and images. -/
theorem isArrowLimitDiagram_fst [S.Quasicategory] (q : X ⟶ S) [InnerFibration q]
    (c : simplicialLeftCone K ⟶ X) :
    IsArrowLimitDiagram q (CartesianMonoidalCategory.fst _ _ ≫ c) := by
  refine isRelativeLimitDiagram_of_forall_vertex _ _ fun v n a b h ha ↦ ?_
  obtain ⟨F, rfl⟩ := transpose_bijective.2 a
  obtain ⟨t, σ, hσ, rfl⟩ := exists_eq_arrowTargetBase b
  rw [comp_arrowTargetBase] at h
  obtain ⟨h₁, h₂⟩ := (transpose_comp_arrowTargetComparison_iff _).1 h
  have hv : sliceRight F (boundaryLastVertex n) = SSet.const (c.app (op ⦋0⦌) v) := by
    rw [← HigherAlgebra.Limits.functionSpaceVertexEquiv_symm_transpose_app, ha,
      HigherAlgebra.Limits.functionSpaceVertexEquiv_symm_transpose_app, sliceRight,
      lift_fst_assoc, SSet.const_comp]
  obtain ⟨H, H₁, H₂, H₃, -⟩ := HigherAlgebra.Fibrations.exists_cartesian_homotopy (p := q)
    (boundary (n + 1)) t F σ h₁.symm hσ h₂ (fun m τ hτ w hw ↦ by
      have : w = boundaryLastVertex n := Subtype.ext (hw.trans (eq_boundaryLastVertex τ hτ))
      rw [this]
      change HigherToposTheory.IsCartesianEdge q (sliceRight F _)
      rw [hv]
      exact HigherToposTheory.isPCartesianEdge_const q _) (fun w hw ↦ (hw (by
        rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; trivial)).elim)
  exact ⟨transpose H, by rw [comp_transpose, H₂],
    (transpose_comp_arrowTargetComparison_iff _).2 ⟨H₁, H₃⟩⟩

private abbrev endpoints : twoPoints.{u} ⟶ (Δ[1] : SSet.{u}) :=
  pairOfVertices (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1)

private theorem mono_endpoints : Mono endpoints.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  rintro ⟨a⟩ ⟨b⟩ h
  have h' := congrArg (fun s : (Δ[1] : SSet.{u}).obj d ↦ stdSimplex.asOrderHom s 0) h
  cases a <;> cases b
  · rfl
  · exact absurd h' (by change ¬ (0 : Fin 2) = 1; decide)
  · exact absurd h' (by change ¬ (1 : Fin 2) = 0; decide)
  · rfl

/-- Limit cones of sources and of targets are the ends of a limit cone of arrows with a given
diagram and a given image in `S`. -/
theorem exists_isArrowLimitDiagram {q : X ⟶ S} (hq : IsCategoricalFibration q)
    {c₀ c₁ : simplicialLeftCone K ⟶ X} (h₀ : IsRelativeLimitDiagram q c₀)
    (h₁ : IsRelativeLimitDiagram q c₁) (f : K ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (b : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ S)
    (hf : f ≫ q = simplicialLeftConeDiagram.app K ▷ Δ[1] ≫ b)
    (hf₀ : ι₀ ≫ f = simplicialLeftConeDiagram.app K ≫ c₀)
    (hf₁ : ι₁ ≫ f = simplicialLeftConeDiagram.app K ≫ c₁)
    (hb₀ : c₀ ≫ q = ι₀ ≫ b) (hb₁ : c₁ ≫ q = ι₁ ≫ b) :
    ∃ c : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      simplicialLeftConeDiagram.app K ▷ Δ[1] ≫ c = f ∧ c ≫ q = b ∧ ι₀ ≫ c = c₀ ∧ ι₁ ≫ c = c₁ ∧
        IsArrowLimitDiagram q c := by
  let L := simplicialLeftCone K
  let i := simplicialLeftConeDiagram.app K
  have : InnerFibration q := hq.innerFibration
  have : Mono endpoints.{u} := mono_endpoints
  let a : L ⊗ twoPoints ⟶ X :=
    { app d := ↾fun av ↦ if av.2.down then c₁.app d av.1 else c₀.app d av.1
      naturality {d e} φ := by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, ⟨v⟩⟩
        cases v
        · exact ConcreteCategory.congr_hom (c₀.naturality φ) x
        · exact ConcreteCategory.congr_hom (c₁.naturality φ) x }
  have ha : i ▷ twoPoints ≫ a = K ◁ endpoints ≫ f := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨v⟩⟩
    cases v
    · exact ConcreteCategory.congr_hom (congr_app hf₀.symm d) x
    · exact ConcreteCategory.congr_hom (congr_app hf₁.symm d) x
  have hb : a ≫ q = L ◁ endpoints ≫ b := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨v⟩⟩
    cases v
    · exact ConcreteCategory.congr_hom (congr_app hb₀ d) x
    · exact ConcreteCategory.congr_hom (congr_app hb₁ d) x
  have atEnd (v : Bool) : lift (𝟙 L) (SSet.const (Y := twoPoints) ⟨v⟩) ≫ a =
      if v then c₁ else c₀ := by
    cases v <;> rfl
  obtain ⟨c, hc, hcq, -, hca⟩ := extendsLimitFamilies q endpoints f b hf (fun e ↦ by
    obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
    fin_cases m
    · exact ⟨c₀, hf₀.symm, hb₀, h₀⟩
    · exact ⟨c₁, hf₁.symm, hb₁, h₁⟩) a ha hb (by
      rintro ⟨v⟩
      rw [sliceLeft, atEnd]
      cases v
      · exact h₀
      · exact h₁)
  have hc₀ : ι₀ ≫ c = c₀ := by
    rw [show c₀ = _ from (atEnd false).symm, ← hca]
    rfl
  have hc₁ : ι₁ ≫ c = c₁ := by
    rw [show c₁ = _ from (atEnd true).symm, ← hca]
    rfl
  exact ⟨c, hc, hcq, hc₀, hc₁, isArrowLimitDiagram_of_ends hq (hc₀ ▸ h₀) (hc₁ ▸ h₁)⟩

/-- Let `c` and `c'` be limit cones of arrows with the same diagram, the same targets and the same
image in `S`. If the sources of `c'` form a limit relative to `q`, then so do the sources
of `c`. -/
theorem IsArrowLimitDiagram.isRelativeLimitDiagram_ι₀ [X.Quasicategory] [S.Quasicategory]
    {q : X ⟶ S} (hq : IsCategoricalFibration q)
    {c c' : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ X} (hc : IsArrowLimitDiagram q c)
    (hc' : IsArrowLimitDiagram q c')
    (hK : simplicialLeftConeDiagram.app K ▷ Δ[1] ≫ c = simplicialLeftConeDiagram.app K ▷ Δ[1] ≫ c')
    (h₁ : ι₁ ≫ c = ι₁ ≫ c') (hS : c ≫ q = c' ≫ q) (h : IsRelativeLimitDiagram q (ι₀ ≫ c')) :
    IsRelativeLimitDiagram q (ι₀ ≫ c) := by
  have : InnerFibration q := hq.innerFibration
  have : InnerFibration (arrowTargetComparison q) :=
    IsCategoricalFibration.innerFibration (isCategoricalFibration_boundaryFamilyComparison _ hq)
  have : ((ihom (Δ[1] : SSet.{u})).obj X).Quasicategory :=
    HigherToposTheory.functorSimplicialSet_quasicategory _ _
  have hc₁ : (ι₁ ≫ c) ≫ q = ι₁ ≫ c ≫ q := Category.assoc _ _ _
  have e := areHomotopic_of_isRelativeLimitDiagram (arrowTargetComparison q) hc' hc
    (by rw [comp_transpose, comp_transpose, hK])
    (((transpose_comp_arrowTargetComparison_iff hc₁).2 ⟨h₁.symm, hS.symm⟩).trans
      ((transpose_comp_arrowTargetComparison_iff hc₁).2 ⟨rfl, rfl⟩).symm)
  have e₀ := e.comp_right (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X)
  rw [transpose_evalAtVertex, transpose_evalAtVertex] at e₀
  exact isRelativeLimitDiagram_of_areHomotopic q h e₀

/-- Let `c` be a limit cone of arrows whose cone of targets is a limit relative to `q`. If the
diagram of sources has a relative limit over the given cone in `S`, then the cone of sources is a
limit relative to `q`. -/
theorem IsArrowLimitDiagram.isRelativeLimitDiagram_ι₀_of_exists [X.Quasicategory]
    [S.Quasicategory] {q : X ⟶ S} (hq : IsCategoricalFibration q)
    {c : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ X} (hc : IsArrowLimitDiagram q c)
    (h₁ : IsRelativeLimitDiagram q (ι₁ ≫ c))
    (h₀ : ∃ c₀ : simplicialLeftCone K ⟶ X, simplicialLeftConeDiagram.app K ≫ c₀ =
      simplicialLeftConeDiagram.app K ≫ ι₀ ≫ c ∧ c₀ ≫ q = ι₀ ≫ c ≫ q ∧
      IsRelativeLimitDiagram q c₀) :
    IsRelativeLimitDiagram q (ι₀ ≫ c) := by
  obtain ⟨c₀, h, h', hl⟩ := h₀
  obtain ⟨c', h₂, h₃, h₄, h₅, h₆⟩ := exists_isArrowLimitDiagram hq hl h₁
    (simplicialLeftConeDiagram.app K ▷ Δ[1] ≫ c) (c ≫ q) (Category.assoc _ _ _)
    ((ι₀_comp_assoc _ _).trans h.symm) (ι₁_comp_assoc _ _) h' (Category.assoc _ _ _)
  exact hc.isRelativeLimitDiagram_ι₀ hq h₆ h₂.symm h₅.symm h₃.symm (h₄.symm ▸ hl)

/-- Limit cones of arrows commute with each other. In a family of arrows over a product of two
cones, let the restrictions to all vertices of the first cone and to the vertices of the base of the
second cone be limit cones of arrows. Then the restriction to the cone point of the second cone is
one too. -/
theorem isArrowLimitDiagram_productLeftCones [X.Quasicategory] [S.Quasicategory] {q : X ⟶ S}
    (hq : IsCategoricalFibration q) {J : SSet.{u}}
    (F : (simplicialLeftCone K ⊗ simplicialLeftCone J) ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (h₁ : ∀ v, IsArrowLimitDiagram q (lift (SSet.const v) (𝟙 (simplicialLeftCone J)) ▷ Δ[1] ≫ F))
    (h₂ : ∀ y : J _⦋0⦌, IsArrowLimitDiagram q
      (lift (𝟙 (simplicialLeftCone K)) (SSet.const (leftConeBaseVertex y)) ▷ Δ[1] ≫ F)) :
    IsArrowLimitDiagram q
      (lift (𝟙 (simplicialLeftCone K)) (SSet.const (simplicialLeftConeVertex J)) ▷ Δ[1] ≫ F) := by
  have : InnerFibration q := hq.innerFibration
  have : ((MonoidalClosed.internalHom.obj (op (Δ[1] : SSet.{u}))).obj X).Quasicategory :=
    HigherToposTheory.functorSimplicialSet_quasicategory _ _
  have := quasicategory_boundaryFamilyComparison (stdSimplex.δ.{u} (0 : Fin 2)) q
  refine (congrArg (IsRelativeLimitDiagram (arrowTargetComparison q)) (comp_transpose _ F)).mp
    (isRelativeLimitDiagram_productLeftCones _
      (isCategoricalFibration_boundaryFamilyComparison _ hq) (transpose F) (fun v ↦ ?_) fun y ↦ ?_)
  · exact (congrArg (IsRelativeLimitDiagram (arrowTargetComparison q)) (comp_transpose _ F)).mpr
      (h₁ v)
  · exact (congrArg (IsRelativeLimitDiagram (arrowTargetComparison q)) (comp_transpose _ F)).mpr
      (h₂ y)

/-- Let a family of arrows over the product of a discrete cone and `K` be given together with a cone
of targets and a cone of images in `S`. Suppose that the restrictions to the vertices of `K` are
limit cones of arrows, that relative limits of sources and targets exist along the discrete cone,
and that limit cones of arrows over `K` exist at the vertices of the discrete base. Then such a cone
exists at the cone point of the discrete cone. -/
theorem exists_isArrowLimitDiagram_conePoint [X.Quasicategory] [S.Quasicategory] {q : X ⟶ S}
    (hq : IsCategoricalFibration q) {J : Type u}
    (f : (simplicialLeftCone (nerve (Discrete J)) ⊗ K) ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (t : simplicialLeftCone (nerve (Discrete J)) ⊗ simplicialLeftCone K ⟶ X)
    (σ : (simplicialLeftCone (nerve (Discrete J)) ⊗ simplicialLeftCone K) ⊗ (Δ[1] : SSet.{u}) ⟶ S)
    (hf : f ≫ q = (_ ◁ simplicialLeftConeDiagram.app K) ▷ Δ[1] ≫ σ)
    (hft : ι₁ ≫ f = _ ◁ simplicialLeftConeDiagram.app K ≫ t) (ht : t ≫ q = ι₁ ≫ σ)
    (h₁ : ∀ k : K _⦋0⦌, IsArrowLimitDiagram q (lift (𝟙 _) (SSet.const k) ▷ Δ[1] ≫ f))
    (h₂ : ∀ v, IsRelativeLimitDiagram q (sliceLeft t v))
    (h₃ : ∀ v, ∀ z : nerve (Discrete J) ⟶ X,
      z ≫ q = simplicialLeftConeDiagram.app _ ≫ sliceLeft (ι₀ ≫ σ) v →
      ∃ c : simplicialLeftCone (nerve (Discrete J)) ⟶ X, simplicialLeftConeDiagram.app _ ≫ c = z ∧
        c ≫ q = sliceLeft (ι₀ ≫ σ) v ∧ IsRelativeLimitDiagram q c)
    (h₄ : ∀ y : (nerve (Discrete J)) _⦋0⦌, ∃ c : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      simplicialLeftConeDiagram.app K ▷ Δ[1] ≫ c =
        lift (SSet.const (leftConeBaseVertex y)) (𝟙 _) ▷ Δ[1] ≫ f ∧
      ι₁ ≫ c = sliceRight t (leftConeBaseVertex y) ∧
      c ≫ q = lift (SSet.const (leftConeBaseVertex y)) (𝟙 _) ▷ Δ[1] ≫ σ ∧
      IsArrowLimitDiagram q c) :
    ∃ c : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      simplicialLeftConeDiagram.app K ▷ Δ[1] ≫ c =
        lift (SSet.const (simplicialLeftConeVertex _)) (𝟙 _) ▷ Δ[1] ≫ f ∧
      ι₁ ≫ c = sliceRight t (simplicialLeftConeVertex _) ∧
      c ≫ q = lift (SSet.const (simplicialLeftConeVertex _)) (𝟙 _) ▷ Δ[1] ≫ σ ∧
      IsArrowLimitDiagram q c := by
  have : InnerFibration q := hq.innerFibration
  have : ((MonoidalClosed.internalHom.obj (op (Δ[1] : SSet.{u}))).obj X).Quasicategory :=
    HigherToposTheory.functorSimplicialSet_quasicategory _ _
  have := quasicategory_boundaryFamilyComparison (stdSimplex.δ.{u} (0 : Fin 2)) q
  have hp : IsCategoricalFibration (arrowTargetComparison q) :=
    isCategoricalFibration_boundaryFamilyComparison _ hq
  have : InnerFibration (arrowTargetComparison q) := IsCategoricalFibration.innerFibration hp
  -- Translate the statement about cones over a vertex `v` of the discrete cone.
  have key (v) : (∃ c : simplicialLeftCone K ⟶ (ihom Δ[1]).obj X,
      simplicialLeftConeDiagram.app K ≫ c = sliceRight (transpose f) v ∧
      c ≫ arrowTargetComparison q = sliceRight (arrowTargetBase q t σ ht) v ∧
      IsRelativeLimitDiagram (arrowTargetComparison q) c) ↔
      ∃ c : simplicialLeftCone K ⊗ (Δ[1] : SSet.{u}) ⟶ X,
        simplicialLeftConeDiagram.app K ▷ Δ[1] ≫ c = lift (SSet.const v) (𝟙 _) ▷ Δ[1] ≫ f ∧
        ι₁ ≫ c = sliceRight t v ∧ c ≫ q = lift (SSet.const v) (𝟙 _) ▷ Δ[1] ≫ σ ∧
        IsArrowLimitDiagram q c := by
    rw [transpose_bijective.surjective.exists]
    refine exists_congr fun c ↦ ?_
    rw [sliceRight, sliceRight, comp_arrowTargetBase, comp_transpose, comp_transpose,
      transpose_bijective.injective.eq_iff, transpose_comp_arrowTargetComparison_iff, and_assoc]
    rfl
  refine (key _).1 (assemble hp (extendsLimitFamilies _) (transpose f)
    (arrowTargetBase q t σ ht) ?_ (fun k ↦ ?_) (fun v z hz ↦ ?_) fun y ↦ (key _).2 (h₄ y))
  · rw [comp_arrowTargetBase]
    exact (transpose_comp_arrowTargetComparison_iff _).2 ⟨hft, hf⟩
  · rw [sliceLeft, comp_transpose]
    exact h₁ k
  · obtain ⟨z, rfl⟩ := transpose_bijective.2 z
    rw [sliceLeft, comp_arrowTargetBase, comp_arrowTargetBase] at hz
    obtain ⟨hz₁, hz₂⟩ := (transpose_comp_arrowTargetComparison_iff _).1 hz
    obtain ⟨c₀, h₅, h₆, h₇⟩ := h₃ v (ι₀ ≫ z) (by
      rw [Category.assoc, hz₂, ι₀_comp_assoc, sliceLeft, ι₀_comp_assoc])
    obtain ⟨c, h₈, h₉, -, h₁₀, h₁₁⟩ := exists_isArrowLimitDiagram hq h₇ (h₂ v) z
      (lift (𝟙 _) (SSet.const v) ▷ Δ[1] ≫ σ) hz₂ h₅.symm hz₁
      (h₆.trans (ι₀_comp_assoc _ _).symm)
      (by rw [sliceLeft, Category.assoc, ht, ι₁_comp_assoc])
    refine ⟨transpose c, (comp_transpose _ _).trans (congrArg transpose h₈), ?_, h₁₁⟩
    rw [sliceLeft, comp_arrowTargetBase]
    exact (transpose_comp_arrowTargetComparison_iff _).2 ⟨h₁₀, h₉⟩

end

end HigherAlgebra.Quasicategory
