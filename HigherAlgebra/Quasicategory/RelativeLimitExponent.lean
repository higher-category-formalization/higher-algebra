module

public import HigherAlgebra.Limits.ProductDiagrams
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundary
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
-- The criterion with joined boundaries, `of_boundary_lifts`, is private in this file, and it gives
-- access to the private lemma `boundary_last_vertex`.
import all HigherAlgebra.Quasicategory.FunctorRelativeLimits

/-!
# Relative limits of families with a prescribed restriction

Let `p : X ⟶ S` be a categorical fibration and `j : A ⟶ E` a monomorphism. A family of vertices of
`X` with parameter `E` gives its restriction to `A` and its image in `S`. A cone of families is a
limit relative to this comparison map if its value at each vertex of `E` is a limit relative
to `p`.

We also show that a cone is a relative limit if all its vertices are relative final objects.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (simplicialJoin simplicialJoinBifunctor simplicialLeftCone evalAtVertex
  simplicialJoinInl simplicialJoinInr simplicialJoinInl_naturality simplicialJoinInr_naturality
  simplicialLeftConeVertex leftConeBaseVertex)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram boundaryFamilyComparison
  categoricalFibrations_boundaryFamilyComparison)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open HigherAlgebra.Operad (boundaryTipMap boundary_last_vertex)
open LeanFormalizations.Quasicategories (boundaryLastVertex simplicialJoinColor
  simplicialJoinInl_color isPullback_simplicialJoinInl_color)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Quasicategory

noncomputable section

variable {K X S A E : SSet.{u}}

/-- Restriction of families along `j` and composition with `p` form a categorical fibration. This is
`categoricalFibrations_boundaryFamilyComparison` for the predicate `IsCategoricalFibration`. -/
theorem isCategoricalFibration_boundaryFamilyComparison (j : A ⟶ E) [Mono j] {p : X ⟶ S}
    (hp : IsCategoricalFibration p) :
    IsCategoricalFibration (boundaryFamilyComparison j p).π :=
  HigherToposTheory.SimplicialMap.IsCategoricalFibration.of_categoricalFibrations
    (categoricalFibrations_boundaryFamilyComparison j p
      ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1 hp))

section Families

open HigherAlgebra.Limits (transpose transpose_bijective comp_transpose transpose_pre)

variable {Z Z' : SSet.{u}} (j : A ⟶ E) (p : X ⟶ S)

private theorem transpose_ihom_map (F : Z ⊗ E ⟶ X) :
    transpose F ≫ (ihom E).map p = transpose (F ≫ p) := by
  rw [transpose, transpose, ← curry_natural_right, Category.assoc]

/-- A map to the base of the comparison map, given by a family with parameter `A` and an extension
of its image in `S` to a family with parameter `E`. -/
def familyBase (β : Z ⊗ A ⟶ X) (σ : Z ⊗ E ⟶ S) (h : β ≫ p = Z ◁ j ≫ σ) :
    Z ⟶ (boundaryFamilyComparison j p).pt :=
  (boundaryFamilyComparison j p).isPullback.lift (transpose β) (transpose σ)
    ((transpose_ihom_map p β).trans ((congrArg transpose h).trans (transpose_pre j σ).symm))

variable {j p}

/-- The comparison map sends a family to its restriction to `A` and its image in `S`. -/
theorem transpose_comp_boundaryFamilyComparison_iff {F : Z ⊗ E ⟶ X} {β : Z ⊗ A ⟶ X}
    {σ : Z ⊗ E ⟶ S} (h : β ≫ p = Z ◁ j ≫ σ) :
    transpose F ≫ (boundaryFamilyComparison j p).π = familyBase j p β σ h ↔
      Z ◁ j ≫ F = β ∧ F ≫ p = σ := by
  let Q := boundaryFamilyComparison j p
  have h₁ : transpose F ≫ Q.π ≫ Q.fst = transpose (Z ◁ j ≫ F) :=
    (congrArg (transpose F ≫ ·) Q.π_fst).trans (transpose_pre j F)
  have h₂ : transpose F ≫ Q.π ≫ Q.snd = transpose (F ≫ p) :=
    (congrArg (transpose F ≫ ·) Q.π_snd).trans (transpose_ihom_map p F)
  have h₃ : familyBase j p β σ h ≫ Q.fst = transpose β := Q.isPullback.lift_fst _ _ _
  have h₄ : familyBase j p β σ h ≫ Q.snd = transpose σ := Q.isPullback.lift_snd _ _ _
  constructor
  · intro e
    exact ⟨transpose_bijective.1 (h₁.symm.trans (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Q.fst) e)).trans h₃)), transpose_bijective.1 (h₂.symm.trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Q.snd) e)).trans h₄))⟩
  · rintro ⟨rfl, rfl⟩
    exact Q.isPullback.hom_ext ((Category.assoc _ _ _).trans (h₁.trans h₃.symm))
      ((Category.assoc _ _ _).trans (h₂.trans h₄.symm))

/-- Every map to the base of the comparison map is given by two families. -/
theorem exists_eq_familyBase (z : Z ⟶ (boundaryFamilyComparison j p).pt) :
    ∃ β σ h, z = familyBase j p β σ h := by
  let Q := boundaryFamilyComparison j p
  obtain ⟨β, hβ⟩ := transpose_bijective.2 (z ≫ Q.fst)
  obtain ⟨σ, hσ⟩ := transpose_bijective.2 (z ≫ Q.snd)
  have h : β ≫ p = Z ◁ j ≫ σ := by
    apply transpose_bijective.1
    rw [← transpose_ihom_map, ← transpose_pre, hβ, hσ]
    exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) Q.isPullback.w).trans
      (Category.assoc _ _ _).symm)
  refine ⟨β, σ, h, Q.isPullback.hom_ext ?_ ?_⟩
  · exact hβ.symm.trans (Q.isPullback.lift_fst _ _ _).symm
  · exact hσ.symm.trans (Q.isPullback.lift_snd _ _ _).symm

/-- Maps to the base of the comparison map are natural in the source. -/
theorem comp_familyBase (e : Z' ⟶ Z) {β : Z ⊗ A ⟶ X} {σ : Z ⊗ E ⟶ S} (h : β ≫ p = Z ◁ j ≫ σ) :
    e ≫ familyBase j p β σ h = familyBase j p (e ▷ A ≫ β) (e ▷ E ≫ σ)
      (by rw [Category.assoc, h, whisker_exchange_assoc]) := by
  let Q := boundaryFamilyComparison j p
  apply Q.isPullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (Q.isPullback.lift_fst _ _ _)).trans
      ((comp_transpose e β).trans (Q.isPullback.lift_fst _ _ _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (Q.isPullback.lift_snd _ _ _)).trans
      ((comp_transpose e σ).trans (Q.isPullback.lift_snd _ _ _).symm))

end Families

set_option backward.isDefEq.respectTransparency false in
/-- The base of the comparison map is a quasicategory if `X` and `S` are. -/
theorem quasicategory_boundaryFamilyComparison [S.Quasicategory] (j : A ⟶ E) (p : X ⟶ S)
    [InnerFibration p] : (boundaryFamilyComparison j p).pt.Quasicategory := by
  let Q := boundaryFamilyComparison j p
  have hA : InnerFibration ((ihom A).map p) := inferInstance
  have : InnerFibration Q.snd := by
    rw [innerFibration_iff]
    exact MorphismProperty.of_isPullback Q.isPullback ((innerFibration_iff _).1 hA)
  have : ((internalHom.obj (op E)).obj S).Quasicategory :=
    HigherToposTheory.functorSimplicialSet_quasicategory E S
  exact quasicategory_of_innerFibration Q.snd

set_option backward.isDefEq.respectTransparency false in
/-- A cone of families with parameter `E` is a limit relative to the restriction to `A` and the
image in `S` if its values at the vertices of `E` are limits relative to `p`. -/
theorem isRelativeLimitDiagram_boundaryFamilyComparison (j : A ⟶ E) [Mono j] {p : X ⟶ S}
    (hp : IsCategoricalFibration p) (c : simplicialLeftCone K ⟶ (ihom E).obj X)
    (h : ∀ e : E _⦋0⦌, IsRelativeLimitDiagram p (c ≫ evalAtVertex e X)) :
    IsRelativeLimitDiagram (boundaryFamilyComparison j p).π c := by
  let Q := boundaryFamilyComparison j p
  have : InnerFibration p := hp.innerFibration
  have hQ : InnerFibration Q.π :=
    HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration
      (isCategoricalFibration_boundaryFamilyComparison j hp)
  have h₁ : Q.π ≫ Q.fst = (pre j).app X := Q.π_fst
  have h₂ : Q.π ≫ Q.snd = (ihom E).map p := Q.π_snd
  have hA : InnerFibration ((ihom A).map p) := inferInstance
  have : InnerFibration ((internalHom.obj (op A)).map p) := hA
  have : InnerFibration Q.snd := by
    rw [innerFibration_iff]
    exact MorphismProperty.of_isPullback Q.isPullback ((innerFibration_iff _).1 hA)
  have hs : IsRelativeLimitDiagram Q.snd (c ≫ Q.π) := by
    refine isRelativeLimitDiagram_of_isPullback Q.isPullback ?_
    rw [Category.assoc, h₁]
    refine isRelativeLimitDiagram_ihom_of_pointwise p _ fun a ↦ ?_
    have : (c ≫ (pre j).app X) ≫ evalAtVertex a X = c ≫ evalAtVertex (j.app _ a) X := by
      obtain ⟨c, rfl⟩ := HigherAlgebra.Limits.transpose_bijective.2 c
      rw [HigherAlgebra.Limits.transpose_pre, HigherAlgebra.Limits.transpose_evalAtVertex,
        HigherAlgebra.Limits.transpose_evalAtVertex]
      simpa using HigherAlgebra.Limits.sliceLeft_tensorHom_comp (𝟙 _) j c a
    rw [this]
    exact h _
  rw [isRelativeLimitDiagram_iff_comp _ Q.snd hs, h₂]
  exact isRelativeLimitDiagram_ihom_of_pointwise p c h

/-- A relative limit cone gives extensions from a joined boundary that ends at this cone. -/
private theorem exists_extension_joinBoundary {p : X ⟶ S} {c : simplicialLeftCone K ⟶ X}
    (hc : IsRelativeLimitDiagram p c) (n : ℕ)
    (a : simplicialJoin (∂Δ[n + 1] : SSet.{u}) K ⟶ X)
    (b : simplicialJoin (Δ[n + 1] : SSet.{u}) K ⟶ S)
    (h : a ≫ p = simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 K) ≫ b)
    (ha : simplicialJoinBifunctor.map
      ((SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 K) ≫ a = c) :
    ∃ l : simplicialJoin (Δ[n + 1] : SSet.{u}) K ⟶ X,
      simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 K) ≫ l = a ∧ l ≫ p = b :=
  exists_extension_join_of_relativeLimit_at_lastVertex (boundary (n + 1)).ι p b a h
    (fun x ↦ ⟨⟨x, by rw [boundary_obj_eq_univ 0 _ (Nat.succ_pos n)]; trivial⟩, rfl⟩)
    (boundaryLastVertex n) (fun _ ↦ boundary_last_vertex n) (by exact ha.symm ▸ hc)

section Transpose

open HigherAlgebra.Limits (transpose transpose_bijective comp_transpose)

variable (j : A ⟶ E) (p : X ⟶ S) (g : simplicialLeftCone K ⊗ E ⟶ X)

local notation "J" n =>
  simplicialJoinBifunctor.map (Subcomplex.ι (boundary (n + 1)) ×ₘ 𝟙 K)

set_option backward.isDefEq.respectTransparency false in
/-- A cone of families is a limit relative to the comparison map if and only if families on joined
boundaries that end at this cone extend, with a given restriction to `A` and a given image
in `S`. -/
theorem isRelativeLimitDiagram_boundaryFamilyComparison_iff :
    IsRelativeLimitDiagram (boundaryFamilyComparison j p).π (transpose g) ↔
      ∀ (n : ℕ) (a : simplicialJoin (∂Δ[n + 1] : SSet.{u}) K ⊗ E ⟶ X)
        (β : simplicialJoin (Δ[n + 1] : SSet.{u}) K ⊗ A ⟶ X)
        (σ : simplicialJoin (Δ[n + 1] : SSet.{u}) K ⊗ E ⟶ S), β ≫ p = _ ◁ j ≫ σ →
        _ ◁ j ≫ a = (J n) ▷ A ≫ β → a ≫ p = (J n) ▷ E ≫ σ →
        simplicialJoinBifunctor.map
          ((SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 K) ▷ E ≫ a = g →
        ∃ l : simplicialJoin (Δ[n + 1] : SSet.{u}) K ⊗ E ⟶ X,
          (J n) ▷ E ≫ l = a ∧ _ ◁ j ≫ l = β ∧ l ≫ p = σ := by
  constructor
  · intro h n a β σ hσ h₁ h₂ ha
    obtain ⟨l, hl₁, hl₂⟩ := exists_extension_joinBoundary h n (transpose a)
      (familyBase j p β σ hσ) (by
        rw [comp_familyBase]
        exact (transpose_comp_boundaryFamilyComparison_iff _).2 ⟨h₁, h₂⟩)
      ((comp_transpose _ _).trans (congrArg transpose ha))
    obtain ⟨l, rfl⟩ := transpose_bijective.2 l
    exact ⟨l, transpose_bijective.1 ((comp_transpose _ _).symm.trans hl₁),
      (transpose_comp_boundaryFamilyComparison_iff _).1 hl₂⟩
  · intro h
    refine of_boundary_lifts _ _ fun n a t ht ha ↦ ?_
    obtain ⟨a, rfl⟩ := transpose_bijective.2 a
    obtain ⟨β, σ, hσ, rfl⟩ := exists_eq_familyBase t
    rw [comp_familyBase] at ht
    obtain ⟨h₁, h₂⟩ := (transpose_comp_boundaryFamilyComparison_iff _).1 ht
    obtain ⟨l, h₃, h₄⟩ := h n a β σ hσ h₁ h₂
      (transpose_bijective.1 ((comp_transpose _ _).symm.trans ha))
    exact ⟨transpose l, (comp_transpose _ _).trans (congrArg transpose h₃),
      (transpose_comp_boundaryFamilyComparison_iff _).2 h₄⟩

end Transpose

private theorem joinMap_inl {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (simplicialJoinBifunctor.map (f ×ₘ 𝟙 K)).app (op ⦋0⦌)
      ((simplicialJoinInl A K).app (op ⦋0⦌) x) =
        (simplicialJoinInl B K).app (op ⦋0⦌) (f.app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (congr_app (simplicialJoinInl_naturality f (𝟙 K)) (op ⦋0⦌)) x

private theorem joinMap_inr {A B : SSet.{u}} (f : A ⟶ B) (k : K _⦋0⦌) :
    (simplicialJoinBifunctor.map (f ×ₘ 𝟙 K)).app (op ⦋0⦌)
      ((simplicialJoinInr A K).app (op ⦋0⦌) k) = (simplicialJoinInr B K).app (op ⦋0⦌) k :=
  ConcreteCategory.congr_hom (congr_app (simplicialJoinInr_naturality f (𝟙 K)) (op ⦋0⦌)) k

/-- The last vertex of a simplex of `Δ[n + 1] ⋆ K` outside `∂Δ[n + 1] ⋆ K` lies in the join of the
last vertex of `Δ[n + 1]` with `K`. -/
private theorem exists_last_vertex_eq (n d : ℕ)
    (σ : (Δ[d + 1] : SSet.{u}) ⟶ simplicialJoin (Δ[n + 1] : SSet.{u}) K)
    (hσ : SSet.yonedaEquiv σ ∉
      Set.range ((simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 K)).app _)) :
    ∃ v : (simplicialLeftCone K) _⦋0⦌,
      (simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 K)).app (op ⦋0⦌)
        ((boundaryTipMap n K).app (op ⦋0⦌) v) =
          σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last (d + 1))) := by
  let z := σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last (d + 1)))
  rcases HigherToposTheory.simplicialJoin_vertex_mem_range _ K z with ⟨x, hx⟩ | ⟨k, hk⟩
  · -- If the last vertex lies in the simplex, then so does the whole of `σ`.
    let q := simplicialJoinColor (Δ[n + 1] : SSet.{u}) K
    have h₀ : (σ ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last (d + 1))) =
        stdSimplex.obj₀Equiv.symm 0 := by
      change q.app (op ⦋0⦌) z = _
      rw [← hx]
      have h := ConcreteCategory.congr_hom (congr_app
        (simplicialJoinInl_color (Δ[n + 1] : SSet.{u}) K) (op ⦋0⦌)) x
      rw [stdSimplex.δ_one_eq_const, SSet.comp_const] at h
      exact h.trans (by simp)
    have hq : σ ≫ q = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
      rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro i
      change SSet.yonedaEquiv (σ ≫ q) i = (0 : Fin 2)
      have hi := stdSimplex.monotone_apply (SSet.yonedaEquiv (σ ≫ q)) (Fin.le_last i)
      have hl : SSet.yonedaEquiv (σ ≫ q) (Fin.last (d + 1)) = 0 := by
        have hs : σ ≫ q = SSet.yonedaEquiv.symm (SSet.yonedaEquiv (σ ≫ q)) :=
          (SSet.yonedaEquiv.symm_apply_apply _).symm
        rw [hs, show stdSimplex.obj₀Equiv.symm (Fin.last (d + 1)) = stdSimplex.objEquiv.symm
          (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))) from rfl,
          SSet.yonedaEquiv_symm_app_objEquiv_symm] at h₀
        exact congrArg (fun s : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ s 0) h₀
      exact le_antisymm (hi.trans hl.le) (Fin.zero_le _)
    obtain ⟨g, hg, -⟩ := (isPullback_simplicialJoinInl_color _ K).exists_lift σ _ hq
    have hg' : SSet.yonedaEquiv g ∉ Set.range ((boundary (n + 1)).ι.app _) := by
      rintro ⟨y, hy⟩
      refine hσ ⟨(simplicialJoinInl _ K).app _ y, ?_⟩
      have h := ConcreteCategory.congr_hom (congr_app
        (simplicialJoinInl_naturality (boundary.{u} (n + 1)).ι (𝟙 K)) _) y
      refine h.trans ((congrArg ((simplicialJoinInl _ K).app _) hy).trans ?_)
      exact (SSet.yonedaEquiv_comp g (simplicialJoinInl _ K)).symm.trans
        (congrArg SSet.yonedaEquiv hg)
    refine ⟨simplicialLeftConeVertex K, ?_⟩
    have ht : (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = boundaryLastVertex n := by simp
    rw [HigherToposTheory.simplicialLeftConeVertex_eq, joinMap_inl, joinMap_inl, ht,
      HigherAlgebra.Operad.boundary_last_vertex n g hg', ← hg]
    rfl
  · refine ⟨leftConeBaseVertex k, ?_⟩
    rw [joinMap_inr, joinMap_inr]
    exact hk

/-- A cone is a limit relative to `p` if boundaries of simplices whose last vertex is a vertex of
the cone can be filled over `S`. -/
theorem isRelativeLimitDiagram_of_forall_vertex (p : X ⟶ S) (c : simplicialLeftCone K ⟶ X)
    (h : ∀ (v : (simplicialLeftCone K) _⦋0⦌) (n : ℕ) (a : (∂Δ[n + 1] : SSet.{u}) ⟶ X)
      (b : (Δ[n + 1] : SSet.{u}) ⟶ S), a ≫ p = (boundary (n + 1)).ι ≫ b →
      a.app (op ⦋0⦌) (boundaryLastVertex n) = c.app (op ⦋0⦌) v →
      ∃ l : (Δ[n + 1] : SSet.{u}) ⟶ X, (boundary (n + 1)).ι ≫ l = a ∧ l ≫ p = b) :
    IsRelativeLimitDiagram p c := by
  refine of_boundary_lifts p c fun n a t ht ha ↦ ?_
  have : Mono (simplicialJoinBifunctor.map ((boundary.{u} (n + 1)).ι ×ₘ 𝟙 K)) :=
    HigherToposTheory.simplicialJoin_map_mono _ _
  have sq : CommSq a (simplicialJoinBifunctor.map ((boundary (n + 1)).ι ×ₘ 𝟙 K)) p t := ⟨ht⟩
  have : sq.HasLift := by
    refine HigherToposTheory.hasLift_of_lastVertices_of_cells sq
      (fun x ↦ ∃ v, x = c.app (op ⦋0⦌) v) 0
      (HigherAlgebra.Operad.joinBoundary_surjective_zero n K) (fun n _ ↦ Nat.zero_le n) ?_ ?_
    · intro d s
      obtain ⟨v, hv⟩ := exists_last_vertex_eq n d s.map (by
        rw [relativeCellComplexOfMono.Cell.map, Equiv.apply_symm_apply]
        exact s.notMem)
      refine ⟨_, hv, v, ?_⟩
      rw [← ha]
      rfl
    · rintro d - a' b' s ⟨v, hv⟩
      obtain ⟨l, h₁, h₂⟩ := h v d a' b' s.w hv
      exact ⟨⟨l, h₁, h₂⟩⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end

end HigherAlgebra.Quasicategory
