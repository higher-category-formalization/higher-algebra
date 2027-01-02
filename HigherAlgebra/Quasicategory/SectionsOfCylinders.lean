module

public import HigherAlgebra.Quasicategory.MapsOverSections
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.PresentableFibrations
public import LeanFormalizations.Quasicategories.CylinderMappingFiber
import HigherAlgebra.Quasicategory.MapsOverPrecomposition
import HigherAlgebra.Quasicategory.SectionSpaceFibers
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Sections over cylinders with prescribed endpoints

Let `q : X ⟶ S` be a categorical fibration. We compare sections of `q` over a shape `B` with
sections over a cylinder `P ⊗ Δ[1]` if `B` is a coCartesian fibration over `Δ[1]` and the cylinder
consists of coCartesian edges (`categoricalEquivalences_fiber_of_isCocartesianEdge`). Sections over
the cylinder with prescribed values at the endpoints form a mapping space in the simplicial set of
functors from `P` to a base change of `X` (`exists_isPullback_cylinderMappingFiber`).

Some lemmas are adapted from partial work by ochachacha.
-/

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.SimplicialMap LeanFormalizations.Quasicategories
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {P Y S X : SSet.{u}} {q : X ⟶ S}

/-- A pullback square on one of two factors. -/
private theorem isPullback_lift {F G B₀ B₁ B₁' : SSet.{u}} {a : F ⟶ G} {b : F ⟶ B₁'} {g₁ : G ⟶ B₁}
    {t : B₁' ⟶ B₁} (sq : IsPullback a b g₁ t) (g₀ : G ⟶ B₀) :
    IsPullback a (lift (a ≫ g₀) b) (lift g₀ g₁) (B₀ ◁ t) := by
  refine ⟨⟨by ext1 <;> simp [sq.w]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c ↦ sq.lift c.fst (c.snd ≫ snd _ _) ?_) (fun c ↦ sq.lift_fst _ _ _)
    (fun c ↦ ?_) fun c m h₁ h₂ ↦ sq.hom_ext ?_ ?_⟩⟩
  · simpa using c.condition =≫ snd _ _
  · have := c.condition =≫ fst _ _
    ext1 <;> simp_all
  · simpa using h₁
  · simpa using h₂ =≫ snd _ _

/-- Let `π : B ⟶ Δ[1]` be a coCartesian fibration with fibers `F₀ : A₀ ⟶ B` and `F₁ : A₁ ⟶ B`. Let
`L : P ⊗ Δ[1] ⟶ B` be a cylinder over `Δ[1]` with coCartesian edges that begins with a categorical
equivalence `e₀ : P ⟶ A₀` and ends with `T : P ⟶ A₁`. Then sections of `q` over `B` with prescribed
restrictions to `A₀` and `A₁` are equivalent to sections of `q` over `P ⊗ Δ[1]` with the
corresponding restrictions to the endpoints. -/
theorem categoricalEquivalences_fiber_of_isCocartesianEdge [X.Quasicategory] [S.Quasicategory]
    (hq : categoricalFibrations q) {B A₀ A₁ : SSet.{u}} {π : B ⟶ Δ[1]}
    (hπ : IsCocartesianFibration π) {F₀ : A₀ ⟶ B} {F₁ : A₁ ⟶ B} {a₀ : A₀ ⟶ Δ[0]} {a₁ : A₁ ⟶ Δ[0]}
    (sq₀ : IsPullback F₀ a₀ π (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
    (sq₁ : IsPullback F₁ a₁ π (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
    {L : P ⊗ Δ[1] ⟶ B} (hL : L ≫ π = snd _ _)
    (hLc : ∀ x, HigherToposTheory.IsCocartesianEdge π (lift (SSet.const x) (𝟙 _) ≫ L))
    {e₀ : P ⟶ A₀} (he₀ : categoricalEquivalences e₀) {T : P ⟶ A₁} (h₀ : e₀ ≫ F₀ = ι₀ ≫ L)
    (h₁ : T ≫ F₁ = ι₁ ≫ L) {b : B ⟶ S} {b₀ : A₀ ⟶ S} {b₁ : A₁ ⟶ S}
    (hb₀ : F₀ ≫ b = b₀) (hb₁ : F₁ ≫ b = b₁) {c : P ⊗ Δ[1] ⟶ S} (hc : L ≫ b = c)
    {c₀ c₁ : P ⟶ S} (hc₀ : ι₀ ≫ c = c₀) (hc₁ : ι₁ ≫ c = c₁) (hc₀' : e₀ ≫ b₀ = c₀)
    (hT : T ≫ b₁ = c₁) {x : Δ[0] ⟶ sectionSpace q b₀} {y : Δ[0] ⟶ sectionSpace q b₁}
    {R R' : SSet.{u}} {i : R ⟶ sectionSpace q b} {t : R ⟶ Δ[0]}
    (sq : IsPullback i t (lift (sectionSpaceRestrictTo q F₀ hb₀) (sectionSpaceRestrictTo q F₁ hb₁))
      (lift x y)) {i' : R' ⟶ sectionSpace q c} {t' : R' ⟶ Δ[0]}
    (sq' : IsPullback i' t'
      (lift (sectionSpaceRestrictTo q ι₀ hc₀) (sectionSpaceRestrictTo q ι₁ hc₁))
      (lift (x ≫ sectionSpaceRestrictTo q e₀ hc₀') (y ≫ sectionSpaceRestrictTo q T hT)))
    {m : R ⟶ R'} (hm : m ≫ i' = i ≫ sectionSpaceRestrictTo q L hc) :
    categoricalEquivalences m := by
  have hf₀ : F₀ ≫ π = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by rw [sq₀.w, SSet.comp_const]
  have hf₁ : F₁ ≫ π = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by rw [sq₁.w, SSet.comp_const]
  have hM (k : Fin 2) : Mono (SSet.const (stdSimplex.obj₀Equiv.symm k) : Δ[0] ⟶ Δ[1]) :=
    stdSimplex.isTerminalObj₀.mono_from _
  have : Mono F₀ := (MorphismProperty.monomorphisms _).of_isPullback sq₀.flip (hM 0)
  have : Mono F₁ := (MorphismProperty.monomorphisms _).of_isPullback sq₁.flip (hM 1)
  let W : IntervalCorrespondence P A₁ := ⟨B, π, e₀ ≫ sq₀.isoPullback.hom, sq₁.isoPullback.hom,
    categoricalEquivalences.comp_mem _ _ he₀ (MorphismProperty.of_isIso _ _),
    MorphismProperty.of_isIso _ _⟩
  have hW₀ : W.sourceInclusion = e₀ ≫ F₀ := by simp [IntervalCorrespondence.sourceInclusion, W]
  have hW₁ : W.targetInclusion = F₁ := sq₁.isoPullback_hom_fst
  obtain ⟨j, hj, -, rfl, hv⟩ := W.exists_categoricalCylinderComparison hπ (f := T)
    ⟨L, hL, hW₀.trans h₀ |>.symm, (congrArg (T ≫ ·) hW₁).trans h₁ |>.symm⟩ hLc
  rw [hW₁] at hv
  have sqL := LeftExtensionCylinder.isPushout T
  let u := LeftExtensionCylinder.prismIn T
  let v := LeftExtensionCylinder.targetIn T
  have hv' : v ≫ j ≫ b = b₁ := by rw [← hb₁, ← hv, Category.assoc]
  have hu : u ≫ j ≫ b = c := by rw [← hc, Category.assoc]
  have sq₂ := isPullback_lift (isPullback_sectionSpaceRestrictTo_of_isPushout sqL q hu hv' hc₁ hT)
    (sectionSpaceRestrictTo q ι₀ hc₀)
  have hF := categoricalFibrations_lift_sectionSpaceRestrictTo F₀ F₁ hf₀ hf₁ hq hb₀ hb₁
  have : Mono (ι₀ : P ⟶ P ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst P)
  have : Mono (ι₁ : P ⟶ P ⊗ Δ[1]) := mono_of_mono_fac (ι₁_fst P)
  have hι := categoricalFibrations_lift_sectionSpaceRestrictTo (ι₀ : P ⟶ P ⊗ Δ[1]) ι₁
    (π := snd _ _) (ι₀_snd P) (ι₁_snd P) hq hc₀ hc₁
  have : InnerFibration q := IsCategoricalFibration.innerFibration
    ((isCategoricalFibration_iff_categoricalFibrations q).2 hq)
  have hQ {B : SSet.{u}} (b : B ⟶ S) : (sectionSpace q b).Quasicategory :=
    PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration q b
  have (Y Z : SSet.{u}) [Y.Quasicategory] [Z.Quasicategory] : (Y ⊗ Z).Quasicategory :=
    quasicategory_of_innerFibration (snd Y Z)
  have hw : lift (x ≫ sectionSpaceRestrictTo q e₀ hc₀') y ≫ _ ◁ sectionSpaceRestrictTo q T hT =
      lift (x ≫ sectionSpaceRestrictTo q e₀ hc₀') (y ≫ sectionSpaceRestrictTo q T hT) :=
    lift_whiskerLeft _ _ _
  have hi' := sq'.w
  rw [← hw, ← Category.assoc] at hi'
  let n := sq₂.lift i' _ hi'
  have sq₃ : IsPullback n t' _ _ := IsPullback.of_right
    (by rw [hw, sq₂.lift_fst]; exact sq') (sq₂.lift_snd _ _ hi') sq₂
  have hr : sectionSpaceRestrictTo q j rfl ≫ lift (sectionSpaceRestrictTo q u hu ≫
      sectionSpaceRestrictTo q ι₀ hc₀) (sectionSpaceRestrictTo q v hv') =
        lift (sectionSpaceRestrictTo q F₀ hb₀) (sectionSpaceRestrictTo q F₁ hb₁) ≫
          (sectionSpaceRestrictTo q e₀ hc₀' ⊗ₘ 𝟙 _) := by
    rw [lift_map, comp_lift]
    simp only [sectionSpaceRestrictTo_comp, Category.comp_id]
    congr 1 <;> exact sectionSpaceRestrictTo_congr q (by simp [h₀, hv, u, v]) _ _
  refine categoricalEquivalences_of_pullbackMap sq.flip sq₃.flip
    (categoricalFibrations_le_quasicategoryIsofibrations _ hF)
    (categoricalFibrations_le_quasicategoryIsofibrations _
      (categoricalFibrations.of_isPullback sq₂ hι)) (r := 𝟙 _)
    (by rw [lift_map, Category.id_comp, Category.comp_id])
    hr.symm (categoricalEquivalences.id_mem _) (categoricalEquivalences.tensorHom
      (isCategoricalEquivalence_sectionSpaceRestrictTo hq hc₀'
        (.of_categoricalEquivalences _ he₀)).categoricalEquivalences
      (categoricalEquivalences.id_mem _))
    (isCategoricalEquivalence_sectionSpaceRestrictTo hq rfl
      (.of_categoricalEquivalences _ hj)).categoricalEquivalences
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (sq₂.hom_ext ?_ ?_)
  · rw [Category.assoc, sq₂.lift_fst, hm, Category.assoc, sectionSpaceRestrictTo_comp]
  · rw [Category.assoc, Category.assoc, hr, sq₃.w, reassoc_of% sq.w, lift_map, ← Category.assoc,
      Category.comp_id]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

variable {φ : (Δ[1] : SSet.{u}) ⟶ S}

private theorem curry_fst_comp {Q K : SSet.{u}} (f : P ⟶ Q) :
    curry (fst P K ≫ f) = SSet.const (functionSpaceVertexEquiv P Q f) := by
  have hv : SSet.const (functionSpaceVertexEquiv P Q f) = curry (fst P Δ[0] ≫ f) := by
    apply SSet.yonedaEquiv.injective
    rfl
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from K) (functionSpaceVertexEquiv P Q f), hv,
    ← curry_natural_left, whiskerLeft_fst_assoc]

/-- Sections over a point form a simplicial subset of the total space. -/
private theorem exists_mono_sectionSpace_point (a : (Δ[0] : SSet.{u}) ⟶ S) :
    ∃ k : sectionSpace q a ⟶ X, Mono k ∧ ∀ {K : SSet.{u}} (s : K ⟶ sectionSpace q a),
      s ≫ k = lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫
        (sectionSpaceHomEquiv q a K s).val := by
  let k : sectionSpace q a ⟶ X := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
    (sectionSpaceHomEquiv q a _ (𝟙 _)).val
  have hk {K : SSet.{u}} (s : K ⟶ sectionSpace q a) : s ≫ k =
      lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫ (sectionSpaceHomEquiv q a K s).val := by
    rw [← Category.comp_id s, sectionSpaceHomEquiv_comp_parameter, Category.assoc, Category.id_comp,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp))
  refine ⟨k, ⟨fun s s' h ↦ sectionSpace_hom_ext ?_⟩, hk⟩
  rw [hk, hk] at h
  have he (K : SSet.{u}) : snd Δ[0] K ≫ lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  simpa only [reassoc_of% he] using congrArg (snd Δ[0] _ ≫ ·) h

private theorem mono_tensorHom {X X' Y Y' : SSet.{u}} (k : X ⟶ Y) (k' : X' ⟶ Y') [Mono k]
    [Mono k'] : Mono (k ⊗ₘ k') :=
  ⟨fun a b h ↦ CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono k).1 (by simpa using h =≫ fst _ _))
    ((cancel_mono k').1 (by simpa using h =≫ snd _ _))⟩

/-- Sections over `Δ[1]` with the prescribed values `v₀` and `v₁` at the vertices are the sections
with prescribed restrictions to the vertices. -/
theorem isPullback_sectionSpaceRestrictTo_vertices
    {v₀ : (strictFiber q (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) _⦋0⦌}
    {v₁ : (strictFiber q (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) _⦋0⦌}
    {x : Δ[0] ⟶ sectionSpace q (stdSimplex.δ 1 ≫ φ)}
    {y : Δ[0] ⟶ sectionSpace q (stdSimplex.δ 0 ≫ φ)}
    (hx : sectionAt x (stdSimplex.obj₀Equiv.symm 0) =
      SSet.const ((pullback.fst q _).app (op ⦋0⦌) v₀))
    (hy : sectionAt y (stdSimplex.obj₀Equiv.symm 0) =
      SSet.const ((pullback.fst q _).app (op ⦋0⦌) v₁))
    {ev₀ : sectionSpace q φ ⟶ strictFiber q _} {ev₁ : sectionSpace q φ ⟶ strictFiber q _}
    (h₀ : ev₀ ≫ pullback.fst _ _ =
      leftCylinderEndpoint 0 _ ≫ (sectionSpaceHomEquiv q φ _ (𝟙 _)).val)
    (h₁ : ev₁ ≫ pullback.fst _ _ =
      leftCylinderEndpoint 1 _ ≫ (sectionSpaceHomEquiv q φ _ (𝟙 _)).val)
    {R : SSet.{u}} {i : R ⟶ sectionSpace q φ} {t : R ⟶ Δ[0]}
    (sq : IsPullback i t (lift ev₀ ev₁) (SSet.const (Y := strictFiber q _ ⊗ strictFiber q _)
      (v₀, v₁))) :
    IsPullback i t (lift (sectionSpaceRestrictTo q (stdSimplex.δ 1) rfl)
      (sectionSpaceRestrictTo q (stdSimplex.δ 0) rfl)) (lift x y) := by
  -- We may compose with the inclusions of the fibers of `q` into `X`.
  let k : strictFiber q (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ⊗
    strictFiber q (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ⟶ X ⊗ X :=
      pullback.fst _ _ ⊗ₘ pullback.fst _ _
  have hM (s : S _⦋0⦌) : Mono (SSet.const s : Δ[0] ⟶ S) := stdSimplex.isTerminalObj₀.mono_from _
  have : Mono k := mono_tensorHom _ _
  replace sq : IsPullback i t (lift ev₀ ev₁ ≫ k) (SSet.const (v₀, v₁) ≫ k) :=
    ⟨⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩,
      ⟨PullbackCone.isLimitOfCompMono _ _ k _ sq.isLimit⟩⟩
  obtain ⟨k₀, _, hk₀⟩ := exists_mono_sectionSpace_point (q := q) (stdSimplex.δ 1 ≫ φ)
  obtain ⟨k₁, _, hk₁⟩ := exists_mono_sectionSpace_point (q := q) (stdSimplex.δ 0 ≫ φ)
  have hv {a : Δ[0] ⟶ S} {k : sectionSpace q a ⟶ X} {z : Δ[0] ⟶ sectionSpace q a} {v : X _⦋0⦌}
      (hk : z ≫ k = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        (sectionSpaceHomEquiv q a _ z).val)
      (hz : sectionAt z (stdSimplex.obj₀Equiv.symm 0) = SSet.const v) :
      z ≫ k = SSet.const v := by
    rw [hk, ← hz, sectionAt]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hf : lift ev₀ ev₁ ≫ k =
        lift (sectionSpaceRestrictTo q (stdSimplex.δ 1) rfl)
          (sectionSpaceRestrictTo q (stdSimplex.δ 0) rfl) ≫ (k₀ ⊗ₘ k₁) := by
    have h₂ := sectionSpaceHomEquiv_restrictTo q (stdSimplex.δ 1) (g := φ) rfl (𝟙 _)
    have h₃ := sectionSpaceHomEquiv_restrictTo q (stdSimplex.δ 0) (g := φ) rfl (𝟙 _)
    rw [Category.id_comp] at h₂ h₃
    rw [lift_map, lift_map, h₀, h₁, hk₀, hk₁, h₂, h₃, ← Category.assoc, ← Category.assoc,
      lift_whiskerRight, lift_whiskerRight, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const,
      SSet.comp_const, SSet.comp_const]
    rfl
  have hg : SSet.const (v₀, v₁) ≫ k = lift x y ≫ (k₀ ⊗ₘ k₁) := by
    rw [lift_map, hv (hk₀ x) hx, hv (hk₁ y) hy]
    exact SSet.const_comp (Y := strictFiber q _ ⊗ strictFiber q _) (v₀, v₁) k
  have := mono_tensorHom k₀ k₁
  have hw := sq.w
  rw [hf, hg, ← Category.assoc, ← Category.assoc, cancel_mono] at hw
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ sq.lift c.fst c.snd ?_)
    (fun c ↦ sq.lift_fst _ _ _) (fun c ↦ sq.lift_snd _ _ _) fun c m h₁ h₂ ↦ sq.hom_ext ?_ ?_⟩⟩
  · rw [hf, hg, ← Category.assoc, c.condition, Category.assoc]
  · rw [h₁, sq.lift_fst]
  · rw [h₂, sq.lift_snd]

/-- Currying a map `P ⊗ (Δ[1] ⊗ K) ⟶ Q` with prescribed restrictions to the endpoints gives a map to
a mapping space in `Fun(P, Q)`. -/
theorem exists_cylinderMappingFiber_of_endpoints {Q K : SSet.{u}} {f g : P ⟶ Q}
    (G : P ⊗ ((Δ[1] : SSet.{u}) ⊗ K) ⟶ Q) (h₀ : P ◁ leftCylinderEndpoint 0 K ≫ G = fst P K ≫ f)
    (h₁ : P ◁ leftCylinderEndpoint 1 K ≫ G = fst P K ≫ g) :
    ∃ ψ : K ⟶
        cylinderMappingFiber (functionSpaceVertexEquiv P Q f) (functionSpaceVertexEquiv P Q g),
      (cylinderMappingFiberHomEquiv _ _ ψ).val = curry G := by
  let E := cylinderMappingFiberHomEquiv (T := K) (functionSpaceVertexEquiv P Q f)
    (functionSpaceVertexEquiv P Q g)
  exact ⟨E.symm ⟨curry G, by rw [← curry_natural_left, h₀, curry_fst_comp], by
    rw [← curry_natural_left, h₁, curry_fst_comp]⟩, congrArg Subtype.val (E.apply_symm_apply _)⟩

/-- Let `f` and `g` be maps from `P` to the base change of `q : X ⟶ S` along `φ : Δ[1] ⟶ S` with
values over the two endpoints. The mapping space from `f` to `g` in the simplicial set of functors
is the simplicial set of sections of `q` over the cylinder `P ⊗ Δ[1]` that restrict to `f` and
`g`. -/
theorem exists_isPullback_cylinderMappingFiber {f g : P ⟶ pullback φ q}
    (hf : f ≫ pullback.fst φ q = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (hg : g ≫ pullback.fst φ q = SSet.const (stdSimplex.obj₀Equiv.symm 1))
    {c₀ c₁ : P ⟶ S} (hc₀ : ι₀ ≫ snd P Δ[1] ≫ φ = c₀) (hc₁ : ι₁ ≫ snd P Δ[1] ≫ φ = c₁)
    {x : Δ[0] ⟶ sectionSpace q c₀} {y : Δ[0] ⟶ sectionSpace q c₁}
    (hx : sectionAt x (stdSimplex.obj₀Equiv.symm 0) = f ≫ pullback.snd φ q)
    (hy : sectionAt y (stdSimplex.obj₀Equiv.symm 0) = g ≫ pullback.snd φ q) :
    ∃ ι : cylinderMappingFiber (functionSpaceVertexEquiv P _ f) (functionSpaceVertexEquiv P _ g) ⟶
        sectionSpace q (snd P Δ[1] ≫ φ),
      IsPullback ι (stdSimplex.isTerminalObj₀.from _) (lift (sectionSpaceRestrictTo q ι₀ hc₀)
        (sectionSpaceRestrictTo q ι₁ hc₁)) (lift x y) ∧
      ∀ {K : SSet.{u}} (χ : K ⟶ _), (sectionSpaceHomEquiv q _ K (χ ≫ ι)).val =
        (α_ P Δ[1] K).hom ≫ uncurry (cylinderMappingFiberHomEquiv _ _ χ).val ≫ pullback.snd φ q ∧
      uncurry (cylinderMappingFiberHomEquiv _ _ χ).val ≫ pullback.fst φ q = snd _ _ ≫ fst _ _ := by
  let M := cylinderMappingFiber (functionSpaceVertexEquiv P _ f) (functionSpaceVertexEquiv P _ g)
  have hend {K : SSet.{u}} (χ : K ⟶ M) : P ◁ leftCylinderEndpoint 0 K ≫
        uncurry (cylinderMappingFiberHomEquiv _ _ χ).val = fst _ _ ≫ f ∧
      P ◁ leftCylinderEndpoint 1 K ≫ uncurry (cylinderMappingFiberHomEquiv _ _ χ).val =
        fst _ _ ≫ g := by
    obtain ⟨h₀, h₁⟩ := (cylinderMappingFiberHomEquiv _ _ χ).property
    rw [← uncurry_natural_left, ← uncurry_natural_left, h₀, h₁, ← curry_fst_comp, ← curry_fst_comp,
      uncurry_curry, uncurry_curry]
    exact ⟨rfl, rfl⟩
  have hfst {K : SSet.{u}} (χ : K ⟶ M) : uncurry (cylinderMappingFiberHomEquiv _ _ χ).val ≫
      pullback.fst φ q = snd _ _ ≫ fst _ _ := by
    have h₀ := (hend χ).1 =≫ pullback.fst φ q
    have h₁ := (hend χ).2 =≫ pullback.fst φ q
    rw [Category.assoc, Category.assoc, hf] at h₀
    rw [Category.assoc, Category.assoc, hg] at h₁
    refine stdSimplex_hom_ext_on_vertices fun ⟨p, t, k⟩ ↦ ?_
    obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases t
    · exact congrArg (fun F : P ⊗ K ⟶ Δ[1] ↦ F.app (op ⦋0⦌) (p, k)) h₀
    · exact congrArg (fun F : P ⊗ K ⟶ Δ[1] ↦ F.app (op ⦋0⦌) (p, k)) h₁
  let ι : M ⟶ sectionSpace q (snd P Δ[1] ≫ φ) := (sectionSpaceHomEquiv q _ _).symm
    ⟨(α_ P Δ[1] M).hom ≫ uncurry (cylinderMappingFiberHomEquiv _ _ (𝟙 M)).val ≫ pullback.snd φ q, by
      rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hfst]
      simp⟩
  have hι {K : SSet.{u}} (χ : K ⟶ M) : (sectionSpaceHomEquiv q _ K (χ ≫ ι)).val =
      (α_ P Δ[1] K).hom ≫ uncurry (cylinderMappingFiberHomEquiv _ _ χ).val ≫ pullback.snd φ q := by
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply, ← Category.comp_id χ,
      cylinderMappingFiberHomEquiv_naturality, uncurry_natural_left]
    simp
  have hα₀ (K : SSet.{u}) : ι₀ ▷ K ≫ (α_ P Δ[1] K).hom = P ◁ leftCylinderEndpoint 0 K := by
    ext1 <;> [skip; ext1] <;> simp [leftCylinderEndpoint, SSet.comp_const]
  have hα₁ (K : SSet.{u}) : ι₁ ▷ K ≫ (α_ P Δ[1] K).hom = P ◁ leftCylinderEndpoint 1 K := by
    ext1 <;> [skip; ext1] <;> simp [leftCylinderEndpoint, SSet.comp_const]
  have hw : ι ≫ lift (sectionSpaceRestrictTo q ι₀ hc₀) (sectionSpaceRestrictTo q ι₁ hc₁) =
      stdSimplex.isTerminalObj₀.from _ ≫ lift x y := by
    have h := hι (𝟙 M)
    rw [Category.id_comp] at h
    rw [comp_lift, comp_lift]
    congr 1 <;> apply sectionSpace_hom_ext
    · rw [sectionSpaceHomEquiv_restrictTo, h, reassoc_of% hα₀, reassoc_of% (hend (𝟙 M)).1,
        sectionSpaceHomEquiv_const, hx]
    · rw [sectionSpaceHomEquiv_restrictTo, h, reassoc_of% hα₁, reassoc_of% (hend (𝟙 M)).2,
        sectionSpaceHomEquiv_const, hy]
  have hex {K : SSet.{u}} (z : K ⟶ sectionSpace q (snd P Δ[1] ≫ φ)) (t : K ⟶ Δ[0])
      (hz : z ≫ lift (sectionSpaceRestrictTo q ι₀ hc₀) (sectionSpaceRestrictTo q ι₁ hc₁) =
        t ≫ lift x y) : ∃ χ : K ⟶ M, χ ≫ ι = z := by
    have hz₀ := congrArg (fun k ↦ (sectionSpaceHomEquiv q _ _ k).val) (hz =≫ fst _ _)
    have hz₁ := congrArg (fun k ↦ (sectionSpaceHomEquiv q _ _ k).val) (hz =≫ snd _ _)
    simp only [Category.assoc, lift_fst, lift_snd, sectionSpaceHomEquiv_restrictTo,
      sectionSpaceHomEquiv_const, hx, hy] at hz₀ hz₁
    obtain ⟨χ, hχ⟩ := exists_cylinderMappingFiber_of_endpoints (f := f) (g := g)
      (pullback.lift (snd _ _ ≫ fst _ _) ((α_ P Δ[1] K).inv ≫ (sectionSpaceHomEquiv q _ _ z).val)
        (by
          have h := (sectionSpaceHomEquiv q _ _ z).property
          simp only [Category.assoc]
          exact Eq.trans (by simp) (congrArg ((α_ P Δ[1] K).inv ≫ ·) h).symm))
      (by
        apply pullback.hom_ext
        · simp [hf, leftCylinderEndpoint, SSet.comp_const]
        · simp [← hz₀, ← reassoc_of% hα₀])
      (by
        apply pullback.hom_ext
        · simp [hg, leftCylinderEndpoint, SSet.comp_const]
        · simp [← hz₁, ← reassoc_of% hα₁])
    refine ⟨χ, sectionSpace_hom_ext ?_⟩
    rw [hι, hχ, uncurry_curry, pullback.lift_snd, Iso.hom_inv_id_assoc]
  have : Mono ι := ⟨fun {K} χ χ' h ↦ by
    have h := congrArg (fun k ↦ (sectionSpaceHomEquiv q _ _ k).val) h
    simp only [hι, cancel_epi] at h
    exact (cylinderMappingFiberHomEquiv _ _).injective (Subtype.ext (uncurry_injective
      (pullback.hom_ext (by rw [hfst, hfst]) h)))⟩
  exact ⟨ι, ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ (hex c.fst c.snd c.condition).choose)
    (fun c ↦ (hex c.fst c.snd c.condition).choose_spec)
    (fun c ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) fun c m h₁ _ ↦ by
      rw [← cancel_mono ι, h₁, (hex c.fst c.snd c.condition).choose_spec]⟩⟩, fun χ ↦ ⟨hι χ, hfst χ⟩⟩

end HigherAlgebra.Quasicategory
