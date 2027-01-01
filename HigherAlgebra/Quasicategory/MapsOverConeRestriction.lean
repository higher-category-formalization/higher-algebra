module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategory.RelativeLimitPrism
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

/-!
# Restriction of maps over a cone

Let `q : X ⟶ S` be a map and let `i : K ⟶ P` be the inclusion of a simplicial set `K` in its left
cone. We consider maps `P ⟶ X` over a fixed map `b : P ⟶ S` with a property `Q`, and their
restrictions to `K`, which have a property `Q'`.

* `trivialKanFibrations_mapsOver_of_isRelativeLimitDiagram`: if the maps with the property `Q` are
  limit diagrams relative to `q`, and each map on `K` with the property `Q'` extends to a map with
  the property `Q`, then restriction to `K` is a trivial Kan fibration.
* `trivialKanFibrations_mapsOver_of_categoricalEquivalences`: let `i : K ⟶ P` be any monomorphism,
  and suppose that `q` is a categorical fibration of quasicategories and that `Q` is invariant under
  equivalence. If restriction to `K` is a categorical equivalence, then it is a trivial Kan
  fibration. In particular each map on `K` with the property `Q'` extends strictly to `P`.
-/

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge overMappingSpace overMappingSpaceVertexEquiv
  simplicialJoin simplicialJoinInr simplicialLeftCone simplicialLeftConeDiagram
  trivialKanFibrations)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {K P X S : SSet.{u}} {q : X ⟶ S} {i : K ⟶ P} {b : P ⟶ S} {Q : (P ⟶ X) → Prop}
  {Q' : (K ⟶ X) → Prop}

/-- Extend a family of maps over a cone from the boundary of the simplex of parameters, if it is
given on the base of the cone for all parameters. -/
private theorem exists_family_extension [InnerFibration q] {b : simplicialJoin Δ[0] K ⟶ S}
    {Q : (simplicialJoin Δ[0] K ⟶ X) → Prop}
    (h₁ : ∀ s, s ≫ q = b → Q s → IsRelativeLimitDiagram q s)
    (h₀ : ∀ t, t ≫ q = simplicialJoinInr Δ[0] K ≫ b → Q' t →
      ∃ s, s ≫ q = b ∧ Q s ∧ simplicialJoinInr Δ[0] K ≫ s = t)
    (n : ℕ) {f : simplicialJoin Δ[0] K ⊗ (∂Δ[n] : SSet.{u}) ⟶ X} {g : K ⊗ Δ[n] ⟶ X}
    (hf : f ≫ q = fst _ _ ≫ b) (hf' : ∀ v, Q (lift (𝟙 _) (SSet.const v) ≫ f))
    (hg : g ≫ q = fst _ _ ≫ simplicialJoinInr Δ[0] K ≫ b)
    (hg' : ∀ v, Q' (lift (𝟙 _) (SSet.const v) ≫ g))
    (h : simplicialJoinInr Δ[0] K ▷ _ ≫ f = K ◁ (∂Δ[n]).ι ≫ g) :
    ∃ l : simplicialJoin Δ[0] K ⊗ Δ[n] ⟶ X, (l ≫ q = fst _ _ ≫ b ∧
      ∀ v, Q (lift (𝟙 _) (SSet.const v) ≫ l)) ∧
      _ ◁ (∂Δ[n]).ι ≫ l = f ∧ simplicialJoinInr Δ[0] K ▷ _ ≫ l = g := by
  cases n with
  | zero =>
    let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have ho {A : SSet.{u}} : fst A Δ[0] ≫ lift (𝟙 A) (SSet.const o) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    obtain ⟨s, hs, hsQ, hst⟩ := h₀ (lift (𝟙 K) (SSet.const o) ≫ g)
      (by rw [Category.assoc, hg, lift_fst_assoc, Category.id_comp]) (hg' o)
    refine ⟨fst _ _ ≫ s, ⟨by rw [Category.assoc, hs], fun v ↦ ?_⟩, ?_, ?_⟩
    · rwa [lift_fst_assoc, Category.id_comp]
    · apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨-, x, hx⟩
      rw [boundary_zero] at hx
      exact hx.elim
    · rw [whiskerRight_fst_assoc, hst, ← Category.assoc, ho, Category.id_comp]
  | succ m =>
    let z := SimplicialSet.JoinPrism.boundaryLast.{u} m.succ_pos
    have hz : (lift (𝟙 (simplicialJoin (Δ[0] : SSet.{u}) K)) (SSet.const z) ≫ f) ≫ q = b := by
      rw [Category.assoc, hf, lift_fst_assoc, Category.id_comp]
    have h₂ := h₁ _ hz (hf' z)
    obtain ⟨l, hl, hl₁, hl₂⟩ := SimplicialSet.JoinPrism.fill_cone K (m + 1) m.succ_pos q
      (fst _ _ ≫ b) f g (by rw [hf, whiskerLeft_fst_assoc])
      (by rw [hg, whiskerRight_fst_assoc]) h h₂
    refine ⟨l, ⟨hl, fun x ↦ ?_⟩, hl₁, hl₂⟩
    let x' : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ :=
      ⟨x, by rw [boundary_obj_eq_univ 0 (m + 1) m.succ_pos]; trivial⟩
    have hx : lift (𝟙 (simplicialJoin (Δ[0] : SSet.{u}) K)) (SSet.const x) =
        lift (𝟙 _) (SSet.const x') ≫ _ ◁ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι := by
      rw [lift_whiskerLeft, SSet.const_comp]
      rfl
    rw [hx, Category.assoc, hl₁]
    exact hf' x'

/-- **Restriction of relative limit diagrams.** Let `P` be the left cone on `K`. Suppose that the
maps `P ⟶ X` over `b` with the property `Q` are limit diagrams relative to `q`, and that every map
`K ⟶ X` over the restriction of `b` with the property `Q'` is the restriction of a map over `b` with
the property `Q`. Then restriction to `K` is a trivial Kan fibration. -/
theorem trivialKanFibrations_mapsOver_of_isRelativeLimitDiagram [InnerFibration q]
    (φ : simplicialLeftCone K ≅ P) (hi : simplicialLeftConeDiagram.app K ≫ φ.hom = i)
    (h₁ : ∀ s, s ≫ q = b → Q s → IsRelativeLimitDiagram q (φ.hom ≫ s))
    (h₀ : ∀ t, t ≫ q = i ≫ b → Q' t → ∃ s, s ≫ q = b ∧ Q s ∧ i ≫ s = t)
    {θ : (mapsOverSubcomplex b q Q : SSet.{u}) ⟶ (mapsOverSubcomplex (i ≫ b) q Q' : SSet.{u})}
    (hθ : θ ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre i).app X) :
    trivialKanFibrations θ := by
  let φ : simplicialJoin Δ[0] K ≅ P := φ
  have hi' : simplicialJoinInr Δ[0] K ≫ φ.hom = i := hi
  have hinv {Y : SSet.{u}} (s : P ⟶ Y) : φ.inv ≫ φ.hom ≫ s = s := φ.inv_hom_id_assoc s
  refine (HigherToposTheory.trivialKanFibrations_iff _).2 fun n ↦ ⟨fun {u v} sq ↦ ?_⟩
  let f := uncurry (u ≫ mapsOverInclusion b q Q)
  let g := uncurry (v ≫ mapsOverInclusion (i ≫ b) q Q')
  obtain ⟨hf, hf'⟩ := (exists_comp_mapsOverInclusion_iff (Q := Q) f).1
    ⟨u, (curry_uncurry _).symm⟩
  obtain ⟨hg, hg'⟩ := (exists_comp_mapsOverInclusion_iff (Q := Q') g).1
    ⟨v, (curry_uncurry _).symm⟩
  have hfg : i ▷ _ ≫ f = K ◁ (boundary.{u} n).ι ≫ g := by
    rw [← uncurry_pre_app, ← uncurry_natural_left, Category.assoc, ← hθ, reassoc_of% sq.w]
  have hl {T : SSet.{u}} (x : T _⦋0⦌) : lift (𝟙 (simplicialJoin Δ[0] K)) (SSet.const x) ≫
      φ.hom ▷ T = φ.hom ≫ lift (𝟙 P) (SSet.const x) := by
    rw [lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id, SSet.comp_const]
  obtain ⟨l, ⟨hl₁, hl₁'⟩, hl₂, hl₃⟩ := exists_family_extension (q := q) (Q' := Q')
    (b := φ.hom ≫ b) (Q := fun s ↦ Q (φ.inv ≫ s))
    (fun s hs hs' ↦ by
      have h := h₁ (φ.inv ≫ s) (by rw [Category.assoc, hs, hinv]) hs'
      exact φ.hom_inv_id_assoc s ▸ h)
    (fun t ht ht' ↦ by
      obtain ⟨s, hs, hs', hst⟩ := h₀ t (by rw [ht, reassoc_of% hi']) ht'
      exact ⟨φ.hom ≫ s, by rw [Category.assoc, hs], by rwa [hinv], by rw [reassoc_of% hi', hst]⟩)
    n (f := φ.hom ▷ _ ≫ f) (g := g)
    (by rw [Category.assoc, hf, whiskerRight_fst_assoc])
    (fun x ↦ by rw [reassoc_of% hl x, hinv]; exact hf' x)
    (by rw [hg, reassoc_of% hi']) hg'
    (by rw [← comp_whiskerRight_assoc, hi', hfg])
  have hφ {T : SSet.{u}} : φ.inv ▷ T ≫ φ.hom ▷ T = 𝟙 _ := by
    rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  obtain ⟨w, hw⟩ := (exists_comp_mapsOverInclusion_iff (Q := Q) (φ.inv ▷ _ ≫ l)).2
    ⟨by rw [Category.assoc, hl₁, whiskerRight_fst_assoc, hinv], fun x ↦ by
      have := hl₁' x
      rwa [lift_whiskerRight_assoc, Category.id_comp, ← Category.comp_id φ.inv,
        ← SSet.comp_const φ.inv, ← comp_lift, Category.assoc]⟩
  refine ⟨⟨⟨w, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (mapsOverInclusion b q Q), Category.assoc, hw]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, whisker_exchange_assoc, hl₂, reassoc_of% hφ]
  · rw [← cancel_mono (mapsOverInclusion (i ≫ b) q Q'), Category.assoc, hθ, reassoc_of% hw]
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, ← comp_whiskerRight_assoc,
      (Iso.comp_inv_eq φ).2 hi'.symm, hl₃]

/-- If restriction along `i` is a trivial Kan fibration, then every map over the restriction of `b`
with the property `Q'` extends to a map over `b` with the property `Q`. -/
theorem exists_extension_of_trivialKanFibrations_mapsOver
    {θ : (mapsOverSubcomplex b q Q : SSet.{u}) ⟶ (mapsOverSubcomplex (i ≫ b) q Q' : SSet.{u})}
    (hθ : θ ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre i).app X)
    (h : trivialKanFibrations θ) {t : K ⟶ X} (ht : t ≫ q = i ≫ b) (ht' : Q' t) :
    ∃ s, s ≫ q = b ∧ Q s ∧ i ≫ s = t := by
  have hl {A Y : SSet.{u}} (x : (Δ[0] : SSet.{u}) _⦋0⦌) (g : A ⟶ Y) :
      lift (𝟙 A) (SSet.const x) ≫ fst _ _ ≫ g = g := by
    rw [lift_fst_assoc, Category.id_comp]
  obtain ⟨y, hy⟩ := (exists_comp_mapsOverInclusion_iff (a := i ≫ b) (p := q) (Q := Q')
    (fst _ (Δ[0] : SSet.{u}) ≫ t)).2 ⟨by rw [Category.assoc, ht], fun x ↦ by rwa [hl]⟩
  obtain ⟨x, hx⟩ := HigherToposTheory.trivialKanFibrations_surjective_app h (op ⦋0⦌)
    (SSet.yonedaEquiv y)
  let k := SSet.yonedaEquiv.symm x
  have hk : k ≫ θ = y := SSet.yonedaEquiv.injective
    ((SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans hx))
  let l := uncurry (k ≫ mapsOverInclusion b q Q)
  obtain ⟨hl₁, hl₂⟩ := (exists_comp_mapsOverInclusion_iff (Q := Q) l).1
    ⟨k, (curry_uncurry _).symm⟩
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨lift (𝟙 P) (SSet.const o) ≫ l, by rw [Category.assoc, hl₁, hl], hl₂ o, ?_⟩
  have hil : i ▷ _ ≫ l = fst _ _ ≫ t := by
    rw [← uncurry_pre_app, Category.assoc, ← hθ, reassoc_of% hk, hy, uncurry_curry]
  rw [← hl o t, ← hil, lift_whiskerRight_assoc, Category.id_comp, ← Category.assoc, comp_lift,
    Category.comp_id, SSet.comp_const]

/-- The maps over a base that send every edge to a coCartesian edge form a class that is invariant
under equivalence. -/
instance isClosedUnderIsomorphisms_mapsOver_isCocartesianEdge [X.Quasicategory] [S.Quasicategory]
    [InnerFibration q] (b : P ⟶ S) : ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk b) (Over.mk q)).HomotopyCategory ↦
        ∀ e : (Δ[1] : SSet.{u}) ⟶ P, IsCocartesianEdge q
          (e ≫ (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left) := by
  have : InnerFibration (Over.mk q).hom := ‹InnerFibration q›
  have : (Over.mk q).left.Quasicategory := ‹X.Quasicategory›
  have : (overMappingSpace (Over.mk b) (Over.mk q)).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  refine ⟨fun {F G} j hF e ↦ ?_⟩
  obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso (F := HomotopyCategory.objEquiv F)
    (G := HomotopyCategory.objEquiv G) j
  exact (isCocartesianEdge_comp_iff_of_homotopy (q := q) H hH e).1 (hF e)

/-- Let `i : K ⟶ P` be a monomorphism and `q` a categorical fibration of quasicategories. Suppose
that the property `Q` of maps over `b` is invariant under equivalence. If restriction along `i` is a
categorical equivalence from the maps over `b` with the property `Q` to the maps over the
restriction of `b` with the property `Q'`, then it is a trivial Kan fibration. -/
theorem trivialKanFibrations_mapsOver_of_categoricalEquivalences [X.Quasicategory]
    [S.Quasicategory] [Mono i] (hq : categoricalFibrations q)
    [ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk b) (Over.mk q)).HomotopyCategory ↦
        Q (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left]
    {θ : (mapsOverSubcomplex b q Q : SSet.{u}) ⟶ (mapsOverSubcomplex (i ≫ b) q Q' : SSet.{u})}
    (hθ : θ ≫ mapsOverInclusion _ _ _ = mapsOverInclusion _ _ _ ≫ (pre i).app X)
    (h : categoricalEquivalences θ) : trivialKanFibrations θ := by
  have : InnerFibration q := ((quasicategoryIsofibrations_iff q).1
    (categoricalFibrations_le_quasicategoryIsofibrations q hq)).1
  have inst {L : SSet.{u}} (a : L ⟶ S) :
      (overMappingSpace (Over.mk a) (Over.mk q)).Quasicategory :=
    have : InnerFibration (Over.mk q).hom := ‹InnerFibration q›
    HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
  have := inst b
  have := inst (i ≫ b)
  obtain ⟨c, hc, hc'⟩ := exists_overMappingSpace_precomp (p := q) i (a := i ≫ b) (b := b) rfl
  have e : θ ≫ (mapsOverSubcomplex (i ≫ b) q Q').ι = (mapsOverSubcomplex b q Q).ι ≫ c := by
    refine overMappingSpace_hom_ext ?_
    rw [Category.assoc, Category.assoc, hc]
    exact hθ
  have hf : categoricalFibrations (θ ≫ (mapsOverSubcomplex (i ≫ b) q Q').ι) := by
    rw [e]
    exact SSet.categoricalFibrations_of_quasicategoryIsofibrations (MorphismProperty.comp_mem _ _ _
      (HigherToposTheory.quasicategoryIsofibrations_fullSubcategory_ι _)
      (categoricalFibrations_le_quasicategoryIsofibrations c (hc' ‹_› hq)))
  have hθ' : categoricalFibrations θ := by
    rw [← HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations] at hf ⊢
    refine fun {_ _} j _ hj ↦ ⟨fun {f g} sq ↦ ?_⟩
    have := hf j hj
    have sq' : CommSq f j (θ ≫ (mapsOverSubcomplex (i ≫ b) q Q').ι)
        (g ≫ (mapsOverSubcomplex (i ≫ b) q Q').ι) :=
      ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    exact CommSq.HasLift.mk' ⟨sq'.lift, sq'.fac_left, by
      rw [← cancel_mono (mapsOverSubcomplex (i ≫ b) q Q').ι, Category.assoc, sq'.fac_right]⟩
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨hθ', h⟩

end HigherAlgebra.Quasicategory
