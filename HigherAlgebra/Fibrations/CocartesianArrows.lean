module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.Fibrations.EdgeHomotopies
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Quasicategory.CocartesianFamilyExtension
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.RelativeLimitExponent
import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter6.AdjunctionCounits
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Arrows of a fibration over a homotopy

Let `q : X ⟶ S` be a map, and let `H : O × Δ¹ ⟶ S` be a homotopy. We define the simplicial set
`cocartesianArrows q H` of coCartesian arrows of `X` over `H`. A map from `T` to it consists of a
map `t : T ⟶ O` and a homotopy `T × Δ¹ ⟶ X` over the restriction of `H` to `T` whose edges at the
vertices of `T` are coCartesian.

Let `q` be a coCartesian fibration of quasicategories.

* An arrow is determined by its source: the source map to the pullback of `X` along the start of `H`
  is a trivial Kan fibration (`trivialKanFibrations_source`).
* The arrows form a coCartesian fibration over `O`, and an edge is coCartesian if and only if its
  source is (`isCocartesianEdge_base_iff`). Then its target is coCartesian as well.
* The target map to the pullback of `X` along the end of `H` is a categorical fibration
  (`categoricalFibrations_target`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open HigherToposTheory.PointwiseKanExtension (boundaryFamilyComparison
  categoricalFibrations_boundaryFamilyComparison)
open HigherToposTheory.CartesianIntervalCorrespondence
  (isCocartesianEdge_iff_of_equivalence_over isCocartesianFibration_iff_of_equivalence_over)
open HigherToposTheory.CocartesianSliceExponentials (isCocartesianEdge_iff_of_isPullback)
open HigherToposTheory.SliceClassification (homEdge homEdge_naturality homEdge_yoneda)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

open HigherAlgebra.Limits (comp_transpose functionSpaceVertexEquiv_symm_transpose_app transpose
  transpose_bijective)

variable {O S T T' X : SSet.{u}} (q : X ⟶ S) (H : O ⊗ (Δ[1] : SSet.{u}) ⟶ S)

/-! ### All arrows -/

/-- The simplicial set of all arrows over `H`. -/
private noncomputable abbrev arrows : SSet.{u} :=
  pullback ((ihom (Δ[1] : SSet.{u})).map q) (transpose H)

private noncomputable def arrowsBase : arrows q H ⟶ O := pullback.snd _ _

private noncomputable def universalArrow : arrows q H ⊗ (Δ[1] : SSet.{u}) ⟶ X :=
  (transpose_bijective.2 (pullback.fst ((ihom (Δ[1] : SSet.{u})).map q) (transpose H))).choose

private theorem transpose_universalArrow : transpose (universalArrow q H) =
    pullback.fst ((ihom (Δ[1] : SSet.{u})).map q) (transpose H) :=
  (transpose_bijective.2 _).choose_spec

private theorem transpose_ihom_map (F : T ⊗ (Δ[1] : SSet.{u}) ⟶ X) :
    transpose F ≫ (ihom _).map q = transpose (F ≫ q) := by
  rw [transpose, transpose, ← curry_natural_right, Category.assoc]

private theorem universalArrow_comp :
    universalArrow q H ≫ q = arrowsBase q H ▷ _ ≫ H := by
  apply transpose_bijective.1
  rw [← transpose_ihom_map, transpose_universalArrow, pullback.condition, comp_transpose]
  rfl

variable {q H}

private theorem arrows_hom_ext {f g : T ⟶ arrows q H} (h₁ : f ≫ arrowsBase q H = g ≫ arrowsBase q H)
    (h₂ : f ▷ _ ≫ universalArrow q H = g ▷ _ ≫ universalArrow q H) : f = g := by
  refine pullback.hom_ext ?_ h₁
  rw [← transpose_universalArrow, comp_transpose, comp_transpose, h₂]

private theorem exists_arrows_lift (t : T ⟶ O) (h : T ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (hh : h ≫ q = t ▷ _ ≫ H) : ∃ f : T ⟶ arrows q H, f ≫ arrowsBase q H = t ∧
      f ▷ _ ≫ universalArrow q H = h := by
  have w : transpose h ≫ (ihom (Δ[1] : SSet.{u})).map q = t ≫ transpose H := by
    rw [transpose_ihom_map, hh, comp_transpose]
  refine ⟨pullback.lift _ _ w, pullback.lift_snd _ _ _, transpose_bijective.1 ?_⟩
  rw [← comp_transpose, transpose_universalArrow]
  exact pullback.lift_fst _ _ _

/-! ### CoCartesian arrows -/

variable (q H)

private noncomputable def cocartesianProperty : ObjectProperty (arrows q H).HomotopyCategory :=
  fun x ↦ IsCocartesianEdge q
    (lift (SSet.const (HomotopyCategory.objEquiv x)) (𝟙 _) ≫ universalArrow q H)

/-- The simplicial set of the coCartesian arrows of `X` over the homotopy `H`. -/
noncomputable def cocartesianArrows : SSet.{u} :=
  HigherToposTheory.fullSubcategory _ (cocartesianProperty q H)

private noncomputable def arrowsInclusion : cocartesianArrows q H ⟶ arrows q H :=
  (HigherToposTheory.fullSubcategory _ (cocartesianProperty q H)).ι

private instance : Mono (arrowsInclusion q H) :=
  inferInstanceAs (Mono (Subcomplex.ι _))

namespace cocartesianArrows

/-- The map to `O` that sends an arrow to its parameter. -/
noncomputable def base : cocartesianArrows q H ⟶ O := arrowsInclusion q H ≫ arrowsBase q H

/-- The universal family of coCartesian arrows. -/
noncomputable def arrow : cocartesianArrows q H ⊗ (Δ[1] : SSet.{u}) ⟶ X :=
  arrowsInclusion q H ▷ _ ≫ universalArrow q H

/-- The arrows lie over the homotopy `H`. -/
theorem arrow_comp : arrow q H ≫ q = base q H ▷ _ ≫ H := by
  rw [arrow, Category.assoc, universalArrow_comp, base, comp_whiskerRight, Category.assoc]

/-- The arrows are coCartesian. -/
theorem isCocartesianEdge_arrow (x : (cocartesianArrows q H) _⦋0⦌) :
    IsCocartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ arrow q H) := by
  have := (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 x.2
  rw [arrow, lift_whiskerRight_assoc, SSet.const_comp]
  exact this

variable {q H}

/-- Maps to the simplicial set of coCartesian arrows are equal if their parameters and their arrows
are equal. -/
theorem hom_ext {f g : T ⟶ cocartesianArrows q H} (h₁ : f ≫ base q H = g ≫ base q H)
    (h₂ : f ▷ _ ≫ arrow q H = g ▷ _ ≫ arrow q H) : f = g := by
  refine (cancel_mono (arrowsInclusion q H)).1 (arrows_hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc]
    exact h₁
  · rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
    exact h₂

private theorem exists_comp_arrowsInclusion (f : T ⟶ arrows q H)
    (hf : ∀ v : T _⦋0⦌, IsCocartesianEdge q
      (lift (SSet.const v) (𝟙 _) ≫ f ▷ _ ≫ universalArrow q H)) :
    ∃ g : T ⟶ cocartesianArrows q H, g ≫ arrowsInclusion q H = f := by
  have h := HigherToposTheory.range_le_fullSubcategory_of_vertices (cocartesianProperty q H) f
    fun v ↦ by
      have := hf v
      rw [lift_whiskerRight_assoc, SSet.const_comp] at this
      exact this
  exact ⟨Subcomplex.lift f h, Subcomplex.lift_ι _ _⟩

/-- A homotopy over `H` with coCartesian edges is given by a map to the simplicial set of
coCartesian arrows. -/
theorem exists_lift (t : T ⟶ O) (h : T ⊗ (Δ[1] : SSet.{u}) ⟶ X) (hh : h ≫ q = t ▷ _ ≫ H)
    (hc : ∀ v : T _⦋0⦌, IsCocartesianEdge q (lift (SSet.const v) (𝟙 _) ≫ h)) :
    ∃ f : T ⟶ cocartesianArrows q H, f ≫ base q H = t ∧ f ▷ _ ≫ arrow q H = h := by
  obtain ⟨f, rfl, rfl⟩ := exists_arrows_lift t h hh
  obtain ⟨g, rfl⟩ := exists_comp_arrowsInclusion f hc
  exact ⟨g, (Category.assoc _ _ _).symm, by rw [arrow, comp_whiskerRight, Category.assoc]⟩

variable (q H)

/-- The map that sends an arrow to its source. -/
noncomputable def source : cocartesianArrows q H ⟶ pullback q (ι₀ ≫ H) :=
  pullback.lift (ι₀ ≫ arrow q H) (base q H) (by
    rw [Category.assoc, arrow_comp, ← Category.assoc, ← Category.assoc, ι₀_comp])

/-- The source of an arrow as an object of `X`. -/
@[reassoc]
theorem source_fst : source q H ≫ pullback.fst _ _ = ι₀ ≫ arrow q H := pullback.lift_fst _ _ _

/-- The source of an arrow has the same parameter. -/
@[reassoc]
theorem source_snd : source q H ≫ pullback.snd _ _ = base q H := pullback.lift_snd _ _ _

/-- The map that sends an arrow to its target. -/
noncomputable def target : cocartesianArrows q H ⟶ pullback q (ι₁ ≫ H) :=
  pullback.lift (ι₁ ≫ arrow q H) (base q H) (by
    rw [Category.assoc, arrow_comp, ← Category.assoc, ← Category.assoc, ι₁_comp])

/-- The target of an arrow as an object of `X`. -/
@[reassoc]
theorem target_fst : target q H ≫ pullback.fst _ _ = ι₁ ≫ arrow q H := pullback.lift_fst _ _ _

/-- The target of an arrow has the same parameter. -/
@[reassoc]
theorem target_snd : target q H ≫ pullback.snd _ _ = base q H := pullback.lift_snd _ _ _

variable {q H}

/-- In a coCartesian fibration, a coCartesian arrow is determined by its source up to a contractible
choice. -/
theorem trivialKanFibrations_source (hq : IsCocartesianFibration q) :
    HigherToposTheory.trivialKanFibrations (source q H) := by
  obtain ⟨_, hq⟩ := (HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq
  rw [HigherToposTheory.trivialKanFibrations_iff]
  refine fun n ↦ ⟨fun {u σ} sq ↦ ?_⟩
  let t : (Δ[n] : SSet.{u}) ⟶ O := σ ≫ pullback.snd _ _
  have hu : u ≫ base q H = (boundary n).ι ≫ t := by
    rw [← source_snd, ← Category.assoc, sq.w, Category.assoc]
  obtain ⟨h, h₀, hA, hb, hc⟩ := Fibrations.exists_cocartesian_homotopy (p := q) (boundary n)
    (σ ≫ pullback.fst _ _) (u ▷ _ ≫ arrow q H) (t ▷ _ ≫ H)
    (by rw [← Category.assoc, ← sq.w, Category.assoc, source_fst, ← Category.assoc,
      ← Category.assoc, ι₀_comp])
    (by rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, ι₀_comp])
    (by rw [Category.assoc, arrow_comp, ← comp_whiskerRight_assoc, hu, comp_whiskerRight_assoc])
    (fun v ↦ by
      rw [lift_whiskerRight_assoc, SSet.const_comp]
      exact isCocartesianEdge_arrow q H _)
    fun v _ ↦ by
      obtain ⟨e, h₁, h₂, h₃⟩ := hq (lift (SSet.const v) (𝟙 _) ≫ t ▷ _ ≫ H)
        (SSet.yonedaEquiv.symm ((σ ≫ pullback.fst _ _).app _ v)) (by
          have h₀ : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const v) (𝟙 _) =
              (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ≫ ι₀ := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, lift_fst, Category.assoc, ι₀_fst, SSet.comp_const,
                Category.comp_id]
            · rw [Category.assoc, lift_snd, Category.assoc, ι₀_snd, SSet.comp_const,
                Category.comp_id, stdSimplex.δ_one_eq_const]
          rw [reassoc_of% h₀, ← Category.assoc ι₀, ι₀_comp, SSet.yonedaEquiv_symm_zero,
            ← SSet.const_comp]
          simp only [Category.assoc, pullback.condition, t])
      refine ⟨e, ?_, h₂, h₃⟩
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_symm_zero] at h₁
      simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h₁
  obtain ⟨f, hf, hf'⟩ := exists_lift t h hb hc
  refine ⟨⟨f, hom_ext ?_ ?_, pullback.hom_ext ?_ ?_⟩⟩
  · rw [Category.assoc, hf, hu]
  · rw [comp_whiskerRight, Category.assoc, hf', hA]
  · rw [Category.assoc, source_fst, ← Category.assoc, ← ι₀_comp, Category.assoc, hf', h₀]
  · rw [Category.assoc, source_snd, hf]

section Quasicategory

variable [S.Quasicategory]

omit [S.Quasicategory] in
private theorem whiskerLeft_δ_zero (K : SSet.{u}) :
    K ◁ stdSimplex.δ (0 : Fin 2) = fst K Δ[0] ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]

omit [S.Quasicategory] in
private theorem exists_arrows_extension (hq : categoricalFibrations q) {A K : SSet.{u}} (i : A ⟶ K)
    (hi : categoricalAnodyneExtensions i) (a : A ⟶ arrows q H) (t : K ⟶ pullback q (ι₁ ≫ H))
    (h₁ : ι₁ ≫ a ▷ _ ≫ universalArrow q H = i ≫ t ≫ pullback.fst _ _)
    (h₂ : a ≫ arrowsBase q H = i ≫ t ≫ pullback.snd _ _) :
    ∃ f : K ⟶ arrows q H, i ≫ f = a ∧ ι₁ ≫ f ▷ _ ≫ universalArrow q H = t ≫ pullback.fst _ _ ∧
      f ≫ arrowsBase q H = t ≫ pullback.snd _ _ := by
  let j : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ 0
  have hβ : (fst K (Δ[0] : SSet.{u}) ≫ t ≫ pullback.fst _ _) ≫ q =
      K ◁ j ≫ (t ≫ pullback.snd _ _) ▷ _ ≫ H := by
    have e := ι₁_comp (t ≫ pullback.snd _ (ι₁ ≫ H))
    rw [whiskerLeft_δ_zero, Category.assoc, Category.assoc, Category.assoc, pullback.condition,
      reassoc_of% e]
  have hπ : categoricalFibrations (boundaryFamilyComparison j q).π :=
    categoricalFibrations_boundaryFamilyComparison j q hq
  have hu : (a ▷ _ ≫ universalArrow q H) ≫ q = i ▷ _ ≫ (t ≫ pullback.snd _ _) ▷ _ ≫ H := by
    rw [Category.assoc, universalArrow_comp, ← comp_whiskerRight_assoc, h₂,
      ← comp_whiskerRight_assoc]
  have sq : CommSq (transpose (a ▷ _ ≫ universalArrow q H)) i (boundaryFamilyComparison j q).π
      (familyBase j q _ _ hβ) := ⟨by
    rw [comp_familyBase]
    refine (transpose_comp_boundaryFamilyComparison_iff _).2 ⟨?_, hu⟩
    rw [whiskerLeft_δ_zero, Category.assoc, h₁, whiskerRight_fst_assoc]⟩
  obtain ⟨l⟩ := ((hπ i hi).sq_hasLift sq).exists_lift
  obtain ⟨F, hF⟩ := transpose_bijective.2 l.l
  have hF' := l.fac_right
  rw [← hF] at hF'
  obtain ⟨hF₁, hF₂⟩ := (transpose_comp_boundaryFamilyComparison_iff hβ).1 hF'
  have hiF : i ▷ _ ≫ F = a ▷ _ ≫ universalArrow q H := transpose_bijective.1 (by
    exact (comp_transpose _ _).symm.trans ((congrArg (i ≫ ·) hF).trans l.fac_left))
  obtain ⟨f, hf, hf'⟩ := exists_arrows_lift _ F hF₂
  refine ⟨f, arrows_hom_ext ?_ ?_, ?_, hf⟩
  · rw [Category.assoc, hf, h₂]
  · rw [comp_whiskerRight, Category.assoc, hf', hiF]
  · rw [whiskerLeft_δ_zero, Category.assoc] at hF₁
    rw [hf']
    have : lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ fst K (Δ[0] : SSet.{u}) = 𝟙 K :=
      lift_fst _ _
    simpa only [reassoc_of% this] using
      congrArg (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ ·) hF₁

variable [O.Quasicategory]

omit [S.Quasicategory] [O.Quasicategory] in
private theorem innerFibration_arrowsBase [InnerFibration q] : InnerFibration (arrowsBase q H) :=
  (innerFibration_iff _).2 (innerFibrations.of_isPullback (.of_hasPullback _ _)
    (mem_innerFibrations ((ihom (Δ[1] : SSet.{u})).map q)))

private instance [InnerFibration q] :
    (cocartesianProperty q H).IsClosedUnderIsomorphisms where
  of_iso {x y} i hx := by
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    have := innerFibration_arrowsBase (H := H) (q := q)
    have : (arrows q H).Quasicategory := quasicategory_of_innerFibration (arrowsBase q H)
    obtain ⟨k, hk⟩ : ∃ k : Edge x y, HomotopyCategory.homMk k = i.hom :=
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom i.hom
    exact isCocartesianEdge_cylinder_of_invStruct _ k
      ((HigherToposTheory.isIso_homMk_iff_nonempty_invStruct k).1 (hk ▸ inferInstance)) hx

/-- The target of a coCartesian arrow defines a categorical fibration. -/
theorem categoricalFibrations_target (hq : IsCocartesianFibration q) :
    categoricalFibrations (target q H) := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have := innerFibration_arrowsBase (H := H) (q := q)
  have : (arrows q H).Quasicategory := quasicategory_of_innerFibration (arrowsBase q H)
  have hι : categoricalFibrations (arrowsInclusion q H) :=
    (categoricalFibrations_iff_quasicategoryIsofibrations _).2
      (HigherToposTheory.quasicategoryIsofibrations_fullSubcategory_ι _)
  let τ : arrows q H ⟶ pullback q (ι₁ ≫ H) :=
    pullback.lift (ι₁ ≫ universalArrow q H) (arrowsBase q H) (by
      rw [Category.assoc, universalArrow_comp, ← Category.assoc, ← Category.assoc, ι₁_comp])
  have hτ : categoricalFibrations τ := fun A K i hi ↦ ⟨fun {a t} sq ↦ by
    have h₁ : ι₁ ≫ a ▷ _ ≫ universalArrow q H = i ≫ t ≫ pullback.fst _ _ := by
      rw [← Category.assoc i, ← sq.w, Category.assoc, pullback.lift_fst, ← Category.assoc,
        ι₁_comp, Category.assoc]
    have h₂ : a ≫ arrowsBase q H = i ≫ t ≫ pullback.snd _ _ := by
      rw [← Category.assoc i, ← sq.w, Category.assoc, pullback.lift_snd]
    obtain ⟨f, hf, hf₁, hf₂⟩ := exists_arrows_extension
      ((HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations q).1
        hq.isCategoricalFibration) i hi a t h₁ h₂
    refine ⟨⟨f, hf, pullback.hom_ext ?_ ?_⟩⟩
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ← ι₁_comp, Category.assoc, hf₁]
    · rw [Category.assoc, pullback.lift_snd, hf₂]⟩
  have e : target q H = arrowsInclusion q H ≫ τ := pullback.hom_ext
    (by rw [target_fst, Category.assoc, pullback.lift_fst, arrow, ← Category.assoc, ι₁_comp,
      Category.assoc])
    (by rw [target_snd, Category.assoc, pullback.lift_snd, base])
  rw [e]
  exact categoricalFibrations.comp_mem _ _ hι hτ

omit [S.Quasicategory] [O.Quasicategory] in
private theorem isCocartesianFibration_pullback_snd (hq : IsCocartesianFibration q)
    (t : T ⟶ S) : IsCocartesianFibration (pullback.snd q t) :=
  (HigherToposTheory.isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback (.of_hasPullback q t)
      ((HigherToposTheory.isCocartesianFibration_iff_shared q).1 hq))

omit [S.Quasicategory] [O.Quasicategory] in
private theorem base_facts (hq : IsCocartesianFibration q) :
    categoricalFibrations (pullback.snd q (ι₀ ≫ H)) ∧
      categoricalFibrations (source q H ≫ pullback.snd q (ι₀ ≫ H)) ∧
        categoricalEquivalences (source q H) := by
  have h := (HigherToposTheory.SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
    (isCocartesianFibration_pullback_snd hq (ι₀ ≫ H)).isCategoricalFibration
  have h' := trivialKanFibrations_source (H := H) hq
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms,
    ← categoricalFibrations_inf_categoricalEquivalences] at h'
  exact ⟨h, categoricalFibrations.comp_mem _ _ h'.1 h, h'.2⟩

omit [S.Quasicategory] [O.Quasicategory] in
/-- The coCartesian arrows of a coCartesian fibration form a coCartesian fibration over `O`. -/
theorem isCocartesianFibration_base (hq : IsCocartesianFibration q) :
    IsCocartesianFibration (base q H) := by
  obtain ⟨h₁, h₂, h₃⟩ := base_facts (H := H) hq
  rw [← source_snd]
  exact (isCocartesianFibration_iff_of_equivalence_over
    _ _ h₁ h₂ h₃).2 (isCocartesianFibration_pullback_snd hq _)

omit [S.Quasicategory] [O.Quasicategory] in
/-- An edge of the simplicial set of coCartesian arrows is coCartesian over `O` if and only if its
source is a coCartesian edge of `X`. -/
theorem isCocartesianEdge_base_iff (hq : IsCocartesianFibration q)
    (e : (Δ[1] : SSet.{u}) ⟶ cocartesianArrows q H) :
    IsCocartesianEdge (base q H) e ↔ IsCocartesianEdge q (e ≫ ι₀ ≫ arrow q H) := by
  obtain ⟨h₁, h₂, h₃⟩ := base_facts (H := H) hq
  rw [← source_snd, isCocartesianEdge_iff_of_equivalence_over
    _ _ h₁ h₂ h₃, isCocartesianEdge_iff_of_isPullback hq
      (.of_hasPullback q _), Category.assoc, source_fst]

omit [O.Quasicategory] in
/-- If the source of an edge of the simplicial set of coCartesian arrows is a coCartesian edge, then
so is its target. -/
theorem isCocartesianEdge_ι₁_arrow [InnerFibration q]
    (e : (Δ[1] : SSet.{u}) ⟶ cocartesianArrows q H) (h : IsCocartesianEdge q (e ≫ ι₀ ≫ arrow q H)) :
    IsCocartesianEdge q (e ≫ ι₁ ≫ arrow q H) := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  let K : SSet.Homotopy (ι₀ ≫ arrow q H) (ι₁ ≫ arrow q H) :=
    ⟨arrow q H, rfl, rfl, ((SSet.Subcomplex.isInitialBot).isInitialObj
      (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _⟩
  obtain ⟨x, y, d, rfl⟩ : ∃ (x y : (cocartesianArrows q H) _⦋0⦌) (d : Edge x y),
      e = SSet.yonedaEquiv.symm d.edge :=
    ⟨_, _, _, (HigherAlgebra.Quasicategories.exists_edge_eq e).choose_spec.symm⟩
  have hK (v) : IsCocartesianEdge q (SSet.yonedaEquiv.symm (homEdge K v).edge) := by
    rw [homEdge_yoneda]
    exact isCocartesianEdge_arrow q H v
  rw [SSet.yonedaEquiv_symm_comp] at h ⊢
  obtain ⟨g, ⟨τ⟩⟩ := exists_compStruct (d.map (ι₀ ≫ arrow q H)) (homEdge K y)
  have hg := homMk_comp_homMk τ
  rw [homEdge_naturality K d] at hg
  obtain ⟨σ⟩ := nonempty_compStruct_iff.2 hg
  exact (isCocartesianEdge_iff_of_compStruct σ (hK x)).2
    ((isCocartesianEdge_iff_of_compStruct τ h).1 (hK y))

omit [O.Quasicategory] in
/-- The target map preserves coCartesian edges over `O`. -/
theorem isCocartesianEdge_comp_target (hq : IsCocartesianFibration q)
    (e : (Δ[1] : SSet.{u}) ⟶ cocartesianArrows q H) (h : IsCocartesianEdge (base q H) e) :
    IsCocartesianEdge (pullback.snd q (ι₁ ≫ H)) (e ≫ target q H) := by
  have : InnerFibration q :=
    ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  rw [isCocartesianEdge_iff_of_isPullback hq
    (.of_hasPullback q _), Category.assoc, target_fst]
  exact isCocartesianEdge_ι₁_arrow e ((isCocartesianEdge_base_iff hq e).1 h)

end Quasicategory

end cocartesianArrows

end HigherAlgebra.Quasicategory
