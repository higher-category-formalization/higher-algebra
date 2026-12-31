module

public import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import LeanFormalizations.Quasicategories.LeftRightFibrations
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.RelativeRightKanExtension
-- `coLinkEvaluation` is not exposed. The proof of `coLinkEvaluation_eq` unfolds it.
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalentVertices
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian

/-!
# Right Kan extensions computed by discrete limits

A right Kan extension along the inclusion of a full subcategory is a limit over a comma object at
every other object. Suppose that a discrete family of arrows is left anodyne in this comma object.
Then the limit is a product, and the value of the Kan extension at the object is the product of the
values at the targets of the arrows.

We work relative to a categorical fibration, and we suppose that the limit cones are the cones with
cocartesian edges. In this situation a map is a relative right Kan extension if and only if it sends
the arrows of the families to cocartesian edges
(`ComputesRightKanExtensions.isPointwiseRelativeRightKanExtension_iff`). So the restriction to the
full subcategory is a trivial Kan fibration on the space of these maps
(`ComputesRightKanExtensions.exists_trivialKanFibrations`).

The first part of the file has the two facts on cones that we need: relative limits do not change
under left anodyne maps of diagrams, and cones extend along such maps. The second part describes the
maps to the comma object by cones.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge fullSubcategory
  isCofinal_of_isRightAnodyne isRightAnodyne_iff_rightAnodyneExtensions oppositeLimitConeDiagram
  overMappingSpace quasicategory_op simplicialJoinBifunctor simplicialLeftCone
  simplicialLeftConeDiagram simplicialLeftConeFunctor simplicialLeftConeOpIso
  simplicialLeftConePoint simplicialRightConeFunctor simplicialUndercategoryHomEquiv
  simplicialUndercategoryProjection trivialKanFibrations
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint
  innerAnodyneExtensions_of_isPushout_join_of_leftAnodyne innerFibrations_iff_op_innerFibrations
  isIso_simplicialJoinInr_initial leftAnodyneExtensions
  leftAnodyneExtensions_iff_op_rightAnodyneExtensions simplicialJoinInr simplicialJoinInr_naturality
  simplicialJoinOpIso_naturality)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {A B D E S X Y Z : SSet.{u}}

private theorem innerFibration_of_categoricalFibrations [Y.Quasicategory] {p : X ⟶ Y}
    (hp : categoricalFibrations p) : InnerFibration p :=
  ((quasicategoryIsofibrations_iff p).1
    (categoricalFibrations_le_quasicategoryIsofibrations p hp)).1

/-! ### Cones and left anodyne maps -/

/-- The opposite of the cone obtained by restriction along `j`. -/
private theorem oppositeLimitConeDiagram_map_comp (j : A ⟶ B) (c : simplicialLeftCone B ⟶ X) :
    oppositeLimitConeDiagram (simplicialLeftConeFunctor.map j ≫ c) =
      simplicialRightConeFunctor.map (opFunctor.map j) ≫
        oppositeLimitConeDiagram c := by
  have h : opFunctor.map (simplicialLeftConeFunctor.map j) ≫ (simplicialLeftConeOpIso B).hom =
      (simplicialLeftConeOpIso A).hom ≫
        simplicialRightConeFunctor.map (opFunctor.map j) := by
    have h₁ := simplicialJoinOpIso_naturality (𝟙 (Δ[0] : SSet.{u})) j
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) ?_
    refine (Functor.map_comp simplicialJoinBifunctor _ _).symm.trans
      (Eq.trans ?_ (Functor.map_comp simplicialJoinBifunctor _ _))
    congr 1
  rw [oppositeLimitConeDiagram, oppositeLimitConeDiagram, Functor.map_comp, Iso.inv_comp_eq,
    ← reassoc_of% h, Iso.hom_inv_id_assoc]

/-- Relative limits can be tested after restriction along a left anodyne map of diagrams. -/
theorem isRelativeLimitDiagram_iff_of_leftAnodyneExtensions [X.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] {j : A ⟶ B} (hj : leftAnodyneExtensions j)
    (c : simplicialLeftCone B ⟶ X) :
    IsRelativeLimitDiagram p c ↔
      IsRelativeLimitDiagram p (simplicialLeftConeFunctor.map j ≫ c) := by
  have : X.op.Quasicategory := quasicategory_op
  have : Y.op.Quasicategory := quasicategory_op
  have : InnerFibration (opFunctor.map p) := (innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations p).1
      (mem_innerFibrations p))
  have hj' : HigherToposTheory.IsCofinal (opFunctor.map j) :=
    isCofinal_of_isRightAnodyne
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2
        ((leftAnodyneExtensions_iff_op_rightAnodyneExtensions
          j).1 hj))
  refine (isRelativeColimitDiagram_iff_relativeColimits _ _).trans
    ((trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
      (opFunctor.map p) hj' (oppositeLimitConeDiagram c)).trans
        (Iff.trans ?_ (isRelativeColimitDiagram_iff_relativeColimits _ _).symm))
  exact iff_of_eq (congrArg (HigherToposTheory.IsRelativeColimitDiagram (opFunctor.map p))
    (oppositeLimitConeDiagram_map_comp j c).symm)

/-- Let `j : A ⟶ B` be left anodyne. A cone on `A` and a map on `B` that agree on `A` extend to a
cone on `B`, and this is compatible with inner fibrations. -/
theorem exists_leftCone_extension (p : X ⟶ Y) [InnerFibration p] {j : A ⟶ B}
    (hj : leftAnodyneExtensions j) (a : simplicialLeftCone A ⟶ X) (f : B ⟶ X)
    (b : simplicialLeftCone B ⟶ Y) (h₁ : simplicialLeftConeDiagram.app A ≫ a = j ≫ f)
    (h₂ : a ≫ p = simplicialLeftConeFunctor.map j ≫ b)
    (h₃ : f ≫ p = simplicialLeftConeDiagram.app B ≫ b) :
    ∃ c : simplicialLeftCone B ⟶ X, simplicialLeftConeFunctor.map j ≫ c = a ∧
      simplicialLeftConeDiagram.app B ≫ c = f ∧ c ≫ p = b := by
  let k : (⊥_ SSet.{u}) ⟶ (Δ[0] : SSet.{u}) := initial.to _
  have : Mono k := inferInstanceAs (Mono (initial.to _))
  have (K : SSet.{u}) : IsIso (simplicialJoinInr (⊥_ SSet.{u}) K) :=
    isIso_simplicialJoinInr_initial K
  let e (K : SSet.{u}) := asIso (simplicialJoinInr (⊥_ SSet.{u}) K)
  have he (K : SSet.{u}) : (e K).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 K) =
        simplicialLeftConeDiagram.app K :=
    (simplicialJoinInr_naturality k (𝟙 K)).trans
      (Category.id_comp _)
  let i := simplicialLeftConeDiagram.app A
  have po : IsPushout
      (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 A))
      (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (⊥_ SSet.{u}) ×ₘ j))
      (pushout.inl i j) ((e B).inv ≫ pushout.inr i j) := by
    refine (IsPushout.of_hasPushout i j).of_iso (e A) (Iso.refl _) (e B)
      (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (he A).symm
    · exact (simplicialJoinInr_naturality _ j).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc (e B) _).symm
  let v := pushout.desc (simplicialLeftConeFunctor.map j) (simplicialLeftConeDiagram.app B)
    (simplicialLeftConeDiagram.naturality j).symm
  have hv := innerAnodyneExtensions_of_isPushout_join_of_leftAnodyne
    j hj k po (v := v) (pushout.inl_desc _ _ _) (by
      refine (Category.assoc _ _ _).trans ((congrArg ((e B).inv ≫ ·)
        ((pushout.inr_desc _ _ _).trans (he B).symm)).trans ?_)
      exact Iso.inv_hom_id_assoc _ _)
  have sq : CommSq (pushout.desc a f h₁) v p b := ⟨by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc, h₂]
    · rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, h₃]⟩
  have : sq.HasLift := (hv p (mem_innerFibrations p)).sq_hasLift sq
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← pushout.inl_desc (simplicialLeftConeFunctor.map j) (simplicialLeftConeDiagram.app B)
      (simplicialLeftConeDiagram.naturality j).symm, Category.assoc, sq.fac_left,
      pushout.inl_desc]
  · rw [← pushout.inr_desc (simplicialLeftConeFunctor.map j) (simplicialLeftConeDiagram.app B)
      (simplicialLeftConeDiagram.naturality j).symm, Category.assoc, sq.fac_left,
      pushout.inr_desc]

/-! ### Maps to a comma object -/

section Comma

variable (T : ObjectProperty B.HomotopyCategory) (x : B _⦋0⦌)

/-- The comma object of the arrows from `x` to objects with the property `T` has a canonical cone to
`B` with cone point `x`. -/
@[expose] noncomputable def rightCommaCone : simplicialLeftCone (rightCommaLink T x) ⟶ B :=
  coLinkEvaluation (fullSubcategory B T).ι (SSet.yonedaEquiv.symm x)

/-- The target of an arrow from `x` to an object with the property `T`. -/
@[expose] noncomputable def rightCommaTarget :
    rightCommaLink T x ⟶ (fullSubcategory B T : SSet.{u}) :=
  coLinkProjection (fullSubcategory B T).ι (SSet.yonedaEquiv.symm x)

/-- The cone point of the canonical cone is `x`. -/
@[reassoc]
theorem point_rightCommaCone :
    simplicialLeftConePoint.app _ ≫ rightCommaCone T x = SSet.const x :=
  (coLinkEvaluation_inl _ _).trans (SSet.yonedaEquiv_symm_zero x)

/-- The diagram of the canonical cone consists of the targets of the arrows. -/
@[reassoc]
theorem diagram_rightCommaCone : simplicialLeftConeDiagram.app _ ≫ rightCommaCone T x =
    rightCommaTarget T x ≫ (fullSubcategory B T).ι :=
  coLinkEvaluation_inr _ _

variable {T x}

/-- The cone point of a cone that comes from a map to the comma object is `x`. -/
theorem point_comp_map_rightCommaCone (f : Y ⟶ rightCommaLink T x) :
    simplicialLeftConePoint.app Y ≫ simplicialLeftConeFunctor.map f ≫ rightCommaCone T x =
      SSet.const x :=
  (simplicialLeftConePoint.naturality_assoc f _).symm.trans
    ((Category.id_comp _).trans (point_rightCommaCone T x))

private theorem homEquiv_val {p : (Δ[0] : SSet.{u}) ⟶ Z} (f : X ⟶ Y)
    (y : Y ⟶ HigherToposTheory.simplicialUndercategory p) :
    (simplicialUndercategoryHomEquiv p X (f ≫ y)).val =
      simplicialLeftConeFunctor.map f ≫ (simplicialUndercategoryHomEquiv p Y y).val :=
  HigherToposTheory.simplicialUndercategoryHomEquiv_naturality p f y

/-- `coLinkEvaluation` corresponds to the projection to the undercategory. -/
private theorem coLinkEvaluation_eq (i : A ⟶ B) (σ : (Δ[0] : SSet.{u}) ⟶ B) :
    coLinkEvaluation i σ = (simplicialUndercategoryHomEquiv σ _ (pullback.fst _ _)).val :=
  rfl

/-- The canonical cone corresponds to the projection from the comma object to the undercategory. -/
theorem map_comp_rightCommaCone (f : Y ⟶ rightCommaLink T x) :
    simplicialLeftConeFunctor.map f ≫ rightCommaCone T x =
      (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm x) Y (f ≫ pullback.fst _ _)).val := by
  rw [homEquiv_val, ← coLinkEvaluation_eq]
  rfl

/-- A map to the comma object is determined by the corresponding cone. -/
theorem rightCommaLink_hom_ext {s t : Y ⟶ rightCommaLink T x}
    (h : simplicialLeftConeFunctor.map s ≫ rightCommaCone T x =
      simplicialLeftConeFunctor.map t ≫ rightCommaCone T x) : s = t := by
  apply pullback.hom_ext
  · apply (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm x) Y).injective
    apply Subtype.ext
    rw [homEquiv_val, homEquiv_val, ← coLinkEvaluation_eq]
    exact h
  · rw [← cancel_mono (fullSubcategory B T).ι]
    have h' := congrArg (simplicialLeftConeDiagram.app Y ≫ ·) h
    have hn (s : Y ⟶ rightCommaLink T x) : simplicialLeftConeDiagram.app Y ≫
        simplicialLeftConeFunctor.map s ≫ rightCommaCone T x =
          (s ≫ rightCommaTarget T x) ≫ (fullSubcategory B T).ι := by
      rw [← simplicialLeftConeDiagram.naturality_assoc, diagram_rightCommaCone, Category.assoc]
      rfl
    exact (hn s).symm.trans (h'.trans (hn t))

/-- A cone with cone point `x` over a diagram of objects with the property `T` comes from a map to
the comma object. -/
theorem exists_map_comp_rightCommaCone (f : simplicialLeftCone Y ⟶ B)
    (g : Y ⟶ (fullSubcategory B T : SSet.{u}))
    (h₁ : simplicialLeftConePoint.app Y ≫ f = SSet.const x)
    (h₂ : simplicialLeftConeDiagram.app Y ≫ f = g ≫ (fullSubcategory B T).ι) :
    ∃ s : Y ⟶ rightCommaLink T x,
      simplicialLeftConeFunctor.map s ≫ rightCommaCone T x = f ∧ s ≫ rightCommaTarget T x = g := by
  let E := simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm x) Y
  let y := E.symm ⟨f, h₁.trans (SSet.yonedaEquiv_symm_zero x).symm⟩
  have hy : (E y).val = f := by rw [Equiv.apply_symm_apply]
  have w : y ≫ simplicialUndercategoryProjection _ = g ≫ (fullSubcategory B T).ι := by
    rw [← h₂, HigherToposTheory.simplicialUndercategoryProjection_homEquiv]
    exact congrArg (simplicialLeftConeDiagram.app Y ≫ ·) hy
  refine ⟨pullback.lift y g w, ?_, pullback.lift_snd _ _ _⟩
  rw [rightCommaCone, coLinkEvaluation_eq]
  refine (homEquiv_val _ _).symm.trans ?_
  rw [pullback.lift_fst]
  exact hy

end Comma

/-! ### Discrete families of arrows -/

section Discrete

variable {I : Type u}

private theorem discreteNerve_hom_ext {f g : nerve (Discrete I) ⟶ X}
    (h : ∀ i, discreteVertex i ≫ f = discreteVertex i ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (nonempty_isColimit_discreteVertex I).some _ _ h

@[reassoc]
private theorem δ_one_leg_comp (i : I) (c : simplicialLeftCone (nerve (Discrete I)) ⟶ X) :
    stdSimplex.δ 1 ≫ discreteConeLeg i ≫ c = simplicialLeftConePoint.app _ ≫ c :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (δ_one_discreteConeLeg i))

@[reassoc]
private theorem δ_zero_leg_comp (i : I) (c : simplicialLeftCone (nerve (Discrete I)) ⟶ X) :
    stdSimplex.δ 0 ≫ discreteConeLeg i ≫ c =
      discreteVertex i ≫ simplicialLeftConeDiagram.app _ ≫ c :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) (δ_zero_discreteConeLeg i)).trans
    (Category.assoc _ _ _))

private theorem exists_eq_const (f : (Δ[0] : SSet.{u}) ⟶ X) : ∃ x, f = SSet.const x :=
  ⟨SSet.yonedaEquiv f, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩

/-- Cones over a discrete diagram agree if the cone points and the edges agree. -/
private theorem discreteCone_hom_ext {c c' : simplicialLeftCone (nerve (Discrete I)) ⟶ X}
    (h : simplicialLeftConePoint.app _ ≫ c = simplicialLeftConePoint.app _ ≫ c')
    (h' : ∀ i, discreteConeLeg i ≫ c = discreteConeLeg i ≫ c') : c = c' := by
  obtain ⟨x, hx⟩ := exists_eq_const (simplicialLeftConePoint.app (nerve (Discrete I)) ≫ c')
  refine (existsUnique_discreteCone x (fun i ↦ discreteConeLeg i ≫ c') fun i ↦ ?_).unique
    ⟨h.trans hx, h'⟩ ⟨hx, fun _ ↦ rfl⟩
  rw [δ_one_leg_comp, hx]

end Discrete

/-- The arrows `e i` from `x` to objects with the property `T` are the images of the vertices under
a left anodyne map from a discrete simplicial set to the comma object. So a limit over the comma
object is the product of the targets of these arrows. -/
@[expose] def IsLeftAnodyneFamily (T : ObjectProperty B.HomotopyCategory) (x : B _⦋0⦌) {I : Type u}
    (e : I → ((Δ[1] : SSet.{u}) ⟶ B)) : Prop :=
  ∃ j : nerve (Discrete I) ⟶ rightCommaLink T x, leftAnodyneExtensions j ∧
    ∀ i, discreteConeLeg i ≫ simplicialLeftConeFunctor.map j ≫ rightCommaCone T x = e i

/-- For every object `x` without the property `T` let `e x` be a left anodyne family of arrows from
`x` to objects with the property `T`. We say that these families compute right Kan extensions
relative to `p : D ⟶ E` over `G : B ⟶ E`, with edges cocartesian relative to `q : D ⟶ S`, if every
family of targets in `D` is the family of targets of a cone with `q`-cocartesian edges over `e x`,
and if every such cone is a limit relative to `p`. -/
structure ComputesRightKanExtensions (T : ObjectProperty B.HomotopyCategory) (p : D ⟶ E)
    (G : B ⟶ E) (q : D ⟶ S) {I : OutsideVertex T → Type u}
    (e : ∀ x, I x → ((Δ[1] : SSet.{u}) ⟶ B)) : Prop where
  isLeftAnodyneFamily (x : OutsideVertex T) : IsLeftAnodyneFamily T x.val (e x)
  isRelativeLimitDiagram (x : OutsideVertex T)
    (c : simplicialLeftCone (nerve (Discrete (I x))) ⟶ D)
    (hx : (simplicialLeftConePoint.app _ ≫ c) ≫ p = SSet.const (G.app (op ⦋0⦌) x.val))
    (hc : ∀ i, (discreteConeLeg i ≫ c) ≫ p = e x i ≫ G)
    (hq : ∀ i, IsCocartesianEdge q (discreteConeLeg i ≫ c)) : IsRelativeLimitDiagram p c
  exists_edges (x : OutsideVertex T) (z : I x → D _⦋0⦌)
    (hz : ∀ i, SSet.const (z i) ≫ p = stdSimplex.δ 0 ≫ e x i ≫ G) :
    ∃ (w : D _⦋0⦌) (f : I x → ((Δ[1] : SSet.{u}) ⟶ D)),
      p.app (op ⦋0⦌) w = G.app (op ⦋0⦌) x.val ∧ ∀ i, stdSimplex.δ 1 ≫ f i = SSet.const w ∧
        stdSimplex.δ 0 ≫ f i = SSet.const (z i) ∧ f i ≫ p = e x i ≫ G ∧ IsCocartesianEdge q (f i)

/-- The targets of the arrows in a left anodyne family. -/
private theorem δ_zero_leg_comp_map_rightCommaCone {T : ObjectProperty B.HomotopyCategory}
    {x : B _⦋0⦌} {I : Type u} (j : nerve (Discrete I) ⟶ rightCommaLink T x) (i : I) :
    stdSimplex.δ 0 ≫ discreteConeLeg i ≫ simplicialLeftConeFunctor.map j ≫ rightCommaCone T x =
      discreteVertex i ≫ j ≫ rightCommaTarget T x ≫ (fullSubcategory B T).ι :=
  (δ_zero_leg_comp i _).trans (congrArg (discreteVertex i ≫ ·)
    ((simplicialLeftConeDiagram.naturality_assoc j _).symm.trans
      (congrArg (j ≫ ·) (diagram_rightCommaCone T x))))

namespace ComputesRightKanExtensions

variable {T : ObjectProperty B.HomotopyCategory} {p : D ⟶ E} {G : B ⟶ E} {q : D ⟶ S}
  {I : OutsideVertex T → Type u} {e : ∀ x, I x → ((Δ[1] : SSet.{u}) ⟶ B)}

/-- At an object outside `T` there is a relative comma limit with cocartesian edges. -/
private theorem exists_isRelativeCommaLimit [D.Quasicategory] [E.Quasicategory] [InnerFibration p]
    (h : ComputesRightKanExtensions T p G q e) {F₀ : (fullSubcategory B T : SSet.{u}) ⟶ D}
    (hF₀ : F₀ ≫ p = (fullSubcategory B T).ι ≫ G) (x : OutsideVertex T) :
    ∃ c : simplicialLeftCone (rightCommaLink T x.val) ⟶ D, IsRelativeCommaLimit T F₀ p G c ∧
      ∀ F : B ⟶ D, rightCommaCone T x.val ≫ F = c → ∀ i, IsCocartesianEdge q (e x i ≫ F) := by
  obtain ⟨j, hj, hl⟩ := h.isLeftAnodyneFamily x
  let t := j ≫ rightCommaTarget T x.val ≫ F₀
  choose z hz using fun i ↦ exists_eq_const (discreteVertex i ≫ t)
  have ht (i) : discreteVertex i ≫ t ≫ p = stdSimplex.δ 0 ≫ e x i ≫ G := by
    rw [← hl i, ← Category.assoc (stdSimplex.δ 0), δ_zero_leg_comp_map_rightCommaCone]
    simp only [t, Category.assoc, hF₀]
  obtain ⟨w, f, hw, hf⟩ := h.exists_edges x z fun i ↦ by rw [← hz, Category.assoc, ht]
  obtain ⟨c, ⟨hc₀, hc⟩, -⟩ := existsUnique_discreteCone w f fun i ↦ (hf i).1
  have hcp : c ≫ p = simplicialLeftConeFunctor.map j ≫ rightCommaCone T x.val ≫ G := by
    refine discreteCone_hom_ext ?_ fun i ↦ ?_
    · rw [reassoc_of% hc₀, SSet.const_comp, hw, ← SSet.const_comp,
        ← point_comp_map_rightCommaCone j, Category.assoc, Category.assoc]
    · rw [reassoc_of% (hc i), (hf i).2.2.1, ← hl i, Category.assoc, Category.assoc]
  have hlim : IsRelativeLimitDiagram p c := h.isRelativeLimitDiagram x c
    (by rw [hc₀, SSet.const_comp, hw]) (fun i ↦ by rw [hc, (hf i).2.2.1]) fun i ↦ by
      rw [hc]
      exact (hf i).2.2.2
  obtain ⟨c', h₁, h₂, h₃⟩ := exists_leftCone_extension p hj c (rightCommaTarget T x.val ≫ F₀)
    (rightCommaCone T x.val ≫ G) (discreteNerve_hom_ext fun i ↦
      (δ_zero_leg_comp i c).symm.trans (by rw [hc, (hf i).2.1, ← hz])) hcp (by
      rw [Category.assoc, hF₀, diagram_rightCommaCone_assoc])
  refine ⟨c', ⟨h₂, h₃, ?_⟩, fun F hF i ↦ ?_⟩
  · refine (isRelativeLimitDiagram_iff_of_leftAnodyneExtensions p hj c').2 ?_
    rwa [h₁]
  · rw [← hl i, Category.assoc, Category.assoc, hF, h₁, hc]
    exact (hf i).2.2.2

/-- All relative comma limits exist. -/
theorem hasRelativeCommaLimits [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (hp : categoricalFibrations p) (h : ComputesRightKanExtensions T p G q e)
    {F₀ : (fullSubcategory B T : SSet.{u}) ⟶ D} (hF₀ : F₀ ≫ p = (fullSubcategory B T).ι ≫ G) :
    HasRelativeCommaLimits T F₀ p G := by
  have := innerFibration_of_categoricalFibrations hp
  choose c hc _ using h.exists_isRelativeCommaLimit hF₀
  obtain ⟨F, hF, hFp, -⟩ := exists_strictExtension_of_outsideRelativeCommaLimits T F₀ p G hp hF₀
    c hc
  intro x
  by_cases hx : T (vertexAt x 0)
  · refine ⟨inducedRightCommaCone T F x, ?_, ?_,
      isRelativeLimitDiagram_inducedRightCommaCone_of_included T p F x hx⟩
    · exact (coLinkEvaluation_inr_assoc _ _ _).trans (congrArg (_ ≫ ·) hF)
    · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hFp)
  · exact ⟨_, hc ⟨x, hx⟩⟩

/-- A map with cocartesian edges is a relative right Kan extension. -/
private theorem isPointwise_of_isCocartesianEdge [B.Quasicategory] [D.Quasicategory]
    [E.Quasicategory] [InnerFibration p] (h : ComputesRightKanExtensions T p G q e) {F : B ⟶ D}
    (hF : F ≫ p = G) (hq : ∀ x i, IsCocartesianEdge q (e x i ≫ F)) :
    IsPointwiseRelativeRightKanExtension T ((fullSubcategory B T).ι ≫ F) p G F := by
  refine ⟨rfl, hF, fun x ↦ ?_⟩
  by_cases hx : T (vertexAt x 0)
  · exact isRelativeLimitDiagram_inducedRightCommaCone_of_included T p F x hx
  · obtain ⟨j, hj, hl⟩ := h.isLeftAnodyneFamily ⟨x, hx⟩
    refine (isRelativeLimitDiagram_iff_of_leftAnodyneExtensions p hj (rightCommaCone T x ≫ F)).2 ?_
    have hl' (i) : discreteConeLeg i ≫ simplicialLeftConeFunctor.map j ≫ rightCommaCone T x ≫ F =
        e ⟨x, hx⟩ i ≫ F := by
      rw [← hl i, Category.assoc, Category.assoc]
    refine h.isRelativeLimitDiagram ⟨x, hx⟩ _ ?_ (fun i ↦ ?_) fun i ↦ ?_
    · rw [reassoc_of% (point_comp_map_rightCommaCone j), Category.assoc, hF, SSet.const_comp]
    · rw [hl', Category.assoc, hF]
    · rw [hl']
      exact hq _ i

/-- The restriction from maps over `G` with the property `Q` to maps on the full subcategory. -/
private theorem exists_restriction (T : ObjectProperty B.HomotopyCategory) (p : D ⟶ E) (G : B ⟶ E)
    (Q : (B ⟶ D) → Prop) : ∃ R : (mapsOverSubcomplex G p Q : SSet.{u}) ⟶
      overMappingSpace (Over.mk ((fullSubcategory B T).ι ≫ G)) (Over.mk p),
      R ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint _) =
        mapsOverInclusion G p Q ≫ (MonoidalClosed.pre (fullSubcategory B T).ι).app D :=
  ⟨(mapsOverSubcomplex G p Q).ι ≫
    LeanFormalizations.Quasicategories.sectionSpaceRestriction (fullSubcategory B T).ι p G,
    congrArg ((mapsOverSubcomplex G p Q).ι ≫ ·) (pullback.lift_fst _ _ _)⟩

private theorem app_app_of_comp_eq {f : A ⟶ X} {g : X ⟶ Y} {f' : A ⟶ Z} {g' : Z ⟶ Y}
    (h : f ≫ g = f' ≫ g') (a : A _⦋0⦌) :
    g.app (op ⦋0⦌) (f.app (op ⦋0⦌) a) = g'.app (op ⦋0⦌) (f'.app (op ⦋0⦌) a) :=
  ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) a

/-- Two maps in the domain of the restriction that agree on the full subcategory send the same edges
to cocartesian edges. -/
private theorem isCocartesianEdge_comp_iff_of_restriction_eq [D.Quasicategory] [S.Quasicategory]
    [InnerFibration p] [InnerFibration q] {Q : (B ⟶ D) → Prop}
    {R : (mapsOverSubcomplex G p Q : SSet.{u}) ⟶
      overMappingSpace (Over.mk ((fullSubcategory B T).ι ≫ G)) (Over.mk p)}
    (hR : R ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint _) =
      mapsOverInclusion G p Q ≫ (MonoidalClosed.pre (fullSubcategory B T).ι).app D)
    (hR' : trivialKanFibrations R) {F F' : B ⟶ D} (hF : F ≫ p = G) (hF' : F' ≫ p = G) (hQ : Q F)
    (hQ' : Q F') (hFF' : (fullSubcategory B T).ι ≫ F = (fullSubcategory B T).ι ≫ F')
    (a : (Δ[1] : SSet.{u}) ⟶ B) : IsCocartesianEdge q (a ≫ F) ↔ IsCocartesianEdge q (a ≫ F') := by
  have := quasicategory_mapsOverSubcomplex G p Q
  have : InnerFibration (Over.mk p).hom := ‹InnerFibration p›
  have : (overMappingSpace (Over.mk G) (Over.mk p)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration _ _
  obtain ⟨t, ht, rfl⟩ := exists_mapsOverInclusion_app_eq (Q := Q) F hF hQ
  obtain ⟨t', ht', rfl⟩ := exists_mapsOverInclusion_app_eq (Q := Q) F' hF' hQ'
  have hRt : R.app (op ⦋0⦌) t = R.app (op ⦋0⦌) t' := by
    let f := pullback.fst ((ihom (fullSubcategory B T : SSet.{u})).map p)
      (functionSpaceDiagramPoint ((fullSubcategory B T).ι ≫ G))
    have : Mono f := ⟨fun _ _ h ↦ pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    refine (mono_iff_injective (f.app (op ⦋0⦌))).1 inferInstance ?_
    refine (app_app_of_comp_eq hR t).trans (Eq.trans ?_ (app_app_of_comp_eq hR t').symm)
    rw [ht, ht', functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre, hFF']
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hR'
  have hi : (hoFunctor ⋙ isomorphismClasses).map R (Quotient.mk _ (HomotopyCategory.mk t)) =
      (hoFunctor ⋙ isomorphismClasses).map R (Quotient.mk _ (HomotopyCategory.mk t')) :=
    congrArg (fun t ↦ Quotient.mk _ (HomotopyCategory.mk t)) hRt
  obtain ⟨i⟩ : Nonempty (HomotopyCategory.mk t ≅ HomotopyCategory.mk t') :=
    Quotient.exact ((SSet.bijective_hoIsoClasses_of_rlp_monomorphisms hR').1 hi)
  have : (Over.mk p).left.Quasicategory := ‹D.Quasicategory›
  obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso
    ((mapHomotopyCategory (mapsOverSubcomplex G p Q).ι).mapIso i)
  exact isCocartesianEdge_comp_iff_of_homotopy H hH a

/-- **Maps with cocartesian edges are right Kan extensions.** Let the arrows `e x i` compute right
Kan extensions relative to `p` over `G`. Then a map `F` over `G` is a relative right Kan extension
if and only if it sends these arrows to cocartesian edges. -/
theorem isPointwiseRelativeRightKanExtension_iff [B.Quasicategory] [D.Quasicategory]
    [E.Quasicategory] [S.Quasicategory] [InnerFibration q] (hp : categoricalFibrations p)
    (h : ComputesRightKanExtensions T p G q e) {F : B ⟶ D} (hF : F ≫ p = G) :
    IsPointwiseRelativeRightKanExtension T ((fullSubcategory B T).ι ≫ F) p G F ↔
      ∀ x i, IsCocartesianEdge q (e x i ≫ F) := by
  have := innerFibration_of_categoricalFibrations hp
  refine ⟨fun hK x i ↦ ?_, h.isPointwise_of_isCocartesianEdge hF⟩
  have hF₀ : ((fullSubcategory B T).ι ≫ F) ≫ p = (fullSubcategory B T).ι ≫ G := by
    rw [Category.assoc, hF]
  choose c hc hc' using h.exists_isRelativeCommaLimit hF₀
  obtain ⟨F', h₁, h₂, h₃⟩ := exists_strictExtension_of_outsideRelativeCommaLimits T _ p G hp hF₀
    c hc
  have hF' (x i) : IsCocartesianEdge q (e x i ≫ F') := hc' x F' (h₃ x) i
  let Q (F : B ⟶ D) : Prop :=
    IsPointwiseRelativeRightKanExtension T ((fullSubcategory B T).ι ≫ F) p G F
  obtain ⟨R, hR⟩ := exists_restriction T p G Q
  exact (isCocartesianEdge_comp_iff_of_restriction_eq hR
    (trivialKanFibrations_of_isPointwiseRelativeRightKanExtension hp
      (fun _ hF₀ ↦ h.hasRelativeCommaLimits hp hF₀) (fun _ _ ↦ Iff.rfl) hR) hF h₂ hK
    (h.isPointwise_of_isCocartesianEdge h₂ hF') h₁.symm _).2 (hF' x i)

/-- Let the arrows `e x i` compute right Kan extensions relative to `p` over `G`. The maps over `G`
that send these arrows to cocartesian edges are determined by their restriction to the full
subcategory, up to a contractible choice, and every map on the full subcategory extends. -/
theorem exists_trivialKanFibrations [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    [S.Quasicategory] [InnerFibration q] (hp : categoricalFibrations p)
    (h : ComputesRightKanExtensions T p G q e) {Q : (B ⟶ D) → Prop}
    (hQ : ∀ F, F ≫ p = G → (Q F ↔ ∀ x i, IsCocartesianEdge q (e x i ≫ F))) :
    ∃ R : (mapsOverSubcomplex G p Q : SSet.{u}) ⟶
      overMappingSpace (Over.mk ((fullSubcategory B T).ι ≫ G)) (Over.mk p),
      R ≫ pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint _) =
        mapsOverInclusion G p Q ≫ (MonoidalClosed.pre (fullSubcategory B T).ι).app D ∧
      trivialKanFibrations R := by
  obtain ⟨R, hR⟩ := exists_restriction T p G Q
  exact ⟨R, hR, trivialKanFibrations_of_isPointwiseRelativeRightKanExtension hp
    (fun _ hF₀ ↦ h.hasRelativeCommaLimits hp hF₀)
    (fun F hF ↦ (hQ F hF).trans (h.isPointwiseRelativeRightKanExtension_iff hp hF).symm) hR⟩

end ComputesRightKanExtensions

end HigherAlgebra.Quasicategory
