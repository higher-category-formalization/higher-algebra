module

public import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter4.KappaSmallColimits
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.PushoutPasting

/-!
# Colimits of diagrams of dimension one

Let `D` be a quasicategory, let `B` and `B'` be properties of its objects and let `κ` be an infinite
cardinal. Assume that each family of fewer than `κ` objects in `B` has a coproduct in `B`, and that
each span of objects in `B` has a pushout in `B'`. We show that every diagram with values in `B`
whose shape has dimension at most one and fewer than `κ` nondegenerate simplices has a colimit, and
that this colimit is in `B'` (`exists_isColimitDiagram_of_hasDimensionLT_two`).

The shape is a pushout: it is glued from its vertices and its nondegenerate edges along the
endpoints of the edges. So its colimit is a pushout of a span with entries that are coproducts of
objects in `B`. The class `B` need not be closed under pushouts; only one pushout is taken.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open HigherToposTheory.DiagramDecomposition
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.Limits

variable {D : SSet.{u}}

/-- The diagram `p` has a colimit cone with cone point in the class `B`. -/
private def HasColimitIn (B : ObjectProperty D.HomotopyCategory) {K : SSet.{u}} (p : K ⟶ D) :
    Prop :=
  ∃ c : simplicialRightCone K ⟶ D, simplicialRightConeDiagram.app K ≫ c = p ∧
    IsColimitDiagram c ∧ B (mk (rightConePoint c))

private noncomputable abbrev Apex {K : SSet.{u}} (p : K ⟶ D)
    (c : (simplicialUndercategory p) _⦋0⦌) : D _⦋0⦌ :=
  (simplicialUndercategoryProjection p).app (op ⦋0⦌) c

private theorem rightConePoint_vertexEquiv {K : SSet.{u}} (p : K ⟶ D)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    rightConePoint (simplicialUndercategoryVertexEquiv p c).val = Apex p c := by
  unfold rightConePoint
  rw [simplicialUndercategoryVertexEquiv_apply_val, ← simplicialUndercategoryProjection_homEquiv,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

private theorem rightConePoint_eq {K : SSet.{u}} (c : simplicialRightCone K ⟶ D) :
    rightConePoint c = c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) = _
  exact SSet.yonedaEquiv_comp _ _

private noncomputable abbrev joinMapLeft {A B : SSet.{u}} (f : A ⟶ B) :
    simplicialJoin A Δ[0] ⟶ simplicialJoin B Δ[0] :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (Prod.mkHom f (𝟙 Δ[0]))

private theorem HasColimitIn.of_iso [D.Quasicategory] {B : ObjectProperty D.HomotopyCategory}
    {K K' : SSet.{u}} (e : K ≅ K') (p : K' ⟶ D) (h : HasColimitIn B (e.hom ≫ p)) :
    HasColimitIn B p := by
  obtain ⟨q, hq, hc, hB⟩ := h
  have h₁ : simplicialJoinInl K' Δ[0] ≫ joinMapLeft e.inv = e.inv ≫ simplicialJoinInl K Δ[0] :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality e.inv (𝟙 Δ[0])
  have h₂ : simplicialJoinInr K' Δ[0] ≫ joinMapLeft e.inv = simplicialJoinInr K Δ[0] :=
    (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality e.inv (𝟙 Δ[0])).trans
      (Category.id_comp _)
  refine ⟨joinMapLeft e.inv ≫ q, ?_, (isColimitDiagram_iff_of_iso e.symm q).1 hc, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    change e.inv ≫ simplicialRightConeDiagram.app K ≫ q = p
    rw [hq, e.inv_hom_id_assoc]
  · have h : rightConePoint (joinMapLeft e.inv ≫ q) = rightConePoint q :=
      congrArg SSet.yonedaEquiv
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) h₂))
    exact (congrArg (fun y ↦ B (mk y)) h).mpr hB

private theorem hasColimitIn_stdSimplex [D.Quasicategory] {B : ObjectProperty D.HomotopyCategory}
    (n : ℕ) (p : (Δ[n] : SSet.{u}) ⟶ D) (h : ∀ v, B (mk (p.app (op ⦋0⦌) v))) :
    HasColimitIn B p := by
  have hp := range_le_fullSubcategory_of_vertices _ _ h
  obtain ⟨q, hq, hc⟩ := exists_isColimitDiagram_stdSimplex n (SSet.Subcomplex.lift p hp)
  refine ⟨q ≫ (fullSubcategory D B).ι, ?_,
    isColimitDiagram_postcomp_stdSimplex (fullSubcategory D B).ι n q hc, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (fullSubcategory D B).ι) hq).trans ?_)
    exact SSet.Subcomplex.lift_ι _ _
  · rw [rightConePoint_eq]
    exact (mem_fullSubcategory_obj_zero _ _).1 (q.app _ _).property

section Decomposition

variable [D.Quasicategory] {κ : Cardinal.{v}} {B B' : ObjectProperty D.HomotopyCategory}

private theorem hasColimitIn_sigma
    (h : ∀ (I : Type u), HasCardinalLT I κ → ∀ X : I → D _⦋0⦌, (∀ i, B (mk (X i))) →
      HasColimitIn B (discreteDiagram X))
    {I : Type u} (hI : HasCardinalLT I κ) {K : I → SSet.{u}} (p : ∐ K ⟶ D)
    (hK : ∀ i, HasColimitIn B (Limits.Sigma.ι K i ≫ p)) : HasColimitIn B p := by
  choose q hq hc hB using hK
  have hp : Limits.Sigma.desc (fun i ↦ Limits.Sigma.ι K i ≫ p) = p :=
    Limits.Sigma.hom_ext _ _ fun i ↦ by simp
  obtain ⟨c, h₁, h₂, h₃⟩ := h I hI (fun i ↦ rightConePoint (q i)) hB
  let d := (simplicialUndercategoryVertexEquiv
    (discreteDiagram fun i ↦ rightConePoint (q i))).symm ⟨c, h₁⟩
  have hd : (simplicialUndercategoryVertexEquiv _ d).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hd' : IsCoproduct (fun i ↦ rightConePoint (q i)) d := by
    rw [IsCoproduct, isInfinityColimit_iff_isColimitDiagram, hd]
    exact h₂
  obtain ⟨e, he, hE⟩ :=
    (exists_isInfinityColimit_sigma_with_vertex_iff _ q hq hc _).2 ⟨d, hd', rfl⟩
  refine ⟨(simplicialUndercategoryVertexEquiv _ e).val,
    (simplicialUndercategoryVertexEquiv _ e).property.trans hp,
    (isInfinityColimit_iff_isColimitDiagram _ e).1 he, ?_⟩
  have e₁ := rightConePoint_vertexEquiv _ e
  have e₂ := rightConePoint_vertexEquiv _ d
  rw [hd] at e₂
  exact (congrArg (fun y ↦ B (mk y)) (e₁.trans (hE.trans e₂.symm))).mpr h₃

private theorem hasColimitIn_of_isPushout
    (h : ∀ s : (Λ[2, 0] : SSet.{u}) ⟶ D, (∀ v, B (mk (s.app (op ⦋0⦌) v))) → HasColimitIn B' s)
    {L₀ K' L K : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K}
    (hp : IsPushout u a b j) [Mono u] (p : K ⟶ D) (h₁ : HasColimitIn B ((a ≫ j) ≫ p))
    (h₂ : HasColimitIn B (j ≫ p)) (h₃ : HasColimitIn B (b ≫ p)) : HasColimitIn B' p := by
  obtain ⟨qMid, hqMid, hcMid, bM⟩ := h₁
  obtain ⟨qLeft, hqLeft, hcLeft, bL⟩ := h₂
  obtain ⟨qRight, hqRight, hcRight, bR⟩ := h₃
  obtain ⟨⟨q, hq, hm, hl, hr⟩, htriv⟩ :=
    exists_spanDecomposition_extension_and_trivialKanFibrations hp p qMid hqMid hcMid qLeft hqLeft
      hcLeft qRight hqRight hcRight
  obtain ⟨htrivP, htrivS⟩ := htriv q hq hm hl hr
  have hv (v) : B (mk ((spanHornInclusion hp ≫ q).app (op ⦋0⦌) v)) := by
    obtain ⟨k, hk⟩ := nerveEquiv.symm.surjective (nerveSpanIsoHorn20.inv.app (op ⦋0⦌) v)
    have h : (spanHornInclusion hp ≫ q).app (op ⦋0⦌) v =
        rightConePoint (coneMap (spanDiagram hp) k ≫ q) := by
      refine Eq.trans ?_ (rightConePoint_eq _).symm
      change q.app _ ((nerveInclusion (spanDiagram hp)).app _
          (nerveSpanIsoHorn20.inv.app (op ⦋0⦌) v)) =
        q.app _ ((coneMap (spanDiagram hp) k).app _ _)
      rw [coneMap_vertex, ← hk]
      rfl
    rw [h]
    cases k
    · exact (congrArg (fun c ↦ B (mk (rightConePoint c))) hm).mpr bM
    · exact (congrArg (fun c ↦ B (mk (rightConePoint c))) hl).mpr bL
    · exact (congrArg (fun c ↦ B (mk (rightConePoint c))) hr).mpr bR
  obtain ⟨s, hs, hcs, hBs⟩ := h _ hv
  let cS := (simplicialUndercategoryVertexEquiv _).symm ⟨s, hs⟩
  have hcS : IsInfinityColimit (spanHornInclusion hp ≫ q) cS := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hcs
  obtain ⟨c, hc⟩ := trivialKanFibrations_surjective_app htrivS _ cS
  have hcP := (isInfinityColimit_iff_isPushout_of_spanDecomposition hp p q hq
    ((congrArg IsColimitDiagram hm).mpr hcMid) ((congrArg IsColimitDiagram hl).mpr hcLeft)
    ((congrArg IsColimitDiagram hr).mpr hcRight) c).2 (by rw [hc]; exact hcS)
  refine ⟨_, (simplicialUndercategoryVertexEquiv p _).property,
    (isInfinityColimit_iff_isColimitDiagram p _).1 hcP, ?_⟩
  have apex {M : SSet.{u}} (r : M ⟶ D) (i : M ⟶ _) (hr : i ≫ q = r) :
      Apex r ((simplicialUndercategoryChange (r := r) q i (𝟙 D)
        (by rw [Category.comp_id, hr])).app (op ⦋0⦌) c) = Apex q c :=
    congrArg (fun g : simplicialUndercategory q ⟶ D ↦ g.app (op ⦋0⦌) c)
      ((simplicialUndercategoryChange_projection _ _ _ _).trans (Category.comp_id _))
  have e : Apex (spanHornInclusion hp ≫ q) cS = Apex q c := by
    rw [← hc]
    exact apex _ _ rfl
  rw [rightConePoint_vertexEquiv, apex _ _ hq, ← e, ← rightConePoint_vertexEquiv,
    Equiv.apply_symm_apply]
  exact hBs

omit [D.Quasicategory] in
private theorem hasColimitIn_of_isInitial (hκ : Cardinal.aleph0 ≤ κ)
    (h : ∀ (I : Type u), HasCardinalLT I κ → ∀ X : I → D _⦋0⦌, (∀ i, B (mk (X i))) →
      HasColimitIn B (discreteDiagram X))
    {K : SSet.{u}} (hK : Limits.IsInitial K) (p : K ⟶ D) : HasColimitIn B p := by
  obtain ⟨c, -, h₂, h₃⟩ :=
    h PEmpty (hasCardinalLT_of_finite _ _ hκ) PEmpty.elim (fun i ↦ i.elim)
  have h₂' : LeanFormalizations.Quasicategories.IsInitial D (rightConePoint c) :=
    (isColimitDiagram_iff_isInitial_of_isInitial isInitialNerveDiscretePEmpty c).1 h₂
  let q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D :=
    (simplicialJoinLeftUnitIso hK Δ[0]).inv ≫ SSet.yonedaEquiv.symm (rightConePoint c)
  have hq : rightConePoint q = rightConePoint c := by
    rw [rightConePoint, ← simplicialJoinLeftUnitIso_hom hK, Iso.hom_inv_id_assoc,
      Equiv.apply_symm_apply]
  refine ⟨q, hK.hom_ext _ _, (isColimitDiagram_iff_isInitial_of_isInitial hK q).2 ?_, by
    rw [hq]; exact h₃⟩
  change LeanFormalizations.Quasicategories.IsInitial D (rightConePoint q)
  rw [hq]
  exact h₂'

/-! ### Skeleta -/

private abbrev skel (K : SSet.{u}) (d : ℕ) : K.Subcomplex :=
  SSet.skeletonOfMono (⊥ : K.Subcomplex).ι d

private def isInitialSkelZero (K : SSet.{u}) : Limits.IsInitial (skel K 0 : SSet.{u}) :=
  SSet.Subcomplex.isInitialBot.ofIso (SSet.Subcomplex.eqToIso (by simp [skel]))

private theorem skel_eq_top (K : SSet.{u}) (d : ℕ) [K.HasDimensionLT d] : skel K d = ⊤ := by
  rw [SSet.Subcomplex.eq_top_iff_of_hasDimensionLT _ d]
  exact fun i hi x _ ↦ SSet.skeleton_le_skeletonOfMono _ d _ (K.mem_skeleton x hi)

private def skelIso (K : SSet.{u}) (d : ℕ) [K.HasDimensionLT d] : (skel K d : SSet.{u}) ≅ K :=
  SSet.Subcomplex.eqToIso (skel_eq_top K d) ≪≫ SSet.Subcomplex.topIso K

private theorem hasCardinalLT_cell {K : SSet.{u}} (hK : HasCardinalLT K.N κ) (d : ℕ) :
    HasCardinalLT (SSet.relativeCellComplexOfMono.Cell (⊥ : K.Subcomplex).ι d) κ :=
  hK.of_injective (fun c ↦ SSet.N.mk c.simplex c.nonDegenerate) fun c₁ c₂ h ↦ by
    ext
    exact (SSet.S.ext_iff _ _).1 ((SSet.N.ext_iff _ _).1 h)

private theorem hasColimitIn_skel_one
    (h : ∀ (I : Type u), HasCardinalLT I κ → ∀ X : I → D _⦋0⦌, (∀ i, B (mk (X i))) →
      HasColimitIn B (discreteDiagram X))
    {K : SSet.{u}} (hK : HasCardinalLT K.N κ) (p : (skel K 1 : SSet.{u}) ⟶ D)
    (hp : ∀ v, B (mk (p.app (op ⦋0⦌) v))) : HasColimitIn B p := by
  have sq := SSet.relativeCellComplexOfMono.isPushout (⊥ : K.Subcomplex).ι 0
  have hb : Limits.IsInitial (∂Δ[0] : SSet.{u}) :=
    SSet.Subcomplex.isInitialBot.ofIso (SSet.Subcomplex.eqToIso SSet.boundary_zero.symm)
  have hs : Limits.IsInitial (∐ fun _ : SSet.relativeCellComplexOfMono.Cell
      (⊥ : K.Subcomplex).ι 0 ↦ (∂Δ[0] : SSet.{u})) :=
    Limits.IsInitial.ofUniqueHom (fun Y ↦ Limits.Sigma.desc fun _ ↦ hb.to _)
      fun Y m ↦ Limits.Sigma.hom_ext _ _ fun i ↦ hb.hom_ext _ _
  have h₀ := isInitialSkelZero K
  have : IsIso (SSet.relativeCellComplexOfMono.t (⊥ : K.Subcomplex).ι 0) :=
    ⟨h₀.to _, hs.hom_ext _ _, h₀.hom_ext _ _⟩
  have := sq.isIso_inr_of_isIso
  exact HasColimitIn.of_iso (asIso (SSet.relativeCellComplexOfMono.b (⊥ : K.Subcomplex).ι 0)) p
    (hasColimitIn_sigma h (hasCardinalLT_cell hK 0) _ fun i ↦
      hasColimitIn_stdSimplex 0 _ fun v ↦ hp _)

end Decomposition

/-- Let `e` be an isomorphism between two shapes. A diagram has a colimit with a given property if
its composite with `e` has one. -/
theorem exists_isColimitDiagram_of_iso [D.Quasicategory] {B : ObjectProperty D.HomotopyCategory}
    {K K' : SSet.{u}} (e : K ≅ K') (p : K' ⟶ D)
    (h : ∃ c : simplicialRightCone K ⟶ D, simplicialRightConeDiagram.app K ≫ c = e.hom ≫ p ∧
      IsColimitDiagram c ∧ B (mk (rightConePoint c))) :
    ∃ c : simplicialRightCone K' ⟶ D, simplicialRightConeDiagram.app K' ≫ c = p ∧
      IsColimitDiagram c ∧ B (mk (rightConePoint c)) :=
  HasColimitIn.of_iso e p h

/-- Assume that each family of fewer than `κ` objects in `B` has a coproduct in `B`, and that each
span of objects in `B` has a pushout in `B'`. Then each diagram of objects in `B` whose shape has
dimension at most one and fewer than `κ` nondegenerate simplices has a colimit in `B'`. -/
theorem exists_isColimitDiagram_of_hasDimensionLT_two [D.Quasicategory] {κ : Cardinal.{v}}
    (hκ : Cardinal.aleph0 ≤ κ) {B B' : ObjectProperty D.HomotopyCategory}
    (h : ∀ (I : Type u), HasCardinalLT I κ → ∀ X : I → D _⦋0⦌, (∀ i, B (mk (X i))) →
      ∃ c : simplicialRightCone (nerve (Discrete I)) ⟶ D,
        simplicialRightConeDiagram.app _ ≫ c = discreteDiagram X ∧ IsColimitDiagram c ∧
          B (mk (rightConePoint c)))
    (h' : ∀ s : (Λ[2, 0] : SSet.{u}) ⟶ D, (∀ v, B (mk (s.app (op ⦋0⦌) v))) →
      ∃ c : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ D,
        simplicialRightConeDiagram.app _ ≫ c = s ∧ IsColimitDiagram c ∧
          B' (mk (rightConePoint c)))
    {K : SSet.{u}} [K.HasDimensionLT 2] (hK : HasCardinalLT K.N κ) (p : K ⟶ D)
    (hp : ∀ v, B (mk (p.app (op ⦋0⦌) v))) :
    ∃ c : simplicialRightCone K ⟶ D, simplicialRightConeDiagram.app K ≫ c = p ∧
      IsColimitDiagram c ∧ B' (mk (rightConePoint c)) := by
  have hA := hasCardinalLT_cell hK 1
  have : Mono (SSet.relativeCellComplexOfMono.l (⊥ : K.Subcomplex).ι 1) :=
    (SSet.relativeCellComplexOfMono.isPullback _ 1).mono_snd_of_mono
  refine HasColimitIn.of_iso (skelIso K 2) p (hasColimitIn_of_isPushout h'
    (SSet.relativeCellComplexOfMono.isPushout (⊥ : K.Subcomplex).ι 1).flip _ ?_ ?_ ?_)
  · exact hasColimitIn_sigma h hA _ fun i ↦ HasColimitIn.of_iso (skelIso (∂Δ[1] : SSet.{u}) 1) _
      (hasColimitIn_skel_one h (hasCardinalLT_of_finite _ _ hκ) _ fun v ↦ hp _)
  · exact hasColimitIn_skel_one h hK _ fun v ↦ hp _
  · exact hasColimitIn_sigma h hA _ fun i ↦ hasColimitIn_stdSimplex 1 _ fun v ↦ hp _

end HigherAlgebra.Limits
