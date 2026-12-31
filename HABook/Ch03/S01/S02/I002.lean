module

public import HASpec.Ch03.S01.S02.I002

import HigherAlgebra.FinitePointed.Active
import HigherToposTheory.Chapter2.NerveInnerFibrations
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import all LeanFormalizations.Quasicategories.NerveJoin
import HigherToposTheory.Chapter4.PointwiseKanExtensionProduct
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.CofinalComposition
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import HigherToposTheory.Chapter2.RelativeOvercategories
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.CartesianMappingFibers

open CategoryTheory HigherAlgebra HigherToposTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.PointwiseKanExtension (parameterOvercategoryIdentity
  isCofinal_parameterOvercategoryIdentity parameterOvercategoryIdentity_evaluation)
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open LeanFormalizations.Quasicategories (stdSimplex_hom_ext_on_vertices)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HABook

private theorem isIso_subcomplexLiftIdentity {X S : SSet.{u}}
    (P : (X ⟶ S) → X.Subcomplex) {s t : X ⟶ S} (h : s = t)
    (f : (P s : SSet.{u}) ⟶ (P t : SSet.{u})) (hf : f ≫ (P t).ι = (P s).ι) :
    IsIso f := by
  subst t
  have he : f = 𝟙 _ := (cancel_mono (P s).ι).1 (hf.trans (Category.id_comp _).symm)
  rw [he]
  infer_instance

private theorem undercategoryChangeId {K X : SSet.{u}} (d : K ⟶ X) :
    simplicialUndercategoryChange (r := d) d (𝟙 K) (𝟙 X) (by simp) = 𝟙 _ := by
  apply (simplicialUndercategoryHomEquiv d _).injective
  apply Subtype.ext
  have h := simplicialUndercategoryHomEquiv_change d (r := d) (𝟙 K) (𝟙 X)
    (by simp) (𝟙 (simplicialUndercategory d))
  have hmap : simplicialJoinBifunctor.map (𝟙 K ×ₘ 𝟙 (simplicialUndercategory d)) = 𝟙 _ :=
    CategoryTheory.Functor.map_id simplicialJoinBifunctor (K, simplicialUndercategory d)
  simpa only [hmap, Category.id_comp, Category.comp_id] using h

private theorem isIso_undercategoryPostcompose {K X Y : SSet.{u}}
    (d : K ⟶ X) (f : X ⟶ Y) [IsIso f] :
    IsIso (simplicialUndercategoryChange (r := d ≫ f) d (𝟙 K) f (Category.id_comp _)) := by
  refine ⟨⟨simplicialUndercategoryChange (r := d) (d ≫ f) (𝟙 K) (inv f) (by simp), ?_, ?_⟩⟩
  · simpa only [simplicialUndercategoryChange_comp, Category.id_comp, IsIso.hom_inv_id]
      using undercategoryChangeId d
  · simpa only [simplicialUndercategoryChange_comp, Category.id_comp, IsIso.inv_hom_id]
      using undercategoryChangeId (d ≫ f)

private theorem isIso_pullbackLift {A B C A' B' C' : SSet.{u}}
    {a : A ⟶ C} {b : B ⟶ C} {a' : A' ⟶ C'} {b' : B' ⟶ C'}
    (f : A ⟶ A') (g : B ⟶ B') (k : C ⟶ C') [IsIso f] [IsIso g] [IsIso k]
    (hf : a ≫ k = f ≫ a') (hg : b ≫ k = g ≫ b')
    (h : (pullback.fst a b ≫ f) ≫ a' = (pullback.snd a b ≫ g) ≫ b') :
    IsIso (pullback.lift (pullback.fst a b ≫ f) (pullback.snd a b ≫ g) h) :=
  pullback.map_isIso a b a' b' f g k hf hg

private theorem isIso_identityFiber {X S T : SSet.{u}} (r : X ⟶ S) (t : T ⟶ S)
    (h : (pullback.fst (𝟙 X ≫ r) t ≫ 𝟙 X) ≫ r =
      pullback.snd (𝟙 X ≫ r) t ≫ t) :
    IsIso (pullback.lift (pullback.fst (𝟙 X ≫ r) t ≫ 𝟙 X)
      (pullback.snd (𝟙 X ≫ r) t) h) := by
  have e := pullback.map_isIso (𝟙 X ≫ r) t r t (𝟙 X) (𝟙 T) (𝟙 S)
    (Category.comp_id _) (by simp)
  convert e using 1
  apply pullback.hom_ext
  · simp only [pullback.map, pullback.lift_fst]
  · simp only [pullback.map, pullback.lift_snd, Category.comp_id]

private theorem isIso_restrictedPostcompose {K X Y A B : SSet.{u}}
    (d : K ⟶ X) (f : X ⟶ Y) [IsIso f] (a : A ⟶ X) (b : B ⟶ Y)
    (g : A ⟶ B) [IsIso g] (hg : a ≫ f = g ≫ b)
    (h : (pullback.fst (simplicialUndercategoryProjection d) a ≫
        simplicialUndercategoryChange (r := d ≫ f) d (𝟙 K) f (Category.id_comp _)) ≫
          simplicialUndercategoryProjection (d ≫ f) =
        (pullback.snd (simplicialUndercategoryProjection d) a ≫ g) ≫ b) :
    IsIso (pullback.lift
      (pullback.fst (simplicialUndercategoryProjection d) a ≫
        simplicialUndercategoryChange (r := d ≫ f) d (𝟙 K) f (Category.id_comp _))
      (pullback.snd (simplicialUndercategoryProjection d) a ≫ g) h) := by
  have := isIso_undercategoryPostcompose d f
  exact isIso_pullbackLift _ _ f (simplicialUndercategoryChange_projection _ _ _ _).symm hg h

private theorem isIso_comparisonOfIso {A B C D : SSet.{u}}
    (a : A ⟶ B) (b : C ⟶ D) (f : A ⟶ C) (g : B ⟶ D)
    [IsIso f] [IsIso g] (h : a ≫ g = f ≫ b) :
    IsIso (pullback.lift a f h) :=
  IsIso.of_isIso_fac_right (pullback.lift_snd a f h)

private theorem isIso_subcomplexProduct {X T : SSet.{u}}
    {P : X.Subcomplex} {Q : (X ⊗ T).Subcomplex}
    (f : (Q : SSet.{u}) ⟶ (P : SSet.{u})) (hf : f ≫ P.ι = Q.ι ≫ fst X T)
    (hQ : ∀ n (x : (X ⊗ T).obj n), x.1 ∈ P.obj n → x ∈ Q.obj n) :
    IsIso (lift f (Q.ι ≫ snd X T)) := by
  let g := Subcomplex.lift (lift (fst (P : SSet.{u}) T ≫ P.ι) (snd (P : SSet.{u}) T))
    (fun n _ ⟨x, hx⟩ ↦ by
      rw [← hx]
      exact hQ n _ x.1.property)
  have hg : g ≫ Q.ι = lift (fst (P : SSet.{u}) T ≫ P.ι) (snd (P : SSet.{u}) T) :=
    Subcomplex.lift_ι _ _
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply (cancel_mono Q.ι).1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, hg, lift_fst, CartesianMonoidalCategory.lift_fst_assoc, hf, Category.id_comp]
    · simp only [Category.assoc, hg, lift_snd, Category.id_comp]
  · apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono P.ι).1
      simp only [Category.assoc, lift_fst, hf, reassoc_of% hg, lift_fst, Category.id_comp]
    · simp only [Category.assoc, lift_snd, reassoc_of% hg, Category.id_comp]

private def activeMaps : MorphismProperty FinitePointed.{u} :=
  fun _ _ f ↦ f.toFun ⁻¹' {none} = {none}

private instance : activeMaps.{u}.IsMultiplicative where
  id_mem M := FinitePointed.active_iso M M (Iso.refl M)
  comp_mem f g := FinitePointed.active_comp _ _ _ f g

private def activeNerveInclusion :
    nerve (WideSubcategory activeMaps.{u}) ⟶ FinitePointed.nerve.{u} :=
  nerveMap (wideSubcategoryInclusion activeMaps)

private theorem mem_activeRange_iff {n : SimplexCategoryᵒᵖ}
    (x : FinitePointed.nerve.{u}.obj n) :
    x ∈ (Subcomplex.range activeNerveInclusion).obj n ↔
      ∀ θ : ⦋1⦌ ⟶ n.unop, activeMaps ((FinitePointed.nerve.map θ.op x).map' 0 1) := by
  constructor
  · rintro ⟨y, rfl⟩ θ
    exact (y.map (homOfLE (θ.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)))).property
  · intro hx
    let F : Fin (n.unop.len + 1) ⥤ WideSubcategory activeMaps :=
      { obj i := ⟨x.obj i⟩
        map {i j} f :=
          ⟨x.map f, by
            let θ : ⦋1⦌ ⟶ n.unop :=
              SimplexCategory.Hom.mk
                { toFun := ![i, j]
                  monotone' := by
                    intro a b hab
                    fin_cases a <;> fin_cases b
                    · exact le_rfl
                    · exact leOfHom f
                    · exact (by decide : ¬ (1 : Fin 2) ≤ 0) hab |>.elim
                    · exact le_rfl }
            exact hx θ⟩
        map_id i := WideSubcategory.hom_ext _ (x.map_id i)
        map_comp f g := WideSubcategory.hom_ext _ (x.map_comp f g) }
    exact ⟨F, rfl⟩

private theorem activeSub_innerFibration {X : SSet.{u}} (s : X ⟶ FinitePointed.nerve.{u})
    (P : X.Subcomplex)
    (hP : ∀ n (x : X.obj n), x ∈ P.obj n ↔
      ∀ θ : ⦋1⦌ ⟶ n.unop, activeMaps ((s.app (op ⦋1⦌) (X.map θ.op x)).map' 0 1)) :
    InnerFibration P.ι := by
  have hpre : P = (Subcomplex.range activeNerveInclusion).preimage s := by
    ext n x
    rw [hP]
    change _ ↔ s.app n x ∈ (Subcomplex.range activeNerveInclusion).obj n
    rw [mem_activeRange_iff]
    constructor <;> intro hx θ
    · have he := NatTrans.naturality_apply s θ.op x
      exact he ▸ hx θ
    · have he := NatTrans.naturality_apply s θ.op x
      exact he.symm ▸ hx θ
  subst P
  have hr : InnerFibration activeNerveInclusion :=
    innerFibration_nerveMap (wideSubcategoryInclusion activeMaps)
  have : Mono activeNerveInclusion :=
    LeanFormalizations.Quasicategories.nerveMap_mono_of_injective _
      (fun _ _ h ↦ WideSubcategory.ext h)
  let e := asIso (Subcomplex.toRange activeNerveInclusion)
  have : InnerFibration (Subcomplex.range activeNerveInclusion).ι := by
    rw [innerFibration_iff, show (Subcomplex.range activeNerveInclusion).ι =
        e.inv ≫ activeNerveInclusion by
          calc _ = e.inv ≫ e.hom ≫ _ := (e.inv_hom_id_assoc _).symm
               _ = _ := congrArg (e.inv ≫ ·) (Subcomplex.toRange_ι _)]
    exact innerFibrations.comp_mem _ _ (innerFibrations.of_isIso _) hr.mem
  exact (innerFibration_iff _).2 (innerFibrations.of_isPullback
    ((Subcomplex.range activeNerveInclusion).isPullback_fromPreimage s)
    ((innerFibration_iff _).1 inferInstance))

private theorem activeRestriction_innerFibration {X Y : SSet.{u}}
    {P : X.Subcomplex} {Q : Y.Subcomplex} (f : X ⟶ Y) [InnerFibration f]
    (g : (P : SSet.{u}) ⟶ (Q : SSet.{u})) (hg : g ≫ Q.ι = P.ι ≫ f)
    (h : ∀ n (x : X.obj n), f.app n x ∈ Q.obj n → x ∈ P.obj n) :
    InnerFibration g := by
  have hpre : P = Q.preimage f := by
    ext n x
    refine ⟨fun hx ↦ ?_, h n x⟩
    have he := ConcreteCategory.congr_hom (congr_app hg n) ⟨x, hx⟩
    change (g.app n ⟨x, hx⟩).val = f.app n x at he
    change f.app n x ∈ Q.obj n
    rw [← he]
    exact (g.app n ⟨x, hx⟩).property
  subst P
  have he : g = Q.fromPreimage f := (cancel_mono Q.ι).1
    (hg.trans (Q.fromPreimage_ι f).symm)
  subst g
  exact (innerFibration_iff _).2 (innerFibrations.of_isPullback ((Q.isPullback_fromPreimage f).flip)
    ((innerFibration_iff _).1 inferInstance))

noncomputable section

private abbrev endpoint (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

private abbrev coneAt {Y X : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ X)
    (a : Y ⟶ simplicialOvercategory b) : simplicialJoin Y (Δ[0] : SSet.{u}) ⟶ X :=
  (simplicialOvercategoryHomEquiv b Y a).val

private def coneTime (Y : SSet.{u}) : simplicialJoin Y (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from Y ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    (simplicialJoinStdIso 0 0).hom

private theorem coneTime_base (Y : SSet.{u}) :
    simplicialJoinInl Y Δ[0] ≫ coneTime Y = stdSimplex.isTerminalObj₀.from Y ≫ endpoint 0 := by
  rw [coneTime, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    simplicialJoinStdIso_inl]
  have h : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by decide
  rw [h]
  exact congrArg (_ ≫ ·) stdSimplex.δ_one_eq_const

private theorem coneTime_apex (Y : SSet.{u}) :
    simplicialJoinInr Y Δ[0] ≫ coneTime Y = endpoint 1 := by
  rw [coneTime, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    simplicialJoinStdIso_inr]
  have h : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by decide
  rw [h]
  exact stdSimplex.δ_zero_eq_const

private theorem coneTime_ext {Y : SSet.{u}} {f g : simplicialJoin Y (Δ[0] : SSet.{u}) ⟶ Δ[1]}
    (h₀ : simplicialJoinInl Y Δ[0] ≫ f = simplicialJoinInl Y Δ[0] ≫ g)
    (h₁ : simplicialJoinInr Y Δ[0] ≫ f = simplicialJoinInr Y Δ[0] ≫ g) : f = g := by
  apply stdSimplex_hom_ext_on_vertices
  intro x
  rcases simplicialJoin_vertex_mem_range Y (Δ[0] : SSet.{u}) x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact ConcreteCategory.congr_hom (congr_app h₀ _) y
  · exact ConcreteCategory.congr_hom (congr_app h₁ _) y

private abbrev endpointSlice {M : SSet.{u}} (t : M ⟶ Δ[1])
    (b : (Δ[0] : SSet.{u}) ⟶ M) :=
  pullback (simplicialOvercategoryProjection b ≫ t) (endpoint 0)

private def endpointSliceToOver {M X : SSet.{u}} (s : M ⟶ X) (t : M ⟶ Δ[1])
    (b : (Δ[0] : SSet.{u}) ⟶ M) :
    endpointSlice t b ⟶ simplicialOvercategory (b ≫ s) :=
  pullback.fst _ _ ≫ simplicialOvercategoryPostcomp b s

private theorem endpointSliceToOver_evaluation {M X : SSet.{u}}
    (s : M ⟶ X) (t : M ⟶ Δ[1]) (b : (Δ[0] : SSet.{u}) ⟶ M) :
    coneAt (b ≫ s) (endpointSliceToOver s t b) =
      coneAt b (pullback.fst _ _) ≫ s :=
  simplicialOvercategoryHomEquiv_postcomp b s (pullback.fst _ _)

private theorem inv_lift_fst {M X Y : SSet.{u}} (s : M ⟶ X) (t : M ⟶ Y)
    [IsIso (lift s t)] : inv (lift s t) ≫ s = fst X Y :=
  (congrArg (inv (lift s t) ≫ ·) (lift_fst s t).symm).trans (IsIso.inv_hom_id_assoc _ _)

private theorem inv_lift_snd {M X Y : SSet.{u}} (s : M ⟶ X) (t : M ⟶ Y)
    [IsIso (lift s t)] : inv (lift s t) ≫ t = snd X Y :=
  (congrArg (inv (lift s t) ≫ ·) (lift_snd s t).symm).trans (IsIso.inv_hom_id_assoc _ _)

private def overToEndpointSlice {M X : SSet.{u}} (s : M ⟶ X) (t : M ⟶ Δ[1])
    (b : (Δ[0] : SSet.{u}) ⟶ M) (hb : b ≫ t = endpoint 1)
    [IsIso (lift s t)] :
    simplicialOvercategory (b ≫ s) ⟶ endpointSlice t b := by
  let Y := simplicialOvercategory (b ≫ s)
  let a := coneAt (b ≫ s) (𝟙 Y)
  let z := lift a (coneTime Y) ≫ inv (lift s t)
  have hs : z ≫ s = a := by
    dsimp only [z]
    rw [Category.assoc, inv_lift_fst, lift_fst]
  have ht : z ≫ t = coneTime Y := by
    dsimp only [z]
    rw [Category.assoc, inv_lift_snd, lift_snd]
  have hz : simplicialJoinInr Y Δ[0] ≫ z = b := by
    apply (cancel_mono (lift s t)).1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, hs]
      exact (simplicialOvercategoryHomEquiv (b ≫ s) Y (𝟙 Y)).property
    · simp only [Category.assoc, lift_snd, ht, hb, coneTime_apex]
  refine pullback.lift ((simplicialOvercategoryHomEquiv b Y).symm ⟨z, hz⟩)
    (stdSimplex.isTerminalObj₀.from Y) ?_
  rw [← Category.assoc, simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  change (simplicialJoinInl Y Δ[0] ≫ z) ≫ t = _
  rw [Category.assoc, ht, coneTime_base]

private theorem isIso_endpointSliceToOver {M X : SSet.{u}} (s : M ⟶ X) (t : M ⟶ Δ[1])
    (b : (Δ[0] : SSet.{u}) ⟶ M) (hb : b ≫ t = endpoint 1) [IsIso (lift s t)] :
    IsIso (endpointSliceToOver s t b) := by
  let w := overToEndpointSlice s t b hb
  have hw : coneAt b (w ≫ pullback.fst (simplicialOvercategoryProjection b ≫ t) (endpoint 0)) =
      lift (coneAt (b ≫ s) (𝟙 _)) (coneTime _) ≫ inv (lift s t) := by
    dsimp only [w, overToEndpointSlice]
    rw [pullback.lift_fst]
    exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryHomEquiv b _) _)
  have hr : w ≫ endpointSliceToOver s t b = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv (b ≫ s) _).injective
    apply Subtype.ext
    change coneAt (b ≫ s) (w ≫ (_ ≫ simplicialOvercategoryPostcomp b s)) = _
    rw [← Category.assoc]
    have he := simplicialOvercategoryHomEquiv_postcomp b s (w ≫ pullback.fst
      (simplicialOvercategoryProjection b ≫ t) (endpoint 0))
    change _ = _ at he
    refine he.trans ?_
    change coneAt b (w ≫ pullback.fst _ _) ≫ s = _
    rw [hw, Category.assoc, inv_lift_fst, lift_fst]
  refine ⟨⟨w, ?_, hr⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc, Category.id_comp]
    apply (simplicialOvercategoryHomEquiv b _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality]
    change simplicialJoinBifunctor.map (endpointSliceToOver s t b ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      coneAt b (w ≫ pullback.fst _ _) = coneAt b (pullback.fst _ _)
    apply (cancel_mono (lift s t)).1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, hw, inv_lift_fst]
      rw [← endpointSliceToOver_evaluation s t b]
      simpa only [coneAt, Category.comp_id] using
        (simplicialOvercategoryHomEquiv_naturality (b ≫ s) (endpointSliceToOver s t b) (𝟙 _)).symm
    · simp only [Category.assoc, lift_snd, hw, inv_lift_snd]
      apply coneTime_ext
      · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, coneTime_base,
          ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
            (endpointSliceToOver s t b ≫ stdSimplex.isTerminalObj₀.from _) (pullback.snd _ _)]
        have hproj := simplicialOvercategoryProjection_homEquiv b
          (pullback.fst (simplicialOvercategoryProjection b ≫ t) (endpoint 0))
        change pullback.fst _ _ ≫ simplicialOvercategoryProjection b =
          simplicialJoinInl _ _ ≫ coneAt b (pullback.fst _ _) at hproj
        rw [← Category.assoc, ← hproj, Category.assoc]
        exact (pullback.condition (f := simplicialOvercategoryProjection b ≫ t)).symm
      · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, coneTime_apex,
          ← Category.assoc]
        have htip : simplicialJoinInr _ Δ[0] ≫ coneAt b (pullback.fst
            (simplicialOvercategoryProjection b ≫ t) (endpoint 0)) = b :=
          (simplicialOvercategoryHomEquiv b _ (pullback.fst _ _)).property
        rw [htip, hb]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem exists_cofinalIdentity {X : SSet.{u}} [X.Quasicategory]
    (p : (Δ[0] : SSet.{u}) ⟶ X) :
    ∃ a : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p,
      IsCofinal a ∧ coneAt p a = SSet.const (SSet.yonedaEquiv p) := by
  let y₀ := SSet.yonedaEquiv p
  have h : SSet.const y₀ = p :=
    (SSet.yonedaEquiv_symm_zero y₀).symm.trans (Equiv.symm_apply_apply _ p)
  obtain ⟨y, rfl⟩ : ∃ y, SSet.const y = p := ⟨y₀, h⟩
  exact ⟨parameterOvercategoryIdentity y, isCofinal_parameterOvercategoryIdentity y,
    (parameterOvercategoryIdentity_evaluation y).trans
      (congrArg SSet.const (SSet.yonedaEquiv_const y).symm)⟩

private theorem exists_cofinalEndpointSlicePoint {M X : SSet.{u}} [X.Quasicategory]
    (s : M ⟶ X) (t : M ⟶ Δ[1]) (b : (Δ[0] : SSet.{u}) ⟶ M)
    (hb : b ≫ t = endpoint 1) [IsIso (lift s t)] :
    ∃ a : (Δ[0] : SSet.{u}) ⟶ endpointSlice t b,
      IsCofinal a ∧
        simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          coneAt b (pullback.fst (simplicialOvercategoryProjection b ≫ t) (endpoint 0)) ≫ s =
          SSet.const (SSet.yonedaEquiv (b ≫ s)) := by
  let e := endpointSliceToOver s t b
  have : IsIso e := isIso_endpointSliceToOver s t b hb
  obtain ⟨a, ha, hea⟩ := exists_cofinalIdentity (b ≫ s)
  refine ⟨a ≫ inv e, ha.comp (isCofinal_of_isIso (inv e)), ?_⟩
  rw [← endpointSliceToOver_evaluation]
  have h := simplicialOvercategoryHomEquiv_naturality (b ≫ s) (a ≫ inv e) e
  change coneAt (b ≫ s) ((a ≫ inv e) ≫ e) = _ at h
  rw [← h, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact hea

private theorem constantRelativeCone {C O : SSet.{u}} [O.Quasicategory] (q : C ⟶ O) [InnerFibration q] (x : C _⦋0⦌) :
    HigherToposTheory.IsRelativeColimitDiagram (K := (Δ[0] : SSet.{u})) q (SSet.const x) := by
  apply (isRelativeColimitDiagram_pointCone_iff_isCocartesianEdge _ _).2
  rw [SSet.comp_const, isCocartesianEdge_iff_shared]
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_const q x

end

private noncomputable abbrev pullbackRestriction {U V X I : SSet.{u}}
    (uX : U ⟶ X) (vX : V ⟶ X) (i : I ⟶ X) (a : U ⟶ V)
    (ha : uX = a ≫ vX) : pullback uX i ⟶ pullback vX i :=
  pullback.lift (pullback.fst uX i ≫ a) (pullback.snd uX i)
    (by rw [Category.assoc, ← ha, pullback.condition])

private theorem trivialKanFibrations_restrictSquare
    {U V W Z X Y I J : SSet.{u}}
    {a : U ⟶ V} {b : U ⟶ W} {c : V ⟶ Z} {d : W ⟶ Z}
    (h : a ≫ c = b ≫ d)
    {uX : U ⟶ X} {vX : V ⟶ X} {wY : W ⟶ Y} {zY : Z ⟶ Y}
    {q : X ⟶ Y} {i : I ⟶ X} {j : J ⟶ Y} {r : I ⟶ J}
    (ha : uX = a ≫ vX) (hb : uX ≫ q = b ≫ wY)
    (hc : vX ≫ q = c ≫ zY) (hd : wY = d ≫ zY) (hr : i ≫ q = r ≫ j)
    (hfull : trivialKanFibrations (pullback.lift a b h))
    (h' : pullbackRestriction uX vX i a ha ≫
          pullback.map vX i zY j c r q hc hr =
        pullback.map uX i wY j b r q hb hr ≫
          pullbackRestriction wY zY j d hd) :
    trivialKanFibrations (pullback.lift _ _ h') := by
  let a' := pullbackRestriction uX vX i a ha
  let b' := pullback.map uX i wY j b r q hb hr
  let c' := pullback.map vX i zY j c r q hc hr
  let d' := pullbackRestriction wY zY j d hd
  let K := pullback c' d'
  let v : K ⟶ V := pullback.fst c' d' ≫ pullback.fst vX i
  let w : K ⟶ W := pullback.snd c' d' ≫ pullback.fst wY j
  let x : K ⟶ I := pullback.fst c' d' ≫ pullback.snd vX i
  have hvw : v ≫ c = w ≫ d := by
    simpa only [v, w, c', d', pullbackRestriction, pullback.map, Category.assoc, pullback.lift_fst]
      using congrArg (· ≫ pullback.fst zY j) (pullback.condition (f := c') (g := d'))
  have hx : x ≫ r = pullback.snd c' d' ≫ pullback.snd wY j := by
    simpa only [x, c', d', pullbackRestriction, pullback.map, Category.assoc, pullback.lift_snd]
      using congrArg (· ≫ pullback.snd zY j) (pullback.condition (f := c') (g := d'))
  have hvi : v ≫ vX = x ≫ i := by
    simp only [v, x, Category.assoc, pullback.condition]
  let forget := pullback.lift v w hvw
  let full := pullback.lift a b h
  let comp := pullback.lift a' b' h'
  have hcompL : comp ≫ pullback.fst c' d' = a' := pullback.lift_fst _ _ _
  have hcompR : comp ≫ pullback.snd c' d' = b' := pullback.lift_snd _ _ _
  have hsq : pullback.fst uX i ≫ full = comp ≫ forget := by
    apply pullback.hom_ext
    · rw [Category.assoc, show full ≫ pullback.fst c d = a from pullback.lift_fst _ _ _,
        Category.assoc, show forget ≫ pullback.fst c d = v from pullback.lift_fst _ _ _]
      change _ = comp ≫ pullback.fst c' d' ≫ pullback.fst vX i
      rw [← Category.assoc, hcompL]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, show full ≫ pullback.snd c d = b from pullback.lift_snd _ _ _,
        Category.assoc, show forget ≫ pullback.snd c d = w from pullback.lift_snd _ _ _]
      change _ = comp ≫ pullback.snd c' d' ≫ pullback.fst wY j
      rw [← Category.assoc, hcompR]
      exact (pullback.lift_fst _ _ _).symm
  refine trivialKanFibrations.of_isPullback
    (show IsPullback (pullback.fst uX i) comp full forget from ?_) hfull
  refine IsPullback.of_isLimit' ⟨hsq⟩ (PullbackCone.isLimitAux' _ ?_)
  intro S
  have hv : S.fst ≫ a = S.snd ≫ v := by
    simpa only [full, forget, Category.assoc, pullback.lift_fst]
      using congrArg (· ≫ pullback.fst c d) S.condition
  have hw : S.fst ≫ b = S.snd ≫ w := by
    simpa only [full, forget, Category.assoc, pullback.lift_snd]
      using congrArg (· ≫ pullback.snd c d) S.condition
  have hVertex : S.fst ≫ uX = (S.snd ≫ x) ≫ i := by
    rw [ha, ← Category.assoc, hv, Category.assoc, hvi, Category.assoc]
    rfl
  let l := pullback.lift S.fst (S.snd ≫ x) hVertex
  refine ⟨l, pullback.lift_fst _ _ _, ?_, ?_⟩
  · change l ≫ comp = S.snd
    apply pullback.hom_ext
    · rw [Category.assoc, show comp ≫ pullback.fst _ _ = a' from pullback.lift_fst _ _ _]
      apply pullback.hom_ext
      · simpa only [a', l, v, pullbackRestriction, Category.assoc, pullback.lift_fst,
          pullback.lift_fst_assoc] using hv
      · simp only [a', l, x, pullbackRestriction, Category.assoc, pullback.lift_snd]
        rfl
    · rw [Category.assoc, show comp ≫ pullback.snd _ _ = b' from pullback.lift_snd _ _ _]
      apply pullback.hom_ext
      · simpa only [b', l, w, pullback.map, Category.assoc, pullback.lift_fst,
          pullback.lift_fst_assoc] using hw
      · simpa only [b', l, pullback.map, Category.assoc, pullback.lift_snd,
          pullback.lift_snd_assoc] using congrArg (S.snd ≫ ·) hx
  · intro m hm₁ hm₂
    change m ≫ comp = S.snd at hm₂
    refine pullback.hom_ext (f := uX) (g := i) ?_ ?_
    · exact hm₁.trans (pullback.lift_fst _ _ _).symm
    · have hm := congrArg (· ≫ x) hm₂
      have he : comp ≫ x = pullback.snd uX i := by
        change comp ≫ pullback.fst c' d' ≫ pullback.snd vX i = _
        rw [← Category.assoc, hcompL]
        simp only [a', pullbackRestriction, pullback.lift_snd]
      simpa only [Category.assoc, he, l, pullback.lift_snd] using hm

/-- Higher Algebra, Definition 3.1.2.2. The constant correspondence uses the terminal
identity of the slice over the projected vertex. The identity fibration makes the
two vertical comparisons isomorphisms. -/
public theorem operadicLeftKanExtension : HASpec.operadicLeftKanExtension.{u} := by
  unfold HASpec.operadicLeftKanExtension
  intro inert active ρ inlProj inrProj isInfinityOperad inertEdge isOperadMap isOperadFibration
    actSub restrictAct one fiberToAct isWeakOperadicColimit IsConcatenation isOperadicColimit
    coneEdge isOperadFamily isOperadicLeftKan
  constructor
  · intro A C O _ _ _ rA r q _ _ _ hqFib F₀ hF₀
    dsimp (config := {zeta := false, zetaUnused := false, zetaHave := false})
      only [isOperadicLeftKan, isOperadicColimit, isWeakOperadicColimit]
    intro rM MAct FAct B hB kLeft kRight overCone G _ c
      qAct p₀ iC iO qOne hq cPBar cP oPBar oP cRes oRes cPostP cPostPBar ψ
    let D := (actSub (q ≫ r) : SSet.{u})
    let E := (actSub r : SSet.{u})
    let AAct := actSub rA
    have hrM : rM = fst A Δ[1] ≫ rA := CartesianMonoidalCategory.tensorHom_fst _ _
    let toA := restrictAct (fst A Δ[1]) hrM.symm
    have hToA : toA ≫ AAct.ι = MAct.ι ≫ fst A Δ[1] := rfl
    let time := MAct.ι ≫ (rA ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ snd _ _
    have htime : time = MAct.ι ≫ snd A Δ[1] := by
      dsimp only [time]
      rw [CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]
    have : IsIso (lift toA time) := by
      rw [htime]
      apply isIso_subcomplexProduct toA hToA
      intro n x hx θ
      change activeMaps ((rM.app (op ⦋1⦌) ((A ⊗ Δ[1]).map θ.op x)).map' 0 1)
      have he : rM.app (op ⦋1⦌) ((A ⊗ Δ[1]).map θ.op x) =
          rA.app (op ⦋1⦌) (A.map θ.op x.1) := by
        rw [hrM]
        rfl
      rw [he]
      exact hx θ
    have hBtime : (SSet.const B : Δ[0] ⟶ MAct) ≫ time = endpoint 1 := by
      rw [SSet.const_comp]
      exact congrArg SSet.const hB
    have hFAct : FAct = toA ≫ restrictAct F₀ hF₀.1 := by
      apply (cancel_mono (actSub (q ≫ r)).ι).1
      rw [Category.assoc, show restrictAct F₀ hF₀.1 ≫ (actSub (q ≫ r)).ι = AAct.ι ≫ F₀ from rfl,
        ← Category.assoc, hToA, Category.assoc]
      rfl
    have : InnerFibration AAct.ι := activeSub_innerFibration rA AAct (fun _ _ ↦ Iff.rfl)
    have : AAct.toSSet.Quasicategory := quasicategory_of_innerFibration AAct.ι
    have : InnerFibration (actSub (q ≫ r)).ι :=
      activeSub_innerFibration (q ≫ r) (actSub (q ≫ r)) (fun _ _ ↦ Iff.rfl)
    have : D.Quasicategory := quasicategory_of_innerFibration (actSub (q ≫ r)).ι
    have : InnerFibration (actSub r).ι :=
      activeSub_innerFibration r (actSub r) (fun _ _ ↦ Iff.rfl)
    have : E.Quasicategory := quasicategory_of_innerFibration (actSub r).ι
    have := SimplicialMap.IsCategoricalFibration.innerFibration hqFib.2
    have : InnerFibration qAct := by
      apply activeRestriction_innerFibration q qAct rfl
      intro n x hx θ
      change activeMaps ((r.app (op ⦋1⦌) (q.app (op ⦋1⦌) (C.map θ.op x))).map' 0 1)
      have he := NatTrans.naturality_apply q θ.op x
      exact he.symm ▸ hx θ
    let K := pullback kLeft kRight
    let x : simplicialRightCone K ⟶ simplicialRightCone (simplicialOvercategory (SSet.const B)) :=
      simplicialRightConeFunctor.map (pullback.fst kLeft kRight)
    let d : simplicialRightCone K ⟶ D := (x ≫ overCone ≫ FAct) ≫ lift (𝟙 D) (SSet.const c) ≫ G
    -- The identity in the projected slice selects a cofinal point of the actual comma shape.
    obtain ⟨a, ha, he⟩ := exists_cofinalEndpointSlicePoint toA time (SSet.const B) hBtime
    let f := restrictAct F₀ hF₀.1 ≫ lift (𝟙 D) (SSet.const c) ≫ G
    let e : simplicialRightCone K ⟶ (MAct : SSet.{u}) :=
      coneAt (SSet.const B) (pullback.fst kLeft kRight)
    have hs : x ≫ overCone = e := by
      have hh := simplicialOvercategoryHomEquiv_naturality (SSet.const B)
        (pullback.fst kLeft kRight) (𝟙 _)
      rw [Category.comp_id] at hh
      exact hh.symm
    have hd : d = e ≫ toA ≫ f := by
      dsimp only [d, f]
      rw [← Category.assoc x overCone FAct, Category.assoc, hs, hFAct]
      simp only [Category.assoc]
    let d' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D := d
    have heval : simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ d' =
        SSet.const (f.app (op ⦋0⦌) (SSet.yonedaEquiv ((SSet.const B : Δ[0] ⟶ MAct) ≫ toA))) := by
      let e' : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (MAct : SSet.{u}) := e
      have hd' : d' = e' ≫ toA ≫ f := hd
      have he' : simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          e' ≫ toA = _ := he
      rw [hd', ← Category.assoc _ toA f, ← Category.assoc, ← Category.assoc _ e' toA] at ⊢
      rw [← Category.assoc _ e' toA] at he'
      rw [he', SSet.const_comp]
    -- Check the full relative colimit before pulling it back to the arity-one fibers.
    have hFull : HigherToposTheory.IsRelativeColimitDiagram qAct d' := by
      apply (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
        qAct ha d').2
      rw [heval]
      exact constantRelativeCone qAct _
    let k := simplicialJoinInl K (Δ[0] : SSet.{u})
    let p₁ := k ≫ d'
    let q' : D ⟶ E := qAct
    have hc : k ≫ d' ≫ 𝟙 D = p₁ := by rw [Category.comp_id]
    have ho : k ≫ (d' ≫ q') ≫ 𝟙 E = p₁ ≫ q' := by rw [Category.comp_id, ← Category.assoc]
    let resC := simplicialUndercategoryChange (r := p₁) d' k (𝟙 D) hc
    let resO := simplicialUndercategoryChange (r := p₁ ≫ q') (d' ≫ q') k (𝟙 E) ho
    let postBar := simplicialUndercategoryChange (r := d' ≫ q') d' (𝟙 _) q' (Category.id_comp _)
    let post := simplicialUndercategoryChange (r := p₁ ≫ q') p₁ (𝟙 _) q' (Category.id_comp _)
    have hcomm : resC ≫ post = postBar ≫ resO := by
      dsimp only [resC, post, postBar, resO]
      rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
      congr 1
    have hRaw : trivialKanFibrations (pullback.lift resC postBar hcomm) := by
      have heq : simplicialUndercategoryRelativeComparison k d' q' =
          pullback.lift resC postBar hcomm := by
        refine pullback.hom_ext (f := post) (g := resO) ?_ ?_
        · exact (simplicialUndercategoryRelativeComparison_fst k d' q').trans
            (pullback.lift_fst _ _ _).symm
        · exact (simplicialUndercategoryRelativeComparison_snd k d' q').trans
            (pullback.lift_snd _ _ _).symm
      exact heq ▸ (show trivialKanFibrations (simplicialUndercategoryRelativeComparison k d' q')
        from hFull)
    have hresC : simplicialUndercategoryProjection d' = resC ≫ simplicialUndercategoryProjection p₁ :=
      (Category.comp_id _).symm.trans (simplicialUndercategoryChange_projection d' k (𝟙 D) hc).symm
    have hresO : simplicialUndercategoryProjection (d' ≫ q') =
        resO ≫ simplicialUndercategoryProjection (p₁ ≫ q') :=
      (Category.comp_id _).symm.trans (simplicialUndercategoryChange_projection (d' ≫ q') k (𝟙 E) ho).symm
    exact trivialKanFibrations_restrictSquare hcomm hresC
      (simplicialUndercategoryChange_projection _ _ _ _).symm
      (simplicialUndercategoryChange_projection _ _ _ _).symm hresO hq hRaw _
  · intro M O _ _ p r _ _ F hF
    dsimp (config := {zeta := false, zetaUnused := false, zetaHave := false})
      only [isOperadicLeftKan, isOperadicColimit, isWeakOperadicColimit]
    intro rM MAct FAct B hB kLeft kRight overCone G hG c
      qAct p₀ iC iO qOne hq cPBar cP oPBar oP cRes oRes cPostP cPostPBar ψ
    have : IsIso qAct :=
      isIso_subcomplexLiftIdentity (actSub (X := O)) (Category.id_comp r) qAct
        (by
          change (actSub (𝟙 O ≫ r)).ι ≫ 𝟙 O = _
          exact Category.comp_id _)
    have : IsIso qOne := isIso_identityFiber r _ _
    have : IsIso cPostP := isIso_restrictedPostcompose p₀ qAct iC iO qOne hq _
    have : IsIso cPostPBar := isIso_restrictedPostcompose _ qAct iC iO qOne hq _
    have : IsIso ψ := isIso_comparisonOfIso cRes oRes cPostPBar cPostP _
    exact trivialKanFibrations.of_isIso ψ

end HABook
