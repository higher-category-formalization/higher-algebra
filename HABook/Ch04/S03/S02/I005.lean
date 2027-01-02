module

public import HASpec.Ch04.S03.S02.I005
import HABook.Ch04.S03.S02.I001
import HigherAlgebra.Operad.LeftModuleOperads.PartialBifunctors
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra MonoidalCategory Opposite SSet
open HASpec.Bimodules
open HigherAlgebra.FinitePointed (Inclusion smashFunctor smashPair)
open HigherAlgebra.Operad (IsPartialBifunctor IsUniversalAlgebraFamily)
open HigherToposTheory (fullSubcategory mem_fullSubcategory_obj_zero nerveProdComparison
  nerveProdComparison_app range_le_fullSubcategory_of_vertices)
open scoped Simplicial

universe u

namespace HABook

/-- The finite pointed set of the pairing of `X` and `Y` consists of the pairs with at least one
module entry. It is a subset of the smash product of the finite pointed sets of `Y` and `X`. -/
private def pairIncl (Y : RMObj.{u}) (X : LMObj.{u}) :
    (prObj X Y).base ⟶ smashFunctor.obj (Y.base, X.base) :=
  ⟨fun x ↦ x.map fun k ↦ smashPair (⟨(prPair X Y k).2⟩, ⟨(prPair X Y k).1⟩), rfl⟩

private theorem pairIncl_injective (Y : RMObj.{u}) (X : LMObj.{u}) :
    Function.Injective (pairIncl Y X).toFun := by
  refine Option.map_injective fun k l h ↦ ?_
  have h' := Prod.mk.inj (smashPair.injective h)
  have h'' : prPair X Y k = prPair X Y l :=
    Prod.ext (congrArg ULift.down h'.2) (congrArg ULift.down h'.1)
  exact ULift.ext (Fin.ext (((nodup_prElems X Y).getElem_inj_iff).1 h''))

private theorem pairIncl_naturality {Y Y' : RMObj.{u}} {X X' : LMObj.{u}} (β : Y ⟶ Y')
    (α : X ⟶ X') : prBaseMap α β ≫ pairIncl Y' X' =
      pairIncl Y X ≫ smashFunctor.map (CategoryTheory.Prod.mkHom (rmForget.map β)
        (lmForget.map α)) := by
  refine Pointed.Hom.ext (funext fun x ↦ ?_)
  cases x with
  | none => rfl
  | some k =>
    refine Eq.trans ?_ (FinitePointed.smashFunctor_map_pair _ _ _ _).symm
    change (pairIncl Y' X').toFun ((prBaseMap α β).toFun (some k)) =
      (β.1.1.1.toFun (some ⟨(prPair X Y k).2⟩)).bind fun a ↦
        (α.1.1.1.toFun (some ⟨(prPair X Y k).1⟩)).map fun b ↦ smashPair (a, b)
    cases h : (prBaseMap α β).toFun (some k) with
    | some l =>
      obtain ⟨h₁, h₂⟩ := (prBaseMap_eq_some_iff α β k l).1 h
      rw [h₁, h₂]
      rfl
    | none =>
      cases h₂ : β.1.1.1.toFun (some ⟨(prPair X Y k).2⟩) with
      | none => rfl
      | some j =>
        cases h₁ : α.1.1.1.toFun (some ⟨(prPair X Y k).1⟩) with
        | none => rfl
        | some i =>
          have hmem : (i.down, j.down) ∈ prElems X' Y' := by
            rw [mem_prElems]
            exact ((mem_prElems X Y _).1 (prPair_mem X Y k)).imp
              (fun hX ↦ α.2.1 _ i hX h₁) fun hY ↦ β.2.1 _ j hY h₂
          have := (prBaseMap_eq_some_iff α β k (prIdx X' Y' _ hmem)).2
            ⟨by rw [h₁, prPair_prIdx], by rw [h₂, prPair_prIdx]⟩
          exact absurd (h.symm.trans this) (Option.some_ne_none _).symm

/-- The natural inclusion of the finite pointed set of the pairing into the smash product. -/
private def pairInclusion : RMObj.{u} × LMObj.{u} ⥤ Inclusion.{u} where
  obj Z := Inclusion.mk (pairIncl Z.1 Z.2) (pairIncl_injective Z.1 Z.2)
  map f := ObjectProperty.homMk (Arrow.homMk (u := prBaseMap f.2 f.1)
    (v := smashFunctor.map (CategoryTheory.Prod.mkHom (rmForget.map f.1) (lmForget.map f.2)))
    (pairIncl_naturality f.1 f.2))
  map_id Z := Inclusion.target.map_injective (smashFunctor.map_id (Z.1.base, Z.2.base))
  map_comp f g := Inclusion.target.map_injective (smashFunctor.map_comp
    (CategoryTheory.Prod.mkHom (rmForget.map f.1) (lmForget.map f.2))
    (CategoryTheory.Prod.mkHom (rmForget.map g.1) (lmForget.map g.2)))

private theorem nerveBifunctor_eq {A B C : Type u} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] (F : A × B ⥤ C) :
    nerveBifunctor F = nerveProdComparison A B ≫ nerveMap F := by
  refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact (congrArg (· ⋙ F) (nerveProdComparison_app A B d x)).symm

private theorem isPartialBifunctor_pairing : IsPartialBifunctor rmMap.{u} lmMap bmMap
    ((β_ RM LM).hom ≫ prMap) (nerveBifunctor pairInclusion) where
  comp_source := rfl
  comp_target := by
    rw [Operad.SmashPattern.baseMap, ← nerveBifunctor_eq]
    rfl
  isInertEdge α β hα hβ := by
    have := bimodulePairingConstruction.{u}.2.2.2.2.2 β α hβ hα
    rw [← Category.assoc, show lift α β ≫ (β_ RM LM).hom = lift β α by simp]
    exact this

private theorem lModTensorEval_eq {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    lModTensorEval q = LM.{u} ◁ (LModTensor q).ι ≫ lModBarEval q :=
  rfl

/-- The evaluation at a vertex is the map that defines the vertex. -/
private theorem lModBarEval_vertex {O : SSet.{u}} (q : O ⟶ BM.{u}) (v : (LModBar q) _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ LM) : lift e (SSet.const v) ≫ lModBarEval q =
      e ≫ lift (𝟙 LM.{u}) (stdSimplex.isTerminalObj₀.from LM.{u}) ≫ LModBarSimplex.map v := by
  have h₁ (g : (Δ[0] : SSet.{u}) ⟶ LModBar q) :
      LModBarSimplex.map (SSet.yonedaEquiv g) = LM ◁ g ≫ lModBarEval q := by
    have := congrArg (fun g' : {g' : Δ[0] ⟶ LModBar q // g' ≫ lModBarProj q = g ≫ lModBarProj q} ↦
      LModBarSimplex.map (SSet.yonedaEquiv g'.1)) ((lModBarHomEquiv q _).left_inv ⟨g, rfl⟩)
    refine this.symm.trans ?_
    change LM ◁ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 Δ[0])) ≫ LM ◁ g ≫ lModBarEval q = _
    rw [Equiv.symm_apply_apply, whiskerLeft_id, Category.id_comp]
  have h₂ := h₁ (SSet.yonedaEquiv.symm v)
  rw [Equiv.apply_symm_apply] at h₂
  rw [h₂, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ lModBarEval q) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · rw [lift_snd, Category.assoc, whiskerLeft_snd, SSet.yonedaEquiv_symm_zero, SSet.comp_const,
      SSet.comp_const]

/-- The left-module simplicial set is the universal family for the pairing. -/
private theorem isUniversalAlgebraFamily_lModTensor {O : SSet.{u}} (q : O ⟶ BM.{u}) :
    IsUniversalAlgebraFamily lmMap (q ≫ bmMap) ((β_ RM LM).hom ≫ prMap) q (lModTensorProj q)
      ((β_ _ LM).hom ≫ lModTensorEval q) where
  comp_eq := by
    rw [Category.assoc, lModTensorEval_proj, BraidedCategory.braiding_naturality_left_assoc]
  isInertEdge v β hβ := by
    have := (mem_fullSubcategory_obj_zero _ _).1 v.2 β hβ
    rw [lift_braiding_hom_assoc, lModTensorEval_eq, lift_whiskerLeft_assoc, SSet.const_comp]
    exact (congrArg (inertEdge (q ≫ bmMap)) (lModBarEval_vertex q v.1 β)).mpr this
  existsUnique {K} k F hF hF' := by
    let F' : {h : LM ⊗ K ⟶ O // h ≫ q = (LM ◁ k) ≫ prMap} := ⟨(β_ LM K).hom ≫ F, by
      rw [Category.assoc, hF, ← BraidedCategory.braiding_naturality_right_assoc,
        SymmetricCategory.symmetry_assoc]⟩
    let g := (lModBarHomEquiv q k).symm F'
    have hg : LM ◁ g.1 ≫ lModBarEval q = F'.1 :=
      congrArg Subtype.val ((lModBarHomEquiv q k).apply_symm_apply F')
    let h : K ⟶ (LModTensor q : SSet.{u}) := Subcomplex.lift g.1
      (range_le_fullSubcategory_of_vertices _ _ fun x e he ↦ by
        have h := hF' x e he
        refine (congrArg (inertEdge (q ≫ bmMap)) ?_).mp h
        refine Eq.trans ?_ (lModBarEval_vertex q (g.1.app _ x) e)
        rw [← SSet.const_comp, ← lift_whiskerLeft_assoc, hg, lift_braiding_hom_assoc])
    have hh : h ≫ (LModTensor q).ι = g.1 := rfl
    refine ⟨h, ⟨g.2, ?_⟩, fun h' ⟨h₁, h₂⟩ ↦ ?_⟩
    · rw [BraidedCategory.braiding_naturality_left_assoc, lModTensorEval_eq,
        ← whiskerLeft_comp_assoc, hh, hg, SymmetricCategory.symmetry_assoc]
    · apply (cancel_mono (LModTensor q).ι).1
      rw [hh]
      refine congrArg Subtype.val ((lModBarHomEquiv q k).injective
        (a₁ := ⟨h' ≫ (LModTensor q).ι, h₁⟩) (a₂ := g) (Subtype.ext ?_))
      refine Eq.trans ?_ hg.symm
      change LM ◁ (h' ≫ (LModTensor q).ι) ≫ lModBarEval q = (β_ LM K).hom ≫ F
      rw [← h₂, BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc,
        whiskerLeft_comp_assoc]
      rfl

/-- Higher Algebra, Proposition 4.3.2.5 (p. 542). The left-module simplicial set is a fibration of
∞-operads over `RM⊗` and its inert edges are tested at the objects of `LM`. If `q` is a coCartesian
fibration, then it is a coCartesian fibration, and the coCartesian edges are tested at the same
objects. -/
theorem leftModuleOperadFibration : HASpec.leftModuleOperadFibration.{u} := by
  intro O _ q hq
  obtain ⟨hl, hr, hb, -⟩ := bimodulePairingConstruction.{u}
  have hf := isPartialBifunctor_pairing.{u}
  have hE := isUniversalAlgebraFamily_lModTensor q
  obtain ⟨hA, hA', hπ⟩ := hf.exists_isOperadFibration hr hb hq.1 hq.2 hE
  -- An object of `LM⊗` over `⟨1⟩` is a vertex of the nerve.
  have key {P : ((Δ[1] : SSet.{u}) ⟶ O) → Prop}
      (α : (Δ[1] : SSet.{u}) ⟶ (LModTensor q : SSet.{u})) :
      (∀ x : LM.{u} _⦋0⦌, lmMap.app (op ⦋0⦌) x = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        P (lift α (SSet.const x) ≫ (β_ _ LM).hom ≫ lModTensorEval q)) ↔
      ∀ X : LMObj.{u}, X.base = FinitePointed.obj 1 →
        P (lift (SSet.const (nerveEquiv.symm X)) α ≫ lModTensorEval q) := by
    simp only [lift_braiding_hom_assoc]
    refine ⟨fun h X hX ↦ h _ (Quasicategory.nerveMap_app_mk₀_eq_iff.2 hX), fun h x hx ↦ ?_⟩
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    exact h X (Quasicategory.nerveMap_app_mk₀_eq_iff.1 hx)
  refine ⟨⟨hA, hA', hπ⟩, fun α ↦ ?_, fun hq' ↦ ⟨⟨hA, ?_, hA'⟩, fun α ↦ ?_⟩⟩
  · exact (hf.isInertEdge_iff hr hl hb hq.1 hq.2 hE α).trans (and_congr_right fun _ ↦ key α)
  · exact hf.isCocartesianFibration hr hb hq.1 hq.2 hq'.1 hE
  · exact (hf.isCocartesianEdge_iff hr hl hb hq.1 hq.2 hq'.1 hE α).trans (key α)

end HABook
