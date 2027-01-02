module

public import HASpec.Ch04.S08.S04.I003
import HigherAlgebra.Fibrations.ArrowProjections
import HigherAlgebra.FinitePointed.FiberList
import HigherAlgebra.Module.LeftModuleOperad
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.CocartesianInertEdges
import HigherAlgebra.Operad.DirectSumSplitting
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.EdgeTransportIdentity
import HigherAlgebra.Quasicategory.RestrictionOnHomotopyClasses
import HigherAlgebra.Quasicategory.SubcomplexEquivalences
import HigherAlgebra.RelativeTensor.BarUniversalProperty.UniversalProperty
import HigherAlgebra.SimplicialSet.ProductSplitting
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter7.CoproductHomotopyDimension

/-!
# Lemma 4.8.4.3: the universal property of the relative tensor product

The fibers of `ℳ^⊛ ×_{𝒞^⊛} 𝒩^⊛ → N(Δ)^op` are the products `ℳ × 𝒞^n × 𝒩`, and the transport functors
are given by the actions of `𝒞` and by its multiplication. So
`exists_colimitComparisonDatum_and_restrictsEquivalently_mu` gives the comparison datum and its
universal property. This file checks the hypotheses for the operads and for the cuts of the
specification.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra HigherAlgebra.Fibrations HigherAlgebra.RelativeTensor.BarUniversalProperty
open HigherAlgebra.FinitePointed (exists_fiber_rel_iff hom_one_ext isInert_of_eq_some)
open HigherAlgebra.Operad
open HigherAlgebra.Quasicategory (IsEdgeTransport exists_forall_areHomotopic_comp_id_iff
  exists_isCategoricalEquivalence_preimage_iff exists_isEdgeTransport quasicategory_strictFiber)
open HigherAlgebra.SimplicialSet (bijective_elim_last bijective_elim_zero exists_map_pi)
open HigherToposTheory (CarriesToColimits IsCocartesianEdge IsCocartesianFibration
  PreservesColimitsIndexedBy fullSubcategory_quasicategory
  isCocartesianFibration_iff_exists_isCocartesianEdge mem_fullSubcategory_obj)
open HigherToposTheory.CocartesianSliceExponentials (isCocartesianEdge_iff_of_isPullback)
open HigherToposTheory.ColimitPreservingBifunctors (PreservesColimitsSeparatelyIndexedBy)
open HigherToposTheory.FiniteLimitColimit (functorSubcategory)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open Ch04S08S04I001Helpers Ch04S08S04I002Helpers Ch04S08S04I003Helpers Ch04S08S04I010Helpers
open scoped Simplicial

universe u

namespace HABook

/-! ### The operads of the specification -/

private theorem isInertOperad_assoc : IsInertOperad AssocOperators.projection.{u} := by
  let F : AssociativeOperators.{u} ⥤ AssocOperators.{u} :=
    { obj A := ⟨A.1⟩
      map f := ⟨f.1, f.2⟩ }
  have : F.Full := ⟨fun f ↦ ⟨⟨f.1, f.2⟩, rfl⟩⟩
  have : F.Faithful := ⟨fun h ↦ Subtype.ext (congrArg (·.1) h)⟩
  exact .of_functor F ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      cases congrArg AssocOperators.base h
      exact Sigma.ext rfl (heq_of_eq (funext fun _ ↦ rfl)),
    fun A ↦ ⟨AssociativeOperators.of A.base, rfl⟩⟩ ⟨Operad.isInfinityOperad_associative,
      fun φ hφ ↦
        have : (F ⋙ AssocOperators.projection).IsStronglyCocartesian
            ((F ⋙ AssocOperators.projection).map φ) φ :=
          AssociativeOperators.isStronglyCocartesian_of_isInert φ hφ
        isCocartesianEdge_nerveMap _ φ⟩

private theorem isInertOperad_lm : IsInertOperad LMOperators.projection.{u} := by
  classical
  have hm {p : Prop} [Decidable p] : (if p then ModuleColor.mod.{u} else .alg) = .mod ↔ p := by
    split_ifs <;> simp [*]
  have ha {p : Prop} [Decidable p] : (if p then ModuleColor.mod.{u} else .alg) = .alg ↔ ¬p := by
    split_ifs <;> simp [*]
  have hval {X Y : AssociativeOperators.{u}} {f g : X ⟶ Y} (h : f = g) : f.1 = g.1 := h ▸ rfl
  let F : LeftModuleOperators.{u} ⥤ LMOperators.{u} :=
    { obj X := ⟨FiberOrderedOperators.toFinitePointed X.1, fun i ↦ if i ∈ X.2 then .mod else .alg⟩
      map {X Y} f := ⟨(FiberOrderedOperators.toAssociativeOperators.map f.1).1,
        (FiberOrderedOperators.toAssociativeOperators.map f.1).2, fun j ↦
          have h := (LeftModuleOperators.isOperation_iff f.1).1 f.2
          ⟨fun hj i hi ↦ ha.2 fun hi' ↦ ha.1 hj (h.1 i hi' j hi), fun hj ↦ by
            obtain ⟨i, hi, hij, hu, hm'⟩ := h.2 j (hm.1 hj)
            exact ⟨i, hij, hm.2 hi, fun i' h₁ h₂ ↦ hu i' (hm.1 h₂) h₁, hm'⟩⟩⟩
      map_id X := Subtype.ext (hval (FiberOrderedOperators.toAssociativeOperators.map_id X.1))
      map_comp f g := Subtype.ext
        (hval (FiberOrderedOperators.toAssociativeOperators.map_comp f.1 g.1)) }
  have : F.Full := ⟨fun {X Y} f ↦ by
    obtain ⟨g, hg⟩ := FiberOrderedOperators.toAssociativeOperators.map_surjective
      (X := X.1) (Y := Y.1) ⟨f.1, f.2.1⟩
    refine ⟨⟨g, (LeftModuleOperators.isOperation_iff g).2 ?_⟩, Subtype.ext (hval hg)⟩
    have hg' : FiberOrderedOperators.Hom.toAssociative g = ⟨f.1, f.2.1⟩ := hg
    change LeftModuleOperators.IsOperationRel _ _
      (FiberOrderedOperators.Hom.toAssociative g).1.1
      (FiberOrderedOperators.Hom.toAssociative g).1.2
    rw [hg']
    refine ⟨fun i hi j hj ↦ ?_, fun j hj ↦ ?_⟩
    · by_contra h
      exact ha.1 ((f.2.2 j).1 (ha.2 h) i hj) hi
    · obtain ⟨i, h₁, h₂, h₃, h₄⟩ := (f.2.2 j).2 (hm.2 hj)
      exact ⟨i, hm.1 h₂, h₁, fun i' h h' ↦ h₃ i' h' (hm.2 h), h₄⟩⟩
  have : F.Faithful := ⟨fun h ↦ Subtype.ext
    (FiberOrderedOperators.toAssociativeOperators.map_injective
      (Subtype.ext (congrArg (fun f ↦ f.1) h)))⟩
  refine .of_functor F ⟨fun X Y h ↦ ?_, fun A ↦ ⟨⟨⟨A.1.arity⟩, {i | A.2 i = .mod}⟩, ?_⟩⟩
    ⟨Operad.isInfinityOperad_leftModule, fun φ hφ ↦
      have : (F ⋙ LMOperators.projection).IsStronglyCocartesian
          ((F ⋙ LMOperators.projection).map φ) φ :=
        LeftModuleOperators.isStronglyCocartesian_of_isInert φ hφ
      isCocartesianEdge_nerveMap _ φ⟩
  · obtain ⟨⟨n⟩, T⟩ := X
    obtain ⟨⟨m⟩, T'⟩ := Y
    obtain rfl : n = m := congrArg (fun A : LMOperators.{u} ↦ A.1.arity) h
    refine congrArg (Sigma.mk _) (Set.ext fun i ↦ ?_)
    exact hm.symm.trans ((iff_of_eq (congrArg (· = ModuleColor.mod)
      (congrFun (eq_of_heq (Sigma.mk.inj h).2) i))).trans hm)
  · refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_))
    cases h : A.2 i with
    | alg => exact ite_eq_right fun hi : A.2 i = .mod ↦ by cases h.symm.trans hi
    | mod => exact ite_eq_left (show A.2 i = .mod from h)

private theorem isInertOperad_rm : IsInertOperad RMOperators.projection.{u} := by
  have hr {M N : FinitePointed.{u}} {α : M ⟶ N} {le} (h : IsFiberwiseOrder α le) :
      IsFiberwiseOrder α fun a b ↦ le b a :=
    ⟨fun a b hab ↦ (h.1 b a hab).imp fun _ h ↦ ⟨h.2, h.1⟩, h.2.1,
      fun a b c h₁ h₂ ↦ h.2.2.1 c b a h₂ h₁, fun a b h₁ h₂ ↦ h.2.2.2.1 a b h₂ h₁,
      fun a b j ha hb ↦ h.2.2.2.2 b a j hb ha⟩
  let F : LMOperators.{u} ⥤ RMOperators.{u} :=
    { obj A := A
      map f := ⟨(f.1.1, fun a b ↦ f.1.2 b a), hr f.2.1, f.2.2⟩
      map_id A := RMOperators.hom_ext rfl fun a b ↦ eq_comm
      map_comp f g := RMOperators.hom_ext rfl fun a b ↦
        ⟨fun ⟨i, j, h₁, h₂, h, h'⟩ ↦ ⟨j, i, h₂, h₁, h, fun e ↦ h' e.symm⟩,
          fun ⟨i, j, h₁, h₂, h, h'⟩ ↦ ⟨j, i, h₂, h₁, h, fun e ↦ h' e.symm⟩⟩ }
  have : F.Full := ⟨fun f ↦ ⟨⟨(f.1.1, fun a b ↦ f.1.2 b a), hr f.2.1, f.2.2⟩, rfl⟩⟩
  have : F.Faithful := ⟨fun h ↦ LMOperators.hom_ext (congrArg (·.1.1) h)
    fun a b ↦ iff_of_eq (congrArg (fun f ↦ f.1.2 b a) h)⟩
  exact .of_functor F Function.bijective_id isInertOperad_lm

/-! ### Direct sums in the operads of the specification -/

private theorem ρFin_eq_ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) :
    ρFin N i = FinitePointed.ρ N i := by
  apply Pointed.Hom.ext
  funext x
  cases x <;> rfl

private theorem ρFin_eq_some {N : FinitePointed.{u}} {i k : ULift.{u} (Fin N.arity)} {j} :
    (ρFin N i).toFun (some k) = some j ↔ k = i := by
  refine ⟨fun h ↦ by by_contra hne; simp [ρFin, hne] at h, ?_⟩
  rintro rfl
  simp only [ρFin, ↓reduceIte]
  exact congrArg some (ULift.ext (Subsingleton.elim (α := Fin 1) _ _))

private theorem isInertFin_ρFin (N : FinitePointed.{u}) (i) : isInertFin (ρFin N i) :=
  ρFin_eq_ρ N i ▸ FinitePointed.isInert_ρ N i

/-- The projection of an object of `LM^⊗` to one of its colors. -/
private def lmProj (A : LMOperators.{u}) (i) {c : ModuleColor.{u}} (h : A.2 i = c) :
    A ⟶ (⟨.obj 1, fun _ ↦ c⟩ : LMOperators.{u}) :=
  ⟨(ρFin A.1 i, fun a b ↦ a = i ∧ b = i), (cutFactorProj A.1.arity i).2, fun _ ↦
    ⟨fun h' _ ha ↦ ρFin_eq_some.1 ha ▸ h.trans h', fun h' ↦ ⟨i, ρFin_eq_some.2 rfl, h.trans h',
      fun _ ha _ ↦ ρFin_eq_some.1 ha, fun _ ha ↦ ⟨ρFin_eq_some.1 ha, rfl⟩⟩⟩⟩

/-- The projection of an object of `RM^⊗` to one of its colors. -/
private def rmProj (A : RMOperators.{u}) (i) {c : ModuleColor.{u}} (h : A.2 i = c) :
    A ⟶ (⟨.obj 1, fun _ ↦ c⟩ : RMOperators.{u}) :=
  ⟨(ρFin A.1 i, fun a b ↦ a = i ∧ b = i), (cutFactorProj A.1.arity i).2, fun _ ↦
    ⟨fun h' _ ha ↦ ρFin_eq_some.1 ha ▸ h.trans h', fun h' ↦ ⟨i, ρFin_eq_some.2 rfl, h.trans h',
      fun _ ha _ ↦ ρFin_eq_some.1 ha, fun _ ha ↦ ⟨rfl, ρFin_eq_some.1 ha⟩⟩⟩⟩

private theorem isDirectSum_lm (A : LMOperators.{u}) {c : _ → ModuleColor.{u}}
    (h : ∀ i, A.2 i = c i) : IsDirectSum (N := A.1) lmNerveProj
      (fun i ↦ ComposableArrows.mk₀ (⟨.obj 1, fun _ ↦ c i⟩ : LMOperators.{u}))
      (ComposableArrows.mk₀ A) fun i ↦ nerve.edgeMk (lmProj A i (h i)) :=
  isInertOperad_lm.isDirectSum (a := A) _ (fun i ↦ congrArg _ (ρFin_eq_ρ _ i))
    (isInertFin_ρFin _)

private theorem isDirectSum_rm (A : RMOperators.{u}) {c : _ → ModuleColor.{u}}
    (h : ∀ i, A.2 i = c i) : IsDirectSum (N := A.1) rmNerveProj
      (fun i ↦ ComposableArrows.mk₀ (⟨.obj 1, fun _ ↦ c i⟩ : RMOperators.{u}))
      (ComposableArrows.mk₀ A) fun i ↦ nerve.edgeMk (rmProj A i (h i)) :=
  isInertOperad_rm.isDirectSum (a := A) _ (fun i ↦ congrArg _ (ρFin_eq_ρ _ i))
    (isInertFin_ρFin _)

private theorem isDirectSum_cut (n : ℕ) : IsDirectSum (N := .obj n) assocNerveProj.{u}
    (fun _ ↦ ComposableArrows.mk₀ (AssocOperators.of (.obj 1)))
    (ComposableArrows.mk₀ (AssocOperators.of (.obj n))) fun i ↦ nerve.edgeMk (cutFactorProj n i) :=
  isInertOperad_assoc.isDirectSum (a := .of (.obj n)) _ (fun i ↦ congrArg _ (ρFin_eq_ρ _ i))
    (isInertFin_ρFin _)

/-! ### Cuts -/

/-- The elements of the source of `M ⟶ N` that are sent to `i`, for a composite with `ρFin N i`. -/
private theorem comp_ρFin_eq_some {M N : FinitePointed.{u}} (f : M ⟶ N) (i) (a) {j} :
    (ρFin N i).toFun (f.toFun (some a)) = some j ↔ f.toFun (some a) = some i := by
  cases h : f.toFun (some a) with
  | none => exact ⟨fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
  | some k => exact ρFin_eq_some.trans ⟨fun h ↦ congrArg some h, Option.some.inj⟩

private theorem cut_comp {l k : ℕ} (f : ⦋l⦌ ⟶ ⦋k⦌) (i : ULift.{u} (Fin l))
    {g : AssocOperators.of (.obj k) ⟶ AssocOperators.of (.obj 1)}
    (h : ∀ a, g.1.1.toFun (some a) = some ⟨0⟩ ↔ cutInGap f a.down.1 i.down)
    (h' : ∀ a b, g.1.2 a b ↔ cutInGap f a.down.1 i.down ∧ cutInGap f b.down.1 i.down ∧
      a.down.1 ≤ b.down.1) :
    cutFunctor.map (AsSmall.up.map f.op) ≫ cutFactorProj l i = g :=
  AssocOperators.hom_ext (hom_one_ext fun a ↦ (comp_ρFin_eq_some (cutMapFun f) i a).trans
    ((cutMapFun_eq_some f a i).trans (h a).symm)) fun a b ↦
    (exists_fiber_rel_iff (f := cutMapFun f)).trans
      (((cutMapFun_eq_some f a i).and ((cutMapFun_eq_some f b i).and .rfl)).trans (h' a b).symm)

private theorem rcut_comp {l k : ℕ} (f : ⦋l⦌ ⟶ ⦋k⦌) {g : rcutObj.{u} ⦋k⦌ ⟶ RMOperators.modObj}
    (h : ∀ a, g.1.1.toFun (some a) = some ⟨0⟩ ↔ a.down.1 ≤ (f.toOrderHom 0).1)
    (h' : ∀ a b, g.1.2 a b ↔ a.down.1 ≤ (f.toOrderHom 0).1 ∧ b.down.1 ≤ (f.toOrderHom 0).1 ∧
      a.down.1 ≤ b.down.1) :
    rcutFunctor.map (AsSmall.up.map f.op) ≫ rcutModProj l = g :=
  have hf (a : ULift.{u} (Fin (k + 1))) : (rcutMapFun f).toFun (some a) = some ⟨0⟩ ↔
      a.down.1 ≤ (f.toOrderHom 0).1 := (rcutMapFun_eq_some f a ⟨0⟩).trans (by simp [rcutInGap])
  RMOperators.hom_ext (hom_one_ext fun a ↦ (comp_ρFin_eq_some (rcutMapFun f) ⟨0⟩ a).trans
    ((hf a).trans (h a).symm)) fun a b ↦ (exists_fiber_rel_iff (f := rcutMapFun f)).trans
      (((hf a).and ((hf b).and .rfl)).trans (h' a b).symm)

private theorem lcut_comp {l k : ℕ} (f : ⦋l⦌ ⟶ ⦋k⦌) {g : lcutObj.{u} ⦋k⦌ ⟶ LMOperators.modObj}
    (h : ∀ a, g.1.1.toFun (some a) = some ⟨0⟩ ↔ (f.toOrderHom (Fin.last l)).1 ≤ a.down.1)
    (h' : ∀ a b, g.1.2 a b ↔ (f.toOrderHom (Fin.last l)).1 ≤ a.down.1 ∧
      (f.toOrderHom (Fin.last l)).1 ≤ b.down.1 ∧ a.down.1 ≤ b.down.1) :
    lcutFunctor.map (AsSmall.up.map f.op) ≫ lcutModProj l = g :=
  have hf (a : ULift.{u} (Fin (k + 1))) : (lcutMapFun f).toFun (some a) = some ⟨Fin.last l⟩ ↔
      (f.toOrderHom (Fin.last l)).1 ≤ a.down.1 :=
    (lcutMapFun_eq_some f a ⟨Fin.last l⟩).trans (by simp [lcutInGap])
  LMOperators.hom_ext (hom_one_ext fun a ↦
    (comp_ρFin_eq_some (lcutMapFun f) ⟨Fin.last l⟩ a).trans
    ((hf a).trans (h a).symm)) fun a b ↦ (exists_fiber_rel_iff (f := lcutMapFun f)).trans
      (((hf a).and ((hf b).and .rfl)).trans (h' a b).symm)

private theorem ulift_fin_ext {n : ℕ} {a b : ULift.{u} (Fin n)} : a = b ↔ a.down.1 = b.down.1 :=
  ULift.ext_iff.trans Fin.ext_iff

private theorem rcut_first (n : ℕ) : rcutFunctor.{u}.map (AsSmall.up.map (vertexMap 0).op) ≫
    rcutModProj 0 = rcutModProj n :=
  have hl (a : ULift.{u} (Fin (n + 1))) : a = ⟨0⟩ ↔ a.down.1 ≤ 0 :=
    ulift_fin_ext.trans Nat.le_zero.symm
  rcut_comp (vertexMap 0) (fun a ↦ ρFin_eq_some.trans (hl a)) fun a b ↦
    ⟨fun ⟨h, h'⟩ ↦ ⟨(hl a).1 h, (hl b).1 h', (h.trans h'.symm) ▸ le_rfl⟩,
      fun ⟨h, h', _⟩ ↦ ⟨(hl a).2 h, (hl b).2 h'⟩⟩

private theorem rcut_second : rcutFunctor.{u}.map (AsSmall.up.map (vertexMap (1 : Fin 2)).op) ≫
    rcutModProj 0 = rmActMul :=
  rcut_comp (vertexMap 1) (fun a ↦ ⟨fun _ ↦ Nat.le_of_lt_succ a.down.2, fun _ ↦ rfl⟩)
    fun a b ↦ ⟨fun h ↦ ⟨Nat.le_of_lt_succ a.down.2, Nat.le_of_lt_succ b.down.2, h⟩, fun h ↦ h.2.2⟩

private theorem lcut_last (n : ℕ) : lcutFunctor.{u}.map
    (AsSmall.up.map (vertexMap (Fin.last n)).op) ≫ lcutModProj 0 = lcutModProj n :=
  have hl (a : ULift.{u} (Fin (n + 1))) : a = ⟨Fin.last n⟩ ↔ n ≤ a.down.1 :=
    ulift_fin_ext.trans ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (Nat.le_of_lt_succ a.down.2) h⟩
  lcut_comp (vertexMap (Fin.last n)) (fun a ↦ ρFin_eq_some.trans (hl a)) fun a b ↦
    ⟨fun ⟨h, h'⟩ ↦ ⟨(hl a).1 h, (hl b).1 h', (h.trans h'.symm) ▸ le_rfl⟩,
      fun ⟨h, h', _⟩ ↦ ⟨(hl a).2 h, (hl b).2 h'⟩⟩

/-- The identity of `⟨2⟩` as a morphism from `LCut([1])` to the pair `(a, m)`. -/
private def lcutToPair : lcutObj.{u} ⦋1⦌ ⟶ LMOperators.actPair :=
  have h (i : ULift.{u} (Fin 2)) : (lcutObj.{u} ⦋1⦌).2 i = LMOperators.actPair.2 i := by
    obtain ⟨i⟩ := i
    fin_cases i <;> rfl
  ⟨(𝟙 _, fun a b ↦ a = b), isFiberwiseOrder_id _, fun j ↦
    ⟨fun hj _ hi ↦ Option.some.inj hi ▸ (h j).trans hj, fun hj ↦ ⟨j, rfl, (h j).trans hj,
      fun _ hi _ ↦ Option.some.inj hi, fun _ hi ↦ Option.some.inj hi⟩⟩⟩

private theorem lcut_first : lcutFunctor.{u}.map (AsSmall.up.map (vertexMap (0 : Fin 2)).op) ≫
    lcutModProj 0 = lcutToPair ≫ LMOperators.actMul :=
  lcut_comp (vertexMap 0) (fun a ↦ ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ rfl⟩)
    fun a b ↦ ⟨fun ⟨_, _, h₁, h₂, h, _⟩ ↦ ⟨Nat.zero_le _, Nat.zero_le _, by
      cases h₁; cases h₂; exact h⟩, fun h ↦ ⟨a, b, rfl, rfl, h.2.2, id⟩⟩

private theorem lcutToPair_comp : lcutToPair.{u} ≫ LMOperators.actProj ⟨1⟩ = lcutModProj 1 :=
  LMOperators.hom_ext rfl fun a b ↦ ⟨fun ⟨_, _, h₁, h₂, h, _⟩ ↦ by
    cases h₁; cases h₂; exact h, fun h ↦ ⟨a, b, rfl, rfl, h, fun h' ↦ h'⟩⟩

private theorem cut_mkOfSucc {n : ℕ} (j : Fin n) : cutFunctor.{u}.map
    (AsSmall.up.map (SimplexCategory.mkOfSucc j).op) ≫ cutFactorProj 1 ⟨0⟩ =
      cutFactorProj n ⟨j⟩ :=
  have hj (a : ULift.{u} (Fin n)) : a = ⟨j⟩ ↔
      cutInGap (SimplexCategory.mkOfSucc j) a.down.1 (0 : Fin 1) := by
    change _ ↔ j.1 ≤ a.down.1 ∧ a.down.1 < j.1 + 1
    rw [ulift_fin_ext]
    exact ⟨fun h ↦ ⟨h.ge, h.trans_lt (Nat.lt_succ_self _)⟩, fun h ↦
      le_antisymm (Nat.le_of_lt_succ h.2) h.1⟩
  cut_comp (SimplexCategory.mkOfSucc j) ⟨0⟩ (fun a ↦ ρFin_eq_some.trans (hj a)) fun a b ↦
    ⟨fun ⟨h, h'⟩ ↦ ⟨(hj a).1 h, (hj b).1 h', (h.trans h'.symm) ▸ le_rfl⟩,
      fun ⟨h, h', _⟩ ↦ ⟨(hj a).2 h, (hj b).2 h'⟩⟩

private theorem cut_δ_one : cutFunctor.{u}.map (AsSmall.up.map (SimplexCategory.δ (1 : Fin 3)).op) ≫
    cutFactorProj 1 ⟨0⟩ = lmToAssoc.map LMOperators.algMul :=
  have hj (a : ULift.{u} (Fin 2)) : cutInGap (SimplexCategory.δ (1 : Fin 3)) a.down.1 (0 : Fin 1) :=
    ⟨Nat.zero_le _, a.down.2⟩
  cut_comp (SimplexCategory.δ (1 : Fin 3)) ⟨0⟩ (fun a ↦ ⟨fun _ ↦ hj a, fun _ ↦ rfl⟩) fun a b ↦
    ⟨fun h ↦ ⟨hj a, hj b, h⟩, fun h ↦ h.2.2⟩

/-! ### The projections of the cuts -/

private theorem rGamma_eq_some {n : ℕ} {a : ULift.{u} (Fin (n + 1))} {k : ULift.{u} (Fin n)} :
    (rGammaComponentFun ⦋n⦌).toFun (some a) = some k ↔ a = ⟨k.down.succ⟩ := by
  rw [ulift_fin_ext, Fin.val_succ]
  by_cases h : a.down.1 = 0
  · simp only [rGammaComponentFun, h, ↓reduceDIte]
    exact ⟨fun h ↦ (by cases h), fun h' ↦ (Nat.succ_ne_zero _ h'.symm).elim⟩
  · simp only [rGammaComponentFun, h, ↓reduceDIte]
    exact (Option.some_inj.trans ulift_fin_ext).trans (by change _ - 1 = _ ↔ _; omega)

private theorem rGamma_comp (n : ℕ) (k : ULift.{u} (Fin n)) {c} (h h') : rGammaComponent ⦋n⦌ ≫
    rmProj (RMOperators.ofAssoc.obj (.of (.obj n))) k (c := c) h =
      rmProj (rcutObj ⦋n⦌) ⟨k.down.succ⟩ h' :=
  RMOperators.hom_ext (hom_one_ext fun a ↦
    ((comp_ρFin_eq_some (rGammaComponentFun ⦋n⦌) k a).trans rGamma_eq_some).trans
      ρFin_eq_some.symm) fun _ _ ↦ ⟨fun ⟨_, _, h₁, h₂, ⟨h, h'⟩, _⟩ ↦
        ⟨rGamma_eq_some.1 (h ▸ h₁), rGamma_eq_some.1 (h' ▸ h₂)⟩, fun ⟨h, h'⟩ ↦
          ⟨k, k, rGamma_eq_some.2 h, rGamma_eq_some.2 h', ⟨rfl, rfl⟩, fun _ ↦
            ⟨h.trans h'.symm, h ▸ Nat.succ_ne_zero _⟩⟩⟩

private theorem rGamma_one : rGammaComponent.{u} ⦋1⦌ = rmActProj ⟨1⟩ :=
  RMOperators.hom_ext (hom_one_ext fun _ ↦ rGamma_eq_some.trans ρFin_eq_some.symm) fun a b ↦ by
    change a = b ∧ a.down.1 ≠ 0 ↔ a = ⟨1⟩ ∧ b = ⟨1⟩
    simp only [ulift_fin_ext, Fin.val_one]
    omega

private theorem gamma_eq_some {n : ℕ} {a : ULift.{u} (Fin (n + 1))} {k : ULift.{u} (Fin n)} :
    (gammaComponentFun ⦋n⦌).toFun (some a) = some k ↔ a = ⟨k.down.castSucc⟩ := by
  rw [ulift_fin_ext, Fin.val_castSucc]
  by_cases h : a.down.1 < n
  · simp only [gammaComponentFun, h, ↓reduceDIte]
    exact Option.some_inj.trans ulift_fin_ext
  · simp only [gammaComponentFun, h, ↓reduceDIte]
    exact ⟨fun h ↦ (by cases h), fun h' ↦ (h (h'.trans_lt k.down.2)).elim⟩

private theorem gamma_comp (n : ℕ) (k : ULift.{u} (Fin n)) {c} (h h') : gammaComponent ⦋n⦌ ≫
    lmProj (LMOperators.ofAssoc.obj (.of (.obj n))) k (c := c) h =
      lmProj (lcutObj ⦋n⦌) ⟨k.down.castSucc⟩ h' :=
  LMOperators.hom_ext (hom_one_ext fun a ↦
    ((comp_ρFin_eq_some (gammaComponentFun ⦋n⦌) k a).trans gamma_eq_some).trans
      ρFin_eq_some.symm) fun _ _ ↦ ⟨fun ⟨_, _, h₁, h₂, ⟨h, h'⟩, _⟩ ↦
        ⟨gamma_eq_some.1 (h ▸ h₁), gamma_eq_some.1 (h' ▸ h₂)⟩, fun ⟨h, h'⟩ ↦
          ⟨k, k, gamma_eq_some.2 h, gamma_eq_some.2 h', ⟨rfl, rfl⟩, fun _ ↦
            ⟨h.trans h'.symm, h ▸ k.down.2⟩⟩⟩

private theorem gamma_one : gammaComponent.{u} ⦋1⦌ = lcutToPair ≫ LMOperators.actProj ⟨0⟩ :=
  LMOperators.hom_ext (hom_one_ext fun _ ↦ gamma_eq_some.trans ρFin_eq_some.symm) fun a b ↦ by
    have : a.down.1 < 2 := a.down.2
    refine Iff.trans (?_ : a = b ∧ a.down.1 < 1 ↔ a = ⟨0⟩ ∧ b = ⟨0⟩)
      ⟨fun h ↦ ⟨a, b, rfl, rfl, h, fun h' ↦ h'⟩, fun ⟨_, _, h₁, h₂, h, _⟩ ↦ by
        cases h₁; cases h₂; exact h⟩
    simp only [ulift_fin_ext, Fin.val_zero]
    omega

/-! ### Simplicial sets of inert arrows -/

private theorem const_comp_rGammaNerve (n : ℕ) :
    lift (SSet.const (deltaOpVertex n)) (𝟙 (Δ[1] : SSet.{u})) ≫ rGammaNerve =
      SSet.yonedaEquiv.symm (nerve.edgeMk (rGammaComponent ⦋n⦌)).edge := by
  refine SSet.yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply]
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact (congrArg (· ≫ rGammaComponent ⦋n⦌) (rcutFunctor.map_id _)).trans
    (congrArg (𝟙 _ ≫ ·) (Category.comp_id (rGammaComponent ⦋n⦌)).symm)

private theorem const_comp_gammaNerve (n : ℕ) :
    lift (SSet.const (deltaOpVertex n)) (𝟙 (Δ[1] : SSet.{u})) ≫ gammaNerve =
      SSet.yonedaEquiv.symm (nerve.edgeMk (gammaComponent ⦋n⦌)).edge := by
  refine SSet.yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply]
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact (congrArg (· ≫ gammaComponent ⦋n⦌) (lcutFunctor.map_id _)).trans
    (congrArg (𝟙 _ ≫ ·) (Category.comp_id (gammaComponent ⦋n⦌)).symm)

private theorem eq_deltaOpVertex (s : deltaOpNerve.{u} _⦋0⦌) : ∃ n, s = deltaOpVertex n := by
  obtain ⟨⟨⟨n⟩⟩, rfl⟩ := nerveEquiv.symm.surjective s
  exact ⟨n.len, rfl⟩

private theorem eq_const (T : SSet.{u}) {X : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ X) :
    stdSimplex.isTerminalObj₀.from T ≫ v = SSet.const (SSet.yonedaEquiv v) := by
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from T)]
  exact congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm)

/-- Let `γ` be a natural transformation with inert components. Then an edge over the component of
`γ` at a vertex of `b` is inert if and only if it is coCartesian. -/
private theorem isInertEdge_iff_const {A : Type u} [SmallCategory A]
    {P : A ⥤ FinitePointed.{u}} (h : IsInertOperad P) {X : SSet.{u}} {q : X ⟶ nerve A}
    (hq : IsCocartesianFibration q) {γ : deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ nerve A}
    {a b : ℕ → A} (φ : ∀ n, a n ⟶ b n) (hφ : ∀ n, isInertFin (P.map (φ n)))
    (hγ : ∀ n, lift (SSet.const (deltaOpVertex n)) (𝟙 (Δ[1] : SSet.{u})) ≫ γ =
      SSet.yonedaEquiv.symm (nerve.edgeMk (φ n)).edge)
    {T : SSet.{u}} {β : T ⟶ deltaOpNerve.{u}} {k : T ⊗ (Δ[1] : SSet.{u}) ⟶ X}
    (w : k ≫ q = β ▷ _ ≫ γ) (v : (Δ[0] : SSet.{u}) ⟶ T) :
    IsInertEdge (q ≫ nerveMap P) (lift (stdSimplex.isTerminalObj₀.from _ ≫ v) (𝟙 _) ≫ k) ↔
      IsCocartesianEdge q (lift (SSet.const (SSet.yonedaEquiv v)) (𝟙 _) ≫ k) := by
  rw [eq_const]
  obtain ⟨m, hm⟩ := eq_deltaOpVertex (β.app _ (SSet.yonedaEquiv v))
  refine h.exists_isInert_and_isCocartesianEdge_iff hq (φ m) (hφ m) ?_
  rw [← hγ, ← hm, Category.assoc, w, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

/-! ### Tensor functors -/

private theorem isInfinityOperad_of_spec {X : SSet.{u}} [X.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} (h : IsInfinityOperad X p) : Operad.IsInfinityOperad p :=
  ⟨h.1, h.2.1, h.2.2⟩

private theorem isEdgeTransport_iff {X O : SSet.{u}} {p : X ⟶ O} {s t : O _⦋0⦌} {g : Edge s t} {F} :
    Ch04S08S04I002Helpers.IsEdgeTransport p g F ↔ ∃ H, IsEdgeTransport p g F H :=
  ⟨fun ⟨H, h₁, h₂, h₃, h₄⟩ ↦ ⟨H, h₁, h₂, h₃, h₄⟩, fun ⟨H, h⟩ ↦ ⟨H, h.1, h.2, h.3, h.4⟩⟩

private theorem isTensorFunctor_iff {X O : SSet.{u}} {p : X ⟶ O} {J : Type u} {s t : O _⦋0⦌}
    {s' : J → O _⦋0⦌} {g : ∀ j, Edge s (s' j)} {f : Edge s t} {G} :
    Ch04S08S04I002Helpers.IsTensorFunctor p g f G ↔ Operad.IsTensorFunctor p g f G := by
  delta Ch04S08S04I002Helpers.IsTensorFunctor Operad.IsTensorFunctor
  simp only [isEdgeTransport_iff]

/-- The tensor functors for the edge `e` preserve colimits separately in each variable. -/
private abbrev PreservesTensor (𝒦 : ObjectProperty SSet.{u}) {X O : SSet.{u}} (p : X ⟶ O)
    {s t : O _⦋0⦌} {s' : ULift.{u} (Fin 2) → O _⦋0⦌} (g : ∀ j, Edge s (s' j)) (e : Edge s t) :
    Prop :=
  ∀ P : (∏ᶜ fun j ↦ strictFiber p (s' j)) ⟶ strictFiber p t,
    Ch04S08S04I002Helpers.IsTensorFunctor p g e P →
      PreservesColimitsSeparatelyIndexedBy 𝒦 (pairToPi₂ ≫ P)

private theorem exists_pairing {X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O} (hr : Operad.IsInfinityOperad r)
    (hp : IsOperadCocartesianFibration r p) {s t : O _⦋0⦌} {s' : ULift.{u} (Fin 2) → O _⦋0⦌}
    {g : ∀ j, Edge s (s' j)} (hg : IsDirectSum (N := .obj 2) r s' s g) (e : Edge s t)
    {𝒦 : ObjectProperty SSet.{u}} (h𝒦 : PreservesTensor 𝒦 p g e) :
    ∃ A : strictFiber p (s' ⟨0⟩) ⊗ strictFiber p (s' ⟨1⟩) ⟶ strictFiber p t,
      PreservesColimitsSeparatelyIndexedBy 𝒦 A ∧ ∀ {B : SSet.{u}} {F : B ⟶ _} {G₀ G₁ G},
        IsPushforward p (g ⟨0⟩) F G₀ → IsPushforward p (g ⟨1⟩) F G₁ → IsPushforward p e F G →
          HigherToposTheory.AreHomotopic G (lift G₀ G₁ ≫ A) := by
  obtain ⟨P, hP⟩ := hr.exists_isTensorFunctor hp.1 (isInfinityOperad_of_spec hp.2) hg e
  exact ⟨_, h𝒦 P (isTensorFunctor_iff.2 hP), fun h₀ h₁ h ↦
    areHomotopic_lift_comp_of_isTensorFunctor hp.1 hP (Limits.Pi.lift_comp_π _ _)
      (Limits.Pi.lift_comp_π _ _) h₀ h₁ h⟩

/-! ### The bar fibration -/

/-- A monoidal ∞-category with a right-tensored and a left-tensored ∞-category. -/
private structure BarData where
  {C M N : SSet.{u}}
  [qC : C.Quasicategory]
  [qM : M.Quasicategory]
  [qN : N.Quasicategory]
  (p : C ⟶ assocNerve.{u})
  (hp : IsOperadCocartesianFibration assocNerveProj p)
  (q : M ⟶ rmNerve.{u})
  (hq : IsOperadCocartesianFibration rmNerveProj q)
  (π : pullback q inclAssocRM ⟶ C)
  (hπ : π ≫ p = pullback.snd _ _)
  (hπ' : IsTrivialKanFibration π)
  (q' : N ⟶ lmNerve.{u})
  (hq' : IsOperadCocartesianFibration lmNerveProj q')
  (π' : pullback q' inclAssocLM ⟶ C)
  (hπN : π' ≫ p = pullback.snd _ _)
  (hπN' : IsTrivialKanFibration π')

namespace BarData

attribute [instance] qC qM qN

variable (D : BarData.{u})

/-- The bar fibration. -/
private noncomputable abbrev bar : barTotal D.q D.π D.hπ D.q' D.π' D.hπN ⟶ deltaOpNerve.{u} :=
  barProj D.q D.π D.hπ D.q' D.π' D.hπN

private theorem right : IsArrowProjection D.q inclAssocRM D.π D.p cutNerve rGammaNerve
    (rCircAtZero D.q) (rCircToCCircVia D.q D.π D.hπ) := by
  have key {n : SimplexCategory} {b : (stdSimplex.obj n : SSet.{u}) ⟶ deltaOpNerve} {h}
      (w : h ≫ D.q = b ▷ _ ≫ rGammaNerve) := isInertEdge_iff_const isInertOperad_rm D.hq.1
    (fun n ↦ rGammaComponent ⦋n⦌) (fun _ ↦ isInert_of_eq_some fun _ _ ↦ rGamma_eq_some)
    const_comp_rGammaNerve w
  refine .of_simplices (fun z ↦ z.1.base) (fun z ↦ z.1.hom) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun z ↦ z.1.over_rgamma) (fun z v ↦ ?_)
    (fun _ _ h h' ↦ Subtype.ext (RCircAmbientSimplex.ext h h'))
    (fun b h w hc ↦ ⟨⟨⟨b, h, w⟩, fun v ↦ (key w v).2 (hc _)⟩, rfl, rfl⟩)
    (fun _ ↦ rfl) ?_ (rCircToCCirc D.q ≫ pullback.fst _ _) ?_ ?_ ?_
  · obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.surjective v
    exact (key z.1.over_rgamma v).1 (z.2 v)
  · intro n z
    delta rCircToCCircVia
    rw [Category.assoc, cCircMap_comp_proj, rCircToCCirc_comp_proj]
    rfl
  · intro n z
    delta rCircToCCirc rCircAmbientToBase
    simp only [Category.assoc, pullback.lift_fst]
    rfl
  · delta rCircToCCircVia cCircMap
    rw [Category.assoc, pullback.condition, Category.assoc, pullback.lift_snd_assoc]
  · delta rCircToCCircVia cCircMap
    rw [Category.assoc, Category.assoc, pullback.lift_fst]

private theorem left : IsArrowProjection D.q' inclAssocLM D.π' D.p cutNerve gammaNerve
    (mCircAtZero D.q') (mCircToCCircVia D.q' D.π' D.hπN) := by
  have key {n : SimplexCategory} {b : (stdSimplex.obj n : SSet.{u}) ⟶ deltaOpNerve} {h}
      (w : h ≫ D.q' = b ▷ _ ≫ gammaNerve) := isInertEdge_iff_const isInertOperad_lm D.hq'.1
    (fun n ↦ gammaComponent ⦋n⦌) (fun _ ↦ isInert_of_eq_some fun _ _ ↦ gamma_eq_some)
    const_comp_gammaNerve w
  refine .of_simplices (fun z ↦ z.1.base) (fun z ↦ z.1.hom) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun z ↦ z.1.over_gamma) (fun z v ↦ ?_)
    (fun _ _ h h' ↦ Subtype.ext (MCircAmbientSimplex.ext h h'))
    (fun b h w hc ↦ ⟨⟨⟨b, h, w⟩, fun v ↦ (key w v).2 (hc _)⟩, rfl, rfl⟩)
    (fun _ ↦ rfl) ?_ (mCircToCCirc D.q' ≫ pullback.fst _ _) ?_ ?_ ?_
  · obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.surjective v
    exact (key z.1.over_gamma v).1 (z.2 v)
  · intro n z
    delta mCircToCCircVia
    rw [Category.assoc, cCircMap_comp_proj, mCircToCCirc_comp_proj]
    rfl
  · intro n z
    delta mCircToCCirc mCircAmbientToBase
    simp only [Category.assoc, pullback.lift_fst]
    rfl
  · delta mCircToCCircVia cCircMap
    rw [Category.assoc, pullback.condition, Category.assoc, pullback.lift_snd_assoc]
  · delta mCircToCCircVia cCircMap
    rw [Category.assoc, Category.assoc, pullback.lift_fst]

private theorem trivial_right : HigherToposTheory.trivialKanFibrations D.π :=
  (HigherToposTheory.trivialKanFibrations_iff _).2 D.hπ'

private theorem trivial_left : HigherToposTheory.trivialKanFibrations D.π' :=
  (HigherToposTheory.trivialKanFibrations_iff _).2 D.hπN'

private theorem fibration : IsCocartesianFibration D.bar ∧ ∀ d : (Δ[1] : SSet.{u}) ⟶ _,
    IsCocartesianEdge D.bar d → IsCocartesianEdge (rCircToCCircVia D.q D.π D.hπ ≫ cCircProj D.p)
      (d ≫ pullback.fst _ _) ∧ IsCocartesianEdge (mCircToCCircVia D.q' D.π' D.hπN ≫ cCircProj D.p)
      (d ≫ pullback.snd _ _) := by
  have t := D.trivial_right
  have t' := D.trivial_left
  exact isCocartesianFibration_fiberProduct
    (HigherToposTheory.isCocartesianFibration_of_isPullback (.of_hasPullback _ _) D.hp.1)
    (D.right.isCocartesianFibration D.hq.1) (D.left.isCocartesianFibration D.hq'.1)
    (D.right.categoricalFibrations D.hq.1 D.hπ t rGammaNerve_at_one)
    (fun d hd ↦ D.right.isCocartesianEdge_comp D.hq.1 D.hp.1 D.hπ t hd)
    (fun d hd ↦ D.left.isCocartesianEdge_comp D.hq'.1 D.hp.1 D.hπN t' hd)

private instance : InnerFibration D.p :=
  ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 D.hp.1).1
private instance : InnerFibration D.q :=
  ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 D.hq.1).1
private instance : InnerFibration D.q' :=
  ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 D.hq'.1).1
private instance : InnerFibration D.bar :=
  ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 D.fibration.1).1

/-- The underlying ∞-categories. -/
private noncomputable abbrev C₁ :=
  strictFiber D.p (ComposableArrows.mk₀ (AssocOperators.of (.obj 1)))
private noncomputable abbrev M₁ := strictFiber D.q (ComposableArrows.mk₀ RMOperators.modObj)
private noncomputable abbrev N₁ := strictFiber D.q' (ComposableArrows.mk₀ LMOperators.modObj)

private instance quasicategory_C₁ : D.C₁.Quasicategory := quasicategory_strictFiber _
private instance quasicategory_M₁ : D.M₁.Quasicategory := quasicategory_strictFiber _
private instance quasicategory_N₁ : D.N₁.Quasicategory := quasicategory_strictFiber _
private instance (n : ℕ) : (strictFiber D.bar (deltaOpVertex n)).Quasicategory :=
  quasicategory_strictFiber _

/-- The projections of the fibers to the fibers over the cuts. -/
private noncomputable abbrev ρ (n : ℕ) := barFiberToRCut D.q D.π D.hπ D.q' D.π' D.hπN n
private noncomputable abbrev β (n : ℕ) := barFiberToCut D.q D.π D.hπ D.q' D.π' D.hπN n
private noncomputable abbrev lam (n : ℕ) := barFiberToLCut D.q D.π D.hπ D.q' D.π' D.hπN n

private theorem ρ_comp (n : ℕ) : D.ρ n ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ pullback.fst _ _ ≫ rCircAtZero D.q := pullback.lift_fst _ _ _

private theorem β_comp (n : ℕ) : D.β n ≫ pullback.fst _ _ = pullback.fst _ _ ≫
    pullback.fst _ _ ≫ rCircToCCircVia D.q D.π D.hπ ≫ pullback.fst _ _ := pullback.lift_fst _ _ _

private theorem lam_comp (n : ℕ) : D.lam n ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ pullback.snd _ _ ≫ mCircAtZero D.q' := pullback.lift_fst _ _ _

variable {D} {l n : ℕ} {f : ⦋l⦌ ⟶ ⦋n⦌} {T : strictFiber D.bar (deltaOpVertex n) ⟶ _}
  (hT : IsTransport D.bar f T)

include hT

private theorem isPushforward_ρ {a} {g₀ : rcutObj.{u} ⦋l⦌ ⟶ a} {g}
    (hg : rcutFunctor.map (AsSmall.up.map f.op) ≫ g₀ = g) {T₀ H₀}
    (h₀ : IsEdgeTransport D.q (nerve.edgeMk g₀) T₀ H₀) :
    IsPushforward D.q (nerve.edgeMk g) (D.ρ n) (T ≫ D.ρ l ≫ T₀) := by
  have w : (pullback.fst _ _ ≫ rCircAtZero D.q) ≫ D.q = D.bar ≫ rcutNerve := by
    rw [Category.assoc, rCircAtZero_comp, ← cCircMap_comp_proj D.π D.hπ]
    delta bar barProj rCircToCCircVia
    simp only [Category.assoc]
    exact (Category.assoc _ _ _).symm
  refine hT.isPushforward D.hq.1 (G := rcutFunctor) w (fun d hd ↦ ?_) D.ρ_comp hg h₀
  rw [← Category.assoc]
  exact D.right.isCocartesianEdge_comp_source D.hq.1 (D.fibration.2 d hd).1

private theorem isPushforward_β {a} {g₀ : AssocOperators.of (.obj l) ⟶ a} {g}
    (hg : cutFunctor.map (AsSmall.up.map f.op) ≫ g₀ = g) {T₀ H₀}
    (h₀ : IsEdgeTransport D.p (nerve.edgeMk g₀) T₀ H₀) :
    IsPushforward D.p (nerve.edgeMk g) (D.β n) (T ≫ D.β l ≫ T₀) := by
  have w : (pullback.fst _ _ ≫ rCircToCCircVia D.q D.π D.hπ ≫ pullback.fst _ _) ≫ D.p =
      D.bar ≫ cutNerve := by
    delta bar barProj
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, pullback.condition]
  refine hT.isPushforward D.hp.1 (G := cutFunctor) w (fun d hd ↦ ?_) D.β_comp hg h₀
  have h := D.right.isCocartesianEdge_comp D.hq.1 D.hp.1 D.hπ
    D.trivial_right (D.fibration.2 d hd).1
  have h := (isCocartesianEdge_iff_of_isPullback D.hp.1 (.of_hasPullback _ _) _).1 h
  rwa [Category.assoc] at h

private theorem isPushforward_lam {a} {g₀ : lcutObj.{u} ⦋l⦌ ⟶ a} {g}
    (hg : lcutFunctor.map (AsSmall.up.map f.op) ≫ g₀ = g) {T₀ H₀}
    (h₀ : IsEdgeTransport D.q' (nerve.edgeMk g₀) T₀ H₀) :
    IsPushforward D.q' (nerve.edgeMk g) (D.lam n) (T ≫ D.lam l ≫ T₀) := by
  have w : (pullback.snd _ _ ≫ mCircAtZero D.q') ≫ D.q' = D.bar ≫ lcutNerve := by
    rw [Category.assoc, mCircAtZero_comp, ← cCircMap_comp_proj D.π' D.hπN]
    delta bar barProj
    rw [pullback.condition_assoc]
    delta mCircToCCircVia
    simp only [Category.assoc]
    exact (Category.assoc _ _ _).symm
  refine hT.isPushforward D.hq'.1 (G := lcutFunctor) w (fun d hd ↦ ?_) D.lam_comp
    hg h₀
  rw [← Category.assoc]
  exact D.left.isCocartesianEdge_comp_source D.hq'.1 (D.fibration.2 d hd).2

omit hT

variable (D n)

private theorem exists_isPushforward_right : ∃ w, categoricalEquivalences w ∧
    IsPushforward D.q (nerve.edgeMk (rGammaComponent ⦋n⦌)) (D.ρ n) (D.β n ≫ w) := by
  obtain ⟨w, hw, h⟩ := D.right.exists_isPushforward D.hq.1 D.hp.1 D.hπ D.trivial_right
    (s := deltaOpVertex n) (z := ComposableArrows.mk₀ (AssocOperators.of (.obj n)))
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl) (const_comp_rGammaNerve n)
  exact ⟨w, hw, h (c := pullback.fst _ _ ≫ pullback.fst _ _) (by
    rw [Category.assoc]
    exact pullback.condition.trans (SSet.comp_const _ _))
    ((D.ρ_comp n).trans (Category.assoc _ _ _).symm)
    ((D.β_comp n).trans (Category.assoc _ _ _).symm)⟩

private theorem exists_isPushforward_left : ∃ w, categoricalEquivalences w ∧
    IsPushforward D.q' (nerve.edgeMk (gammaComponent ⦋n⦌)) (D.lam n) (D.β n ≫ w) := by
  obtain ⟨w, hw, h⟩ := D.left.exists_isPushforward D.hq'.1 D.hp.1 D.hπN D.trivial_left
    (s := deltaOpVertex n) (z := ComposableArrows.mk₀ (AssocOperators.of (.obj n)))
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl) (const_comp_gammaNerve n)
  exact ⟨w, hw, h (c := pullback.fst _ _ ≫ pullback.snd _ _) (by
    rw [Category.assoc, ← pullback.condition_assoc]
    exact pullback.condition.trans (SSet.comp_const _ _))
    ((D.lam_comp n).trans (Category.assoc _ _ _).symm)
    ((D.β_comp n).trans (by
      rw [Category.assoc, pullback.condition_assoc]))⟩

/-! ### The actions -/

private theorem cutFactorProj_one : cutFactorProj.{u} 1 ⟨0⟩ = 𝟙 _ :=
  AssocOperators.hom_ext (hom_one_ext fun _ ↦ ρFin_eq_some.trans
    ⟨fun h ↦ congrArg some h, fun h ↦ Option.some.inj h⟩) fun _ _ ↦
      ⟨fun h ↦ h.1.trans h.2.symm, fun _ ↦ ⟨ULift.ext (Subsingleton.elim (α := Fin 1) _ _),
        ULift.ext (Subsingleton.elim (α := Fin 1) _ _)⟩⟩

private theorem isPushforward_β_one {D : BarData.{u}} {n : ℕ} {f : ⦋1⦌ ⟶ ⦋n⦌}
    {T : strictFiber D.bar (deltaOpVertex n) ⟶ _} (hT : IsTransport D.bar f T) {g}
    (hg : cutFunctor.map (AsSmall.up.map f.op) ≫ cutFactorProj 1 ⟨0⟩ = g) :
    IsPushforward D.p (nerve.edgeMk g) (D.β n) (T ≫ D.β 1) := by
  rw [cutFactorProj_one] at hg
  exact (congrArg (fun F ↦ IsPushforward D.p _ _ (T ≫ F)) (Category.comp_id (D.β 1))).mp
    (isPushforward_β hT hg (HigherAlgebra.Quasicategory.isEdgeTransport_edgeMk_id D.p _))

variable {𝒦 : ObjectProperty SSet.{u}}

/-- The right action on `ℳ`, in terms of the transports of the bar fibration. -/
private theorem exists_action_right
    (hM : PreservesTensor 𝒦 D.q (fun i ↦ nerve.edgeMk (rmActProj i)) (nerve.edgeMk rmActMul))
    {T₀ H₀} (h₀ : IsEdgeTransport D.q (nerve.edgeMk (rcutModProj 0)) T₀ H₀) :
    ∃ (C' : SSet.{u}) (_ : C'.Quasicategory) (w : D.C₁ ⟶ C') (A : D.M₁ ⊗ C' ⟶ D.M₁),
      PreservesColimitsIndexedBy 𝒦 w ∧ PreservesColimitsSeparatelyIndexedBy 𝒦 A ∧
      ∀ T T', IsTransport D.bar (vertexMap 0) T → IsTransport D.bar (vertexMap 1) T' →
        HigherToposTheory.AreHomotopic (T' ≫ D.ρ 0 ≫ T₀)
          (lift (T ≫ D.ρ 0 ≫ T₀) (D.β 1 ≫ w) ≫ A) := by
  obtain ⟨w, hw, h⟩ := D.exists_isPushforward_right 1
  have hQ := quasicategory_strictFiber (p := D.q)
  have hw' := @PreservesColimitsIndexedBy.of_categoricalEquivalences 𝒦 _ _ _ (hQ _) w hw
  rw [rGamma_one] at h
  obtain ⟨A, hA, H⟩ := exists_pairing isInertOperad_rm.1 D.hq
    (isDirectSum_rm rmActPair fun _ ↦ rfl) (nerve.edgeMk rmActMul) hM
  exact ⟨_, hQ _, w, A, hw', hA, fun T T' hT hT' ↦ H (isPushforward_ρ hT (rcut_first 1) h₀) h
    (isPushforward_ρ hT' rcut_second h₀)⟩

/-- The left action on `𝒩`. The fiber over `LCut([1])` is compared with the fiber over the pair
`(a, m)`. -/
private theorem exists_action_left
    (hN : PreservesTensor 𝒦 D.q' (fun i ↦ nerve.edgeMk (LMOperators.actProj i))
      (nerve.edgeMk LMOperators.actMul))
    {T₀ H₀} (h₀ : IsEdgeTransport D.q' (nerve.edgeMk (lcutModProj 0)) T₀ H₀) :
    ∃ (C' : SSet.{u}) (_ : C'.Quasicategory) (w : D.C₁ ⟶ C') (A : C' ⊗ D.N₁ ⟶ D.N₁),
      PreservesColimitsIndexedBy 𝒦 w ∧ PreservesColimitsSeparatelyIndexedBy 𝒦 A ∧
      ∀ T T', IsTransport D.bar (vertexMap 0) T → IsTransport D.bar (vertexMap 1) T' →
        HigherToposTheory.AreHomotopic (T ≫ D.lam 0 ≫ T₀)
          (lift (D.β 1 ≫ w) (T' ≫ D.lam 0 ≫ T₀) ≫ A) := by
  obtain ⟨w, hw, h⟩ := D.exists_isPushforward_left 1
  have hQ := quasicategory_strictFiber (p := D.q')
  have hw' := @PreservesColimitsIndexedBy.of_categoricalEquivalences 𝒦 _ _ _ (hQ _) w hw
  obtain ⟨S, L, hS⟩ := exists_isEdgeTransport D.hq'.1 (nerve.edgeMk lcutToPair.{u})
  have hF := IsPushforward.of_isEdgeTransport hS (D.lam 1)
  have tri {a b c : LMOperators.{u}} {f : a ⟶ b} {g : b ⟶ c} {k} (h : f ≫ g = k) :=
    ((nerve.nonempty_compStruct_iff (C := LMOperators.{u}) f g k).2 h).some
  obtain ⟨A, hA, H⟩ := exists_pairing isInertOperad_lm.1 D.hq'
    (isDirectSum_lm LMOperators.actPair fun _ ↦ rfl) (nerve.edgeMk LMOperators.actMul) hN
  exact ⟨_, hQ _, w, A, hw', hA, fun T T' hT hT' ↦ H
    (hF.of_comp D.hq'.1 (tri gamma_one.symm) h)
    (hF.of_comp D.hq'.1 (tri lcutToPair_comp) (isPushforward_lam hT' (lcut_last 1) h₀))
    (hF.of_comp D.hq'.1 (tri rfl) (isPushforward_lam hT lcut_first h₀))⟩

/-- The multiplication of `𝒞`, in terms of the transports of the bar fibration. -/
private theorem exists_multiplication
    (hC : PreservesTensor 𝒦 D.p (fun i ↦ nerve.edgeMk (cutFactorProj 2 i))
      (nerve.edgeMk (lmToAssoc.map LMOperators.algMul))) :
    ∃ A : D.C₁ ⊗ D.C₁ ⟶ D.C₁, PreservesColimitsSeparatelyIndexedBy 𝒦 A ∧ ∀ T₀ T₁ T₂,
      IsTransport D.bar (SimplexCategory.δ 0) T₀ → IsTransport D.bar (SimplexCategory.δ 1) T₁ →
        IsTransport D.bar (SimplexCategory.δ 2) T₂ → HigherToposTheory.AreHomotopic (T₁ ≫ D.β 1)
          (lift (T₂ ≫ D.β 1) (T₀ ≫ D.β 1) ≫ A) := by
  obtain ⟨A, hA, H⟩ := exists_pairing isInertOperad_assoc.1 D.hp (isDirectSum_cut 2)
    (nerve.edgeMk (lmToAssoc.map LMOperators.algMul)) hC
  refine ⟨A, hA, fun T₀ T₁ T₂ h₀ h₁ h₂ ↦ H (isPushforward_β_one h₂ ?_) (isPushforward_β_one h₀ ?_)
    (isPushforward_β_one h₁ cut_δ_one)⟩
  · rw [← SimplexCategory.mkOfSucc_zero_eq_δ]
    exact cut_mkOfSucc 0
  · rw [← SimplexCategory.mkOfSucc_one_eq_δ]
    exact cut_mkOfSucc 1

/-- The coordinate in `𝒞` is constant on degenerate edges, because the fiber over `⟨0⟩` is
contractible. -/
private theorem exists_unit : ∃ z : D.C₁ _⦋0⦌, ∀ T, IsTransport D.bar (SimplexCategory.σ 0) T →
    HigherToposTheory.AreHomotopic (T ≫ D.β 1) (SSet.const z) := by
  have := quasicategory_strictFiber (p := D.p)
    (ComposableArrows.mk₀ (AssocOperators.of (.obj 0)))
  have : (∏ᶜ fun _ : ULift.{u} (Fin 0) ↦ D.C₁).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  have h : categoricalEquivalences _ := isInertOperad_assoc.1.categoricalEquivalences_lift D.hp.1
    (isInfinityOperad_of_spec D.hp.2) (isDirectSum_cut 0) (F := fun i ↦ i.down.elim0)
    fun i ↦ i.down.elim0
  obtain ⟨E, hE, -⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1 h
  obtain ⟨T', H', hT'⟩ := exists_isEdgeTransport D.hp.1 (nerve.edgeMk
    (cutFunctor.{u}.map (AsSmall.up.map (SimplexCategory.σ (0 : Fin 1)).op) ≫ cutFactorProj 1 ⟨0⟩))
  let x := SSet.yonedaEquiv (Limits.Pi.lift (P := (Δ[0] : SSet.{u}))
    (f := fun _ : ULift.{u} (Fin 0) ↦ D.C₁) fun i ↦ i.down.elim0)
  refine ⟨T'.app _ (E.app _ x), fun T hT ↦
    ((isPushforward_β_one hT rfl).areHomotopic_comp D.hp.1 hT').symm.trans ?_⟩
  have h := ((HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hE).comp_left
    (D.β 0) |>.comp_right T'
  rw [Category.comp_id, ← Category.assoc, show D.β 0 ≫ _ = SSet.const x from
    Limits.Pi.hom_ext _ _ fun i ↦ i.down.elim0, SSet.const_comp] at h
  exact (congrArg (HigherToposTheory.AreHomotopic _) (SSet.const_comp _ T')).mp h.symm

variable {D}

private theorem isBarDecomposition {T₀ H₀}
    (h₀ : IsEdgeTransport D.q (nerve.edgeMk (rcutModProj 0)) T₀ H₀) {T₁ H₁}
    (h₁ : IsEdgeTransport D.q' (nerve.edgeMk (lcutModProj 0)) T₁ H₁) {n : ℕ} {e}
    (he : IsBarFiberDecomposition D.q D.π D.hπ D.q' D.π' D.hπN n e) :
    IsBarDecomposition (q := D.bar) (D.ρ 0 ≫ T₀) (D.β 1) (D.lam 0 ≫ T₁) e := by
  obtain ⟨he, hl, hm, hr⟩ := he
  refine ⟨(HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences
    _).1 he, fun T hT ↦ ?_, fun j T hT ↦ ?_, fun T hT ↦ ?_⟩
  · obtain ⟨F, H, hF⟩ := exists_isEdgeTransport D.hq.1 (nerve.edgeMk (rcutModProj.{u} n))
    exact ⟨𝟙 D.M₁, categoricalEquivalences.id_mem _,
      (((isPushforward_ρ hT (rcut_first n) h₀).areHomotopic_comp D.hq.1 hF).symm.comp_left e).trans
      ((congrArg _ (Category.comp_id _)).mpr (hl F (isEdgeTransport_iff.2 ⟨H, hF⟩)))⟩
  · obtain ⟨F, H, hF⟩ := exists_isEdgeTransport D.hp.1 (nerve.edgeMk (cutFactorProj.{u} n ⟨j⟩))
    exact ⟨_, categoricalEquivalences.of_isIso _,
      (((isPushforward_β_one hT (cut_mkOfSucc j)).areHomotopic_comp D.hp.1 hF).symm.comp_left
        e).trans (hm j F (isEdgeTransport_iff.2 ⟨H, hF⟩))⟩
  · obtain ⟨F, H, hF⟩ := exists_isEdgeTransport D.hq'.1 (nerve.edgeMk (lcutModProj.{u} n))
    exact ⟨_, categoricalEquivalences.of_isIso (eqToHom _),
      (((isPushforward_lam hT (lcut_last n) h₁).areHomotopic_comp D.hq'.1 hF).symm.comp_left
        e).trans (hr F (isEdgeTransport_iff.2 ⟨H, hF⟩))⟩

/-! ### Decompositions of the fibers -/

variable (D)

private instance quasicategory_barFactors (n : ℕ) (s) :
    (barFactors D.M₁ D.C₁ D.N₁ n s).Quasicategory := by
  dsimp only [barFactors]
  split_ifs <;> infer_instance

private instance (n : ℕ) : (∏ᶜ barFactors D.M₁ D.C₁ D.N₁ n).Quasicategory :=
  HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance

private theorem right_split {n : ℕ} {c} (h : (rcutObj.{u} ⦋n⦌).2 ⟨0⟩ = c) {T H T' H'}
    (hT : IsEdgeTransport D.q (nerve.edgeMk (rmProj (rcutObj ⦋n⦌) ⟨0⟩ h)) T H)
    (hT' : IsEdgeTransport D.q (nerve.edgeMk (rGammaComponent ⦋n⦌)) T' H') :
    categoricalEquivalences (lift T T') := by
  subst h
  exact isInertOperad_rm.1.categoricalEquivalences_lift_of_split D.hq.1
    (isInfinityOperad_of_spec D.hq.2) (isDirectSum_rm (rcutObj ⦋n⦌) fun _ ↦ rfl)
    (bijective_elim_zero n) (isDirectSum_rm (RMOperators.ofAssoc.obj (.of (.obj n)))
      (c := fun j ↦ (rcutObj ⦋n⦌).2 ⟨j.down.succ⟩) fun _ ↦ rfl)
    (fun j ↦ ((nerve.nonempty_compStruct_iff _ _ _).2 (rGamma_comp n j rfl rfl)).some) hT hT'

private theorem left_split {n : ℕ} {c} (h : (lcutObj.{u} ⦋n⦌).2 ⟨Fin.last n⟩ = c) {T H T' H'}
    (hT : IsEdgeTransport D.q' (nerve.edgeMk (lmProj (lcutObj ⦋n⦌) ⟨Fin.last n⟩ h)) T H)
    (hT' : IsEdgeTransport D.q' (nerve.edgeMk (gammaComponent ⦋n⦌)) T' H') :
    categoricalEquivalences (lift T T') := by
  subst h
  have h (j : ULift.{u} (Fin n)) : .alg = (lcutObj.{u} ⦋n⦌).2 ⟨j.down.castSucc⟩ :=
    (ite_eq_right j.down.2.ne).symm
  exact isInertOperad_lm.1.categoricalEquivalences_lift_of_split D.hq'.1
    (isInfinityOperad_of_spec D.hq'.2) (isDirectSum_lm (lcutObj ⦋n⦌) fun _ ↦ rfl)
    (bijective_elim_last n) (isDirectSum_lm (LMOperators.ofAssoc.obj (.of (.obj n))) h)
    (fun j ↦ ((nerve.nonempty_compStruct_iff _ _ _).2 (gamma_comp n j (h j) rfl)).some) hT hT'

/-- The decompositions of a fiber are the homotopy inverses of one equivalence. -/
private theorem exists_coordinates (n : ℕ) :
    ∃ E : strictFiber D.bar (deltaOpVertex n) ⟶ ∏ᶜ barFactors D.M₁ D.C₁ D.N₁ n,
      categoricalEquivalences E ∧ ∀ e, IsBarFiberDecomposition D.q D.π D.hπ D.q' D.π' D.hπN n e ↔
        HigherToposTheory.AreHomotopic (e ≫ E) (𝟙 _) := by
  obtain ⟨T, H, hT⟩ := exists_isEdgeTransport D.hq.1 (nerve.edgeMk (rcutModProj.{u} n))
  obtain ⟨U, K, hU⟩ := exists_isEdgeTransport D.hq'.1 (nerve.edgeMk (lcutModProj.{u} n))
  choose V L hV using fun j ↦
    exists_isEdgeTransport D.hp.1 (nerve.edgeMk (cutFactorProj.{u} n j))
  have h₁ := D.right.categoricalEquivalences_lift_fiberProduct D.hp.1 (s := deltaOpVertex n)
    (z := ComposableArrows.mk₀ (AssocOperators.of (.obj n))) (ComposableArrows.ext₀ rfl) D.hq.1
    D.hπ D.trivial_right rGammaNerve_at_one D.hq'.1 D.hπN D.trivial_left D.left gammaNerve_at_one
    (ComposableArrows.ext₀ rfl) (const_comp_rGammaNerve n)
    (fun _ _ h ↦ D.right_split rfl hT h) (ComposableArrows.ext₀ rfl)
    (const_comp_gammaNerve n) (fun _ _ h ↦ D.left_split (by simp) hU h) (D.ρ_comp n)
    (D.lam_comp n) (D.β_comp n)
  have h₂ := isInertOperad_assoc.1.categoricalEquivalences_lift D.hp.1
    (isInfinityOperad_of_spec D.hp.2) (isDirectSum_cut n) fun j ↦ ⟨_, hV j⟩
  obtain ⟨E, hE, hl, hr, hm⟩ := exists_map_pi (A := strictFiber D.bar (deltaOpVertex n))
    (Z := barFactors D.M₁ D.C₁ D.N₁ n)
    (bijective_elim_zero (n + 1)) (bijective_elim_last n) h₁ h₂ (by simp [barFactors]; rfl)
    (fun j ↦ by simp [barFactors, j.down.2.ne])
  have key {Y Z : SSet.{u}} {f : ∏ᶜ barFactors D.M₁ D.C₁ D.N₁ n ⟶ Z} (h : Z = Y)
      {g g' : _ ⟶ Y} (H : E ≫ f = g ≫ eqToHom h.symm) {e}
      (hg : HigherToposTheory.AreHomotopic g g') :
      HigherToposTheory.AreHomotopic ((e ≫ E) ≫ f) (𝟙 _ ≫ f) ↔
        HigherToposTheory.AreHomotopic (e ≫ g') (f ≫ eqToHom h) := by
    subst h
    rw [Category.assoc, H, Category.id_comp, eqToHom_refl, Category.comp_id, Category.comp_id]
    exact ⟨(hg.symm.comp_left e).trans, (hg.comp_left e).trans⟩
  have hl := hl.trans (Category.comp_id _).symm
  have hm j := (hm j).trans (Category.assoc _ _ _).symm
  refine ⟨E, hE, fun e ↦ ?_⟩
  rw [HigherToposTheory.areHomotopic_pi_iff fun _ ↦ inferInstance]
  constructor
  · rintro ⟨-, h₀, h₁, h₂⟩ ⟨s⟩
    induction s using Fin.cases with
    | zero => exact (key rfl hl (.refl _)).2 ((congrArg _ (Category.comp_id _)).mpr
        (h₀ T (isEdgeTransport_iff.2 ⟨H, hT⟩)))
    | succ s =>
      induction s using Fin.lastCases with
      | last => exact (key _ hr (.refl _)).2 (h₂ U (isEdgeTransport_iff.2 ⟨K, hU⟩))
      | cast j => exact (key _ (hm ⟨j⟩) (.refl _)).2 (h₁ j _ (isEdgeTransport_iff.2 ⟨_, hV ⟨j⟩⟩))
  · intro h
    refine ⟨(HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences
      _).2 (categoricalEquivalences.of_postcomp _ E hE
        ((HigherToposTheory.categoricalEquivalences_iff_of_areHomotopic
          ((HigherToposTheory.areHomotopic_pi_iff fun _ ↦ inferInstance).2 h)).2
            (categoricalEquivalences.id_mem _))),
      fun f hf ↦ ?_, fun j f hf ↦ ?_, fun f hf ↦ ?_⟩ <;>
    obtain ⟨_, hf⟩ := isEdgeTransport_iff.1 hf
    · exact (congrArg _ (Category.comp_id _)).mp
        ((key rfl hl ((hT.areHomotopic D.hq.1 hf).comp_left _)).1 (h _))
    · exact (key _ (hm ⟨j⟩) (((hV ⟨j⟩).areHomotopic D.hp.1 hf).comp_left _)).1 (h _)
    · exact (key _ hr ((hU.areHomotopic D.hq'.1 hf).comp_left _)).1 (h _)

/-- The decompositions of a fiber form one homotopy class. -/
private theorem exists_decomposition (n : ℕ) :
    ∃ r, ∀ e, IsBarFiberDecomposition D.q D.π D.hπ D.q' D.π' D.hπN n e ↔
      HigherToposTheory.AreHomotopic e r := by
  obtain ⟨E, hE, H⟩ := D.exists_coordinates n
  obtain ⟨r, hr⟩ := exists_forall_areHomotopic_comp_id_iff hE
  exact ⟨r, fun e ↦ (H e).trans (hr e)⟩

variable {I : Type u} (K : I → SSet.{u})

/-- The collection of the colimit diagrams in one variable of the fibers. -/
private noncomputable abbrev diagrams := barDiagrams K
  fun n e ↦ IsBarFiberDecomposition D.q D.π D.hπ D.q' D.π' D.hπN n e

private theorem factorInclusion_eq {J : Type u} (X : J → SSet.{u}) (x : ∀ j, (X j) _⦋0⦌) (s : J) :
    HigherToposTheory.factorInclusion x s = coordSliceSmall X s x := by
  refine Limits.Pi.hom_ext _ _ fun j ↦ ?_
  delta coordSliceSmall
  by_cases h : s = j
  · subst h
    simp
  · simp [Ne.symm h, HigherToposTheory.factorInclusion_π_of_ne x h]

private theorem carriesToColimits_iff {n : ℕ} {e}
    (he : IsBarFiberDecomposition D.q D.π D.hπ D.q' D.π' D.hπN n e) {E : SSet.{u}}
    [E.Quasicategory] (G : _ ⟶ E) :
    CarriesToColimits (D.diagrams K (deltaOpVertex n)) G ↔
      PreservesColimitsSeparatelyInFactors (fun S ↦ ∃ i, S = K i) (e ≫ G) := by
  obtain ⟨r, hr⟩ := D.exists_decomposition n
  refine (carriesToColimits_barDiagrams_iff_of_areHomotopic (n := n)
    (fun _ _ h h' ↦ ((hr _).1 h).trans ((hr _).1 h').symm) he).trans ?_
  simp only [factorInclusion_eq]
  rfl

end BarData

/-! ### Functor categories -/

private noncomputable def functorSSetIso (A E : SSet.{u}) : functorSSet A E ≅ (ihom A).obj E :=
  NatIso.ofComponents (fun n ↦ ((β_ _ A).homFromEquiv.trans
    (((ihom.adjunction A).homEquiv _ E).trans SSet.yonedaEquiv)).toIso) fun {m n} s ↦ by
      refine ConcreteCategory.hom_ext _ _ fun F ↦ ?_
      change SSet.yonedaEquiv
        (MonoidalClosed.curry ((β_ A _).hom ≫ (stdSimplex.map s.unop ▷ A) ≫ F)) =
          ((ihom A).obj E).map s (SSet.yonedaEquiv (MonoidalClosed.curry ((β_ A _).hom ≫ F)))
      refine Eq.trans ?_ (SSet.yonedaEquiv_naturality (X := (ihom A).obj E) s.unop
        (MonoidalClosed.curry ((β_ A _).hom ≫ F)))
      exact congrArg SSet.yonedaEquiv rfl

private theorem functorSSetIso_pre {X Y : SSet.{u}} (μ : X ⟶ Y) (E : SSet.{u}) :
    precompFun μ E ≫ (functorSSetIso X E).hom =
      (functorSSetIso Y E).hom ≫ (MonoidalClosed.pre μ).app E := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun F ↦ ?_)
  change SSet.yonedaEquiv (MonoidalClosed.curry ((β_ X _).hom ≫ (𝟙 _ ⊗ₘ μ) ≫ F)) = _
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp (MonoidalClosed.curry ((β_ Y _).hom ≫ F))
    ((MonoidalClosed.pre μ).app E))
  exact congrArg SSet.yonedaEquiv rfl

private theorem functorSSetIso_app_mem {A E : SSet.{u}} {P : (A ⟶ E) → Prop} {n}
    (F : (functorSSet A E).obj n) :
    (functorSSetIso A E).hom.app n F ∈ (functorSubcategory A E P).obj n ↔
      ∀ v : (Δ[0] : SSet.{u}) ⟶ stdSimplex.obj n.unop, P (evalFunctorVertex F v) := by
  rw [functorSubcategory, mem_fullSubcategory_obj]
  refine stdSimplex.fullyFaithful.homEquiv.forall_congr fun v ↦ iff_of_eq (congrArg P ?_)
  have h := ConcreteCategory.congr_hom ((functorSSetIso A E).hom.naturality v.op) F
  refine (congrArg (functionSpaceVertexEquiv A E).symm h.symm).trans ?_
  exact NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- Restriction along `Θ` is an equivalence of full subcategories in the one description of the
functor categories if and only if it is one in the other description. -/
private theorem exists_restriction_iff {A B E : SSet.{u}} [E.Quasicategory] (Θ : A ⟶ B)
    {P : (B ⟶ E) → Prop} {Q : (A ⟶ E) → Prop} {U : (functorSSet B E).Subcomplex}
    {V : (functorSSet A E).Subcomplex}
    (hU : ∀ n F, F ∈ U.obj n ↔ ∀ v, P (evalFunctorVertex (n := n.unop) F v))
    (hV : ∀ n F, F ∈ V.obj n ↔ ∀ v, Q (evalFunctorVertex (n := n.unop) F v)) :
    (∃ φ : (U : SSet.{u}) ⟶ (V : SSet.{u}), φ ≫ V.ι = U.ι ≫ precompFun Θ E ∧
      IsCategoricalEquivalence φ) ↔
    ∃ ψ : (functorSubcategory B E P : SSet.{u}) ⟶ (functorSubcategory A E Q : SSet.{u}),
      ψ ≫ (functorSubcategory A E Q).ι =
        (functorSubcategory B E P).ι ≫ (MonoidalClosed.pre Θ).app E ∧
      IsCategoricalEquivalence ψ := by
  have eq {A : SSet.{u}} {P : (A ⟶ E) → Prop} {U : (functorSSet A E).Subcomplex}
      (hU : ∀ n F, F ∈ U.obj n ↔ ∀ v, P (evalFunctorVertex (n := n.unop) F v)) :
      U = (functorSubcategory A E P).preimage (functorSSetIso A E).hom :=
    Subfunctor.ext (funext fun n ↦ Set.ext fun F ↦ (hU n F).trans (functorSSetIso_app_mem F).symm)
  rw [eq hU, eq hV]
  exact exists_isCategoricalEquivalence_preimage_iff _ _ (functorSSetIso_pre Θ E) _ _

/-- Higher Algebra, Lemma 4.8.4.3 (September 18, 2017, printed pp. 733–734). -/
public theorem relativeTensorUniversalProperty : HASpec.relativeTensorUniversalProperty.{u} := by
  intro I K 𝒦 C _ p hp M _ q hq π hπ hπ' N _ q' hq' π' hπN hπN' C₁ M₁ N₁ _ _ _ _ _ _ _ _ _ hC hM hN
  let D : BarData.{u} := ⟨p, hp, q, hq, π, hπ, hπ', q', hq', π', hπN, hπN'⟩
  obtain ⟨_, _, t⟩ := exists_isEdgeTransport hq.1 (nerve.edgeMk (rcutModProj.{u} 0))
  obtain ⟨_, _, t'⟩ := exists_isEdgeTransport hq'.1 (nerve.edgeMk (lcutModProj.{u} 0))
  have := D.quasicategory_C₁; have := D.quasicategory_M₁; have := D.quasicategory_N₁
  have := D.quasicategory_barFactors
  obtain ⟨⟨Z, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, H⟩ :=
    exists_colimitComparisonDatum_and_restrictsEquivalently_mu K D.fibration.1
      ⟨D.exists_action_right hM t, D.exists_action_left hN t', D.exists_multiplication hC,
        D.exists_unit⟩ (fun _ _ he ↦ BarData.isBarDecomposition t t' he)
      fun n ↦ (D.exists_decomposition n).imp fun _ hr ↦ (hr _).2 (.refl _)
  constructor
  · have := Z.qcat_Y_cone
    refine ⟨⟨Z.barK, Z.colimBarK, Z.Y_cone, Z.q_cone, Z.Θ, Z.mu, Z.pushforward⟩,
      h₁, h₂, h₃, h₄, h₅, fun hΘ n e he E _ hE ↦ ?_, h₇⟩
    exact (exists_restriction_iff _ (fun _ _ ↦ Iff.rfl) fun _ _ ↦
      forall_congr' fun _ ↦ (D.carriesToColimits_iff K he _).symm).2 (h₆ hΘ (deltaOpVertex n) E hE)
  · intro Z ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ E _ hE
    have := Z.qcat_Y_cone
    let Z' : ColimitComparisonDatum 𝒦 D.bar :=
      ⟨Z.barK, Z.colimBarK, Z.Y_cone, Z.q_cone, Z.Θ, Z.mu, Z.pushforward⟩
    have h : IsColimitComparisonDatum 𝒦 D.bar
        (fun s _ ↦ CarriesToColimits (D.diagrams K s)) Z' := by
      refine ⟨h₁, h₂, h₃, h₄, h₅, fun hΘ s E _ hE ↦ ?_, h₇⟩
      obtain ⟨n, rfl⟩ := eq_deltaOpVertex s
      obtain ⟨e, he⟩ := D.exists_decomposition n
      have he := (he e).2 (.refl _)
      exact (exists_restriction_iff _ (fun _ _ ↦ Iff.rfl) fun _ _ ↦
        forall_congr' fun _ ↦ (D.carriesToColimits_iff K he _).symm).1 (h₆ hΘ n e he E hE)
    refine (exists_restriction_iff _ (fun _ _ ↦ Iff.rfl) fun _ _ ↦ forall_congr' fun _ ↦ ?_).2
      (H Z' h E hE).exists_isCategoricalEquivalence
    refine and_congr_right fun _ ↦ ⟨fun H s ↦ ?_, fun H n e he ↦ ?_⟩
    · obtain ⟨n, rfl⟩ := eq_deltaOpVertex s
      obtain ⟨e, he⟩ := D.exists_decomposition n
      have he := (he e).2 (.refl _)
      exact (D.carriesToColimits_iff K he _).2 (H n e he)
    · exact (D.carriesToColimits_iff K he _).1 (H (deltaOpVertex n))

end HABook
