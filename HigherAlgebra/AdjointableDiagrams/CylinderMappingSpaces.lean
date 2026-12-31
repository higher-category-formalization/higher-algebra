module

public import HigherAlgebra.AdjointableDiagrams.CartesianCylinder
public import HigherAlgebra.AdjointableDiagrams.IntervalFibrations
import HigherAlgebra.MarkedSimplicialSet.MappingSpaceInclusion
import HigherAlgebra.Quasicategory.CocartesianLifts
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-!
# Maps to the Cartesian cylinder

Let `g : C ⟶ D` be a functor of ∞-categories, and let `K` be an ∞-category over the
interval with fiber `K₁` over `1`. The mapping space of `K` and the Cartesian cylinder of `g` over
the interval is the strict pullback of the mapping spaces of `K₁` and `C` and of `K` and `D`, if
this pullback is a Kan complex. This holds if `g` is a categorical fibration.
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory HomotopicalAlgebra Limits
open MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory (IsCocartesianEdge)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

noncomputable section

namespace HigherAlgebra.AdjointableDiagrams

namespace CartesianCylinder

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (g : C ⟶ D)

/-- The Cartesian cylinder of a functor between ∞-categories is an ∞-category. -/
instance quasicategory_cylinder : (cylinder g).Quasicategory :=
  have : InnerFibration (projection g) :=
    HigherToposTheory.CartesianIntervalCorrespondence.innerFibration_totalOver g
  quasicategory_of_innerFibration (projection g)

/-- The Cartesian cylinder as a marked fibration for the degenerate edges. -/
abbrev markedCylinder : MarkedFibration degenerateEdges.{u} := .ofMap (projection g)

end CartesianCylinder

end HigherAlgebra.AdjointableDiagrams

namespace HigherAlgebra.MarkedOver.MarkedFibration

open AdjointableDiagrams

/-- The marked edges of an ∞-category over the interval are invertible. -/
theorem edge_mem_equivalenceCore (K : MarkedFibration degenerateEdges.{u})
    {a : (Δ[1] : SSet.{u}) ⟶ K.1.obj.left.obj} (ha : a ∈ K.1.obj.left.marked) :
    SSet.yonedaEquiv a ∈ (equivalenceCore K.1.obj.left.obj).obj _ := by
  have := K.quasicategory_total
  have : InnerFibration K.1.obj.hom.hom := K.2.1
  obtain ⟨⟨s, hs⟩, ha'⟩ := K.2.2.1.le ha
  refine edge_mem_equivalenceCore_iff.2 (nonempty_invStruct_of_isCocartesianEdge
    (p := K.1.obj.hom.hom) (Edge.mk' (SSet.yonedaEquiv a)) ?_ ?_)
  · exact ((congrArg (HigherToposTheory.IsCocartesianEdge _)
      (SSet.yonedaEquiv.symm_apply_apply a)).mpr ha')
  · refine ⟨(Edge.InvStruct.invStructId s).ofEq ?_⟩
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp a K.1.obj.hom.hom)
    rw [← hs]
    exact congrArg (fun f : op ⦋0⦌ ⟶ op ⦋1⦌ ↦ (Δ[1] : SSet.{u}).map f s)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- An invertible edge over a degenerate edge is marked. -/
theorem mem_marked_of_mem_equivalenceCore (K : MarkedFibration degenerateEdges.{u})
    {a : (Δ[1] : SSet.{u}) ⟶ K.1.obj.left.obj} (h : a ≫ K.1.obj.hom.hom ∈ degenerateEdges)
    (ha : SSet.yonedaEquiv a ∈ (equivalenceCore K.1.obj.left.obj).obj _) :
    a ∈ K.1.obj.left.marked := by
  have : InnerFibration K.1.obj.hom.hom := K.2.1
  exact K.2.2.1.ge ⟨h, (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
    (isCocartesianEdge_of_invStruct _ a (edge_mem_equivalenceCore_iff.1 ha))⟩

end HigherAlgebra.MarkedOver.MarkedFibration

namespace HigherAlgebra.AdjointableDiagrams

open CartesianCylinder

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {g : C ⟶ D}

private theorem kanComplex_tensor (A B : SSet.{u}) [A.KanComplex] [B.KanComplex] :
    (A ⊗ B).KanComplex := by
  have : Fibration (terminalIsTerminal.from A) :=
    (isFibrant_iff_of_isTerminal _ terminalIsTerminal).1 inferInstance
  have h := IsPullback.of_isLimit_binaryFan_of_isTerminal
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct A B) terminalIsTerminal
  have : Fibration (pullback.snd (terminalIsTerminal.from A) (terminalIsTerminal.from B)) :=
    kanFibration_pullback_snd _ _
  have : Fibration (snd A B) := by
    have h' : h.isoPullback.hom ≫ pullback.snd _ _ = snd A B := h.isoPullback_hom_snd
    exact h' ▸ inferInstance
  exact isFibrant_of_fibration (snd A B)

/-- A map from the product of `K` and a Kan complex to an ∞-category over the interval comes from a
map to the mapping space. -/
private theorem exists_of_kanComplex (K M : MarkedFibration degenerateEdges.{u}) {J : SSet.{u}}
    [J.KanComplex] (H : K.1.obj.left.obj ⊗ J ⟶ M.1.obj.left.obj)
    (hH : H ≫ M.1.obj.hom.hom = fst _ _ ≫ K.1.obj.hom.hom) :
    ∃ ψ : J ⟶ (K.1 ⟶[SSet.{u}] M.1), uncurry (ψ ≫ homInclusion K.1 M.1) = H := by
  refine (exists_uncurry_comp_homInclusion_iff H).2 ⟨hH, fun a ha f ↦ ?_⟩
  have := K.quasicategory_total
  refine M.mem_marked_of_mem_equivalenceCore ?_ ?_
  · rw [Category.assoc, hH, CartesianMonoidalCategory.lift_fst_assoc]
    exact (K.2.2.1.le ha).1
  · let a' : (Δ[1] : SSet.{u}) ⟶ (equivalenceCore K.1.obj.left.obj : SSet.{u}) :=
      SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv a, K.edge_mem_equivalenceCore ha⟩
    have ha' : a' ≫ (equivalenceCore K.1.obj.left.obj).ι = a := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    have := kanComplex_equivalenceCore K.1.obj.left.obj
    have h : lift a f ≫ H = lift a' f ≫ (equivalenceCore K.1.obj.left.obj).ι ▷ J ≫ H := by
      rw [← ha']
      simp
    have : ((equivalenceCore K.1.obj.left.obj : SSet.{u}) ⊗ J).KanComplex :=
      kanComplex_tensor _ _
    rw [h, SSet.yonedaEquiv_comp]
    exact range_le_equivalenceCore_of_kanComplex _ _ ⟨_, rfl⟩

omit [C.Quasicategory] [D.Quasicategory] in
private theorem isPullback_aux {X M : SSet.{u}} (q : X ⟶ Δ[1])
    (hP : (pullback (equivalenceCoreMap ((ihom (pullback q one)).map g))
      (equivalenceCoreMap ((pre (pullback.fst q one)).app D))).KanComplex)
    (m : M ⟶ (ihom X).obj (cylinder g)) (hm : Mono m)
    (hp : ∀ {J : SSet.{u}} (h : J ⟶ M), uncurry (h ≫ m) ≫ projection g = fst _ _ ≫ q)
    (hp' : ∀ {J : SSet.{u}} [J.KanComplex] (H : X ⊗ J ⟶ cylinder g),
      H ≫ projection g = fst _ _ ≫ q → ∃ ψ : J ⟶ M, uncurry (ψ ≫ m) = H)
    (κ₀ : M ⟶ (equivalenceCore ((ihom X).obj (cylinder g)) : SSet.{u}))
    (h₀ : κ₀ ≫ (equivalenceCore _).ι = m)
    (κ₁ : M ⟶ (equivalenceCore ((ihom (pullback q one)).obj (pullback (projection g) one)) :
      SSet.{u}))
    (h₁ : κ₁ ≫ (equivalenceCore _).ι ≫ (ihom _).map (pullback.fst _ _) =
      m ≫ (pre (pullback.fst q one)).app _) :
    IsPullback (κ₁ ≫ equivalenceCoreMap ((ihom _).map (toLabel g)))
      (κ₀ ≫ equivalenceCoreMap ((ihom _).map (toBase g)))
      (equivalenceCoreMap ((ihom (pullback q one)).map g))
      (equivalenceCoreMap ((pre (pullback.fst q one)).app D)) := by
  let ι₁ : pullback q one ⟶ X := pullback.fst q one
  -- the two maps that belong to a map to the mapping space
  have hb {J : SSet.{u}} (h : J ⟶ M) :
      uncurry ((h ≫ κ₀ ≫ equivalenceCoreMap ((ihom X).map (toBase g))) ≫ (equivalenceCore _).ι) =
        uncurry (h ≫ m) ≫ toBase g := by
    rw [← uncurry_natural_right, ← h₀]
    simp only [Category.assoc, equivalenceCoreMap_ι]
  have hl {J : SSet.{u}} (h : J ⟶ M) :
      uncurry ((h ≫ κ₁ ≫ equivalenceCoreMap ((ihom (pullback q one)).map (toLabel g))) ≫
        (equivalenceCore _).ι) = uncurry (h ≫ κ₁ ≫ (equivalenceCore _).ι) ≫ toLabel g := by
    rw [← uncurry_natural_right]
    simp only [Category.assoc, equivalenceCoreMap_ι]
  have hι {J : SSet.{u}} (h : J ⟶ M) :
      uncurry (h ≫ κ₁ ≫ (equivalenceCore _).ι) ≫ pullback.fst _ _ =
        ι₁ ▷ J ≫ uncurry (h ≫ m) := by
    rw [← uncurry_natural_right, ← uncurry_pre_app]
    simp only [Category.assoc]
    exact congrArg (fun t ↦ uncurry (h ≫ t)) h₁
  let P := pullback (equivalenceCoreMap ((ihom (pullback q one)).map g))
    (equivalenceCoreMap ((pre ι₁).app D))
  have : P.KanComplex := hP
  have w : (κ₁ ≫ equivalenceCoreMap ((ihom (pullback q one)).map (toLabel g))) ≫
      equivalenceCoreMap ((ihom (pullback q one)).map g) =
        (κ₀ ≫ equivalenceCoreMap ((ihom X).map (toBase g))) ≫
          equivalenceCoreMap ((pre ι₁).app D) := by
    refine (cancel_mono (equivalenceCore _).ι).1 ?_
    have hn : (pre ι₁).app (cylinder g) ≫ (ihom (pullback q one)).map (toBase g) =
        (ihom X).map (toBase g) ≫ (pre ι₁).app D := ((pre ι₁).naturality (toBase g)).symm
    simp only [Category.assoc, equivalenceCoreMap_ι, equivalenceCoreMap_ι_assoc]
    rw [reassoc_of% h₀, ← hn, ← Functor.map_comp, toLabel_comp, Functor.map_comp, reassoc_of% h₁]
  let φ := pullback.lift _ _ w
  have hφ : Mono φ := by
    refine ⟨fun {J} h h' e ↦ ?_⟩
    have e₀ := congrArg (· ≫ pullback.snd _ _) e
    have e₁ := congrArg (· ≫ pullback.fst _ _) e
    simp only [φ, Category.assoc, pullback.lift_snd, pullback.lift_fst] at e₀ e₁
    refine (cancel_mono (m)).1 (uncurry_injective ?_)
    refine prod_hom_ext (hp h) (hp h') (hι h) (hι h') ?_ ?_
    · rw [← hb, ← hb, e₀]
    · rw [← hl, ← hl, e₁]
  obtain ⟨H, hH, h₂, h₃⟩ := exists_prod_hom (J := P) q
    (uncurry (pullback.snd _ _ ≫ (equivalenceCore _).ι))
    (uncurry (pullback.fst _ _ ≫ (equivalenceCore _).ι)) (by
      rw [← uncurry_natural_right, ← uncurry_pre_app, Category.assoc, Category.assoc,
        ← equivalenceCoreMap_ι, ← equivalenceCoreMap_ι, pullback.condition_assoc])
  obtain ⟨ψ, hψ⟩ := hp' H hH
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply pullback.hom_ext
    · refine (cancel_mono (equivalenceCore _).ι).1 (uncurry_injective ?_)
      rw [Category.assoc ψ, pullback.lift_fst, hl, Category.id_comp]
      exact h₃ _ ((hι ψ).trans (congrArg (_ ≫ ·) hψ))
    · refine (cancel_mono (equivalenceCore _).ι).1 (uncurry_injective ?_)
      rw [Category.assoc ψ, pullback.lift_snd, hb, Category.id_comp, hψ, h₂]
  have : IsIso φ := ⟨ψ, (cancel_mono φ).1 (by
    rw [Category.assoc, hψφ, Category.comp_id, Category.id_comp]), hψφ⟩
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso φ) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- The mapping space of `K` and the Cartesian cylinder is a pullback of mapping spaces. -/
theorem isPullback_mappingSpace_cylinder (K : MarkedFibration degenerateEdges.{u})
    (hP : (pullback (equivalenceCoreMap ((ihom (pullback K.1.obj.hom.hom one)).map g))
      (equivalenceCoreMap ((pre (pullback.fst K.1.obj.hom.hom one)).app D))).KanComplex)
    (κ₀ : (K.1 ⟶[SSet.{u}] (markedCylinder g).1) ⟶
      (equivalenceCore ((ihom K.1.obj.left.obj).obj (cylinder g)) : SSet.{u}))
    (h₀ : κ₀ ≫ (equivalenceCore _).ι = homInclusion K.1 (markedCylinder g).1)
    (κ₁ : (K.1 ⟶[SSet.{u}] (markedCylinder g).1) ⟶
      (equivalenceCore ((ihom (pullback K.1.obj.hom.hom one)).obj (pullback (projection g) one)) :
        SSet.{u}))
    (h₁ : κ₁ ≫ (equivalenceCore _).ι ≫ (ihom _).map (pullback.fst _ _) =
      homInclusion K.1 (markedCylinder g).1 ≫ (pre (pullback.fst K.1.obj.hom.hom one)).app _) :
    IsPullback (κ₁ ≫ equivalenceCoreMap ((ihom _).map (toLabel g)))
      (κ₀ ≫ equivalenceCoreMap ((ihom _).map (toBase g)))
      (equivalenceCoreMap ((ihom (pullback K.1.obj.hom.hom one)).map g))
      (equivalenceCoreMap ((pre (pullback.fst K.1.obj.hom.hom one)).app D)) := by
  have : InnerFibration (projection g) := MarkedFibration.innerFibration_interval _
  have hm (Z : MarkedFibration degenerateEdges.{u}) : Mono (homInclusion K.1 Z.1) := inferInstance
  exact isPullback_aux K.1.obj.hom.hom hP (homInclusion K.1 (markedCylinder g).1)
    (hm (markedCylinder g)) (fun h ↦ uncurry_comp_homInclusion_comp h)
    (fun H hH ↦ exists_of_kanComplex K (markedCylinder g) H hH) κ₀ h₀ κ₁ h₁

end HigherAlgebra.AdjointableDiagrams

end
