module

public import HigherAlgebra.Quasicategory.EdgeTransport
public import HigherAlgebra.Quasicategory.FiberwiseRightAdjoints
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
public import HigherToposTheory.Chapter5.ColimitClosure
import HigherAlgebra.Fibrations.FiberMaps
import HigherAlgebra.Limits.FreeCocompletionRelations
import HigherAlgebra.Localization.FiberwiseLocalization
import HigherAlgebra.Localization.FiberwiseReflection
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Localization.RelativeReflection
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.FullSubcategory
import HigherAlgebra.Quasicategory.TransportNaturality
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter5.IdempotentCompletionKappaColimits
import HigherToposTheory.Chapter6.ColimitCompletion.Relations
import HigherToposTheory.Chapter6.ColimitPreservingFunctorAccessibility
import HigherToposTheory.Chapter6.TruncatedMorphismReflection
import HigherToposTheory.Chapter6.TruncationFiniteProducts
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Subcategories of the fibers of a coCartesian fibration

Let `q : E ⟶ S` be a coCartesian fibration and let `P s` be a property of the objects of each
fiber. The objects of `E` that have the property in their fiber span a full subcategory. We show
that it is again a coCartesian fibration in two cases. In the first case, the objects with the
property form a reflective subcategory of each fiber, and the transport functors preserve the edges
that the local objects invert. In the second case, the subcategory of each fiber is generated under
colimits by the image of a map over `S`, and the transport functors preserve these colimits.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Limits HigherAlgebra.Localization HigherAlgebra.Quasicategory HigherToposTheory
open HigherToposTheory.ColimitCompletion (edgeSource_yonedaEquiv_symm edgeTarget_yonedaEquiv_symm)
open HigherToposTheory.PresentableFibrations (strictFiber)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.CompactlyGeneratedLocalization
  (isFullyFaithful_comp isFullyFaithful_of_categoricalEquivalences)
open scoped Simplicial

universe u v

namespace HigherAlgebra.Fibrations

noncomputable section

variable {E S : SSet.{v}} (q : E ⟶ S)
  (P : ∀ s : S _⦋0⦌, ObjectProperty (strictFiber q s).HomotopyCategory)

private theorem isColimitDiagram_assoc {K A B C : SSet.{v}} {c : simplicialRightCone K ⟶ A}
    {f : A ⟶ B} {g : B ⟶ C} : IsColimitDiagram ((c ≫ f) ≫ g) ↔ IsColimitDiagram (c ≫ f ≫ g) :=
  iff_of_eq (congrArg (IsColimitDiagram (K := K)) (Category.assoc c f g))

/-- The objects of `E` that have the given property in their fiber. -/
def totalProperty : ObjectProperty E.HomotopyCategory := fun x ↦
  P _ (HomotopyCategory.mk (strictFiberVertex q (HomotopyCategory.objEquiv x) rfl))

variable {q P}

/-- An object of a fiber has the property in `E` if and only if it has it in the fiber. -/
private theorem totalProperty_fst {s : S _⦋0⦌} (x : (strictFiber q s) _⦋0⦌) :
    totalProperty q P (HomotopyCategory.mk ((pullback.fst q (SSet.const s)).app (op ⦋0⦌) x)) ↔
      P s (HomotopyCategory.mk x) := by
  have key {t : S _⦋0⦌} (ht : q.app (op ⦋0⦌) ((pullback.fst q (SSet.const s)).app (op ⦋0⦌) x) = t)
      (hs : t = s) : P t (HomotopyCategory.mk (strictFiberVertex q _ ht)) ↔
        P s (HomotopyCategory.mk x) := by
    subst hs
    rw [strictFiberVertex_fst_self q x]
  exact key rfl (strictFiber_over x)

/-- The property of the objects of a fiber that is induced by `totalProperty q P` is `P`. -/
private theorem fiberProperty_totalProperty (s : S _⦋0⦌) :
    fiberProperty q (totalProperty q P) s = P s := by
  ext x
  induction x using HomotopyCategory.rec with | mk x => exact totalProperty_fst x

variable (q P) in
/-- The full subcategory of `E` on the objects that have the given property in their fiber. -/
abbrev fiberwiseSubcategory : E.Subcomplex :=
  HigherToposTheory.fullSubcategory E (totalProperty q P)

/-- The fibers of `fiberwiseSubcategory q P` are the given full subcategories. -/
private theorem exists_fiberwiseSubcategory_fiberIso (s : S _⦋0⦌) :
    ∃ i : strictFiber ((fiberwiseSubcategory q P).ι ≫ q) s ≅
        (HigherToposTheory.fullSubcategory (strictFiber q s) (P s) : SSet.{v}),
      i.hom ≫ (HigherToposTheory.fullSubcategory (strictFiber q s) (P s)).ι =
        mapOnFibers rfl s := by
  let j := mapOnFibers (g := (fiberwiseSubcategory q P).ι) (p := q) rfl s
  let F := HigherToposTheory.fullSubcategory (strictFiber q s) (P s)
  have hj : Subcomplex.range j ≤ F := range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
    have h := ConcreteCategory.congr_hom (congr_app (baseChangeMap_fst
      (r := (fiberwiseSubcategory q P).ι) (q := q) rfl (SSet.const s)) (op ⦋0⦌)) x
    refine (totalProperty_fst (q := q) _).1 (h.symm ▸ ?_)
    exact (mem_fullSubcategory_obj_zero _ _).1
      ((pullback.fst ((fiberwiseSubcategory q P).ι ≫ q) (SSet.const s)).app (op ⦋0⦌) x).property
  have hF : Subcomplex.range (F.ι ≫ pullback.fst q (SSet.const s)) ≤ fiberwiseSubcategory q P :=
    range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (totalProperty_fst _).2 ((mem_fullSubcategory_obj_zero _ _).1 x.property)
  let inv : (F : SSet.{v}) ⟶ strictFiber ((fiberwiseSubcategory q P).ι ≫ q) s :=
    pullback.lift (Subcomplex.lift _ hF) (F.ι ≫ pullback.snd _ _) (by
      rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, Category.assoc, pullback.condition])
  have hinv : inv ≫ j = F.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, baseChangeMap_fst, ← Category.assoc, pullback.lift_fst,
        Subcomplex.lift_ι]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨⟨Subcomplex.lift j hj, inv, ?_, ?_⟩, Subcomplex.lift_ι _ hj⟩
  · apply pullback.hom_ext
    · rw [← cancel_mono (fiberwiseSubcategory q P).ι, Category.assoc, Category.assoc,
        ← baseChangeMap_fst (r := (fiberwiseSubcategory q P).ι) (q := q) rfl (SSet.const s)]
      change Subcomplex.lift j hj ≫ inv ≫ j ≫ _ = _
      rw [reassoc_of% hinv, ← Category.assoc, Subcomplex.lift_ι, Category.id_comp]
      exact baseChangeMap_fst (r := (fiberwiseSubcategory q P).ι) (q := q) rfl (SSet.const s)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [← cancel_mono F.ι, Category.assoc, Subcomplex.lift_ι, hinv, Category.id_comp]

/-- The isomorphism of the fibers of `fiberwiseSubcategory q P` with the given subcategories. -/
@[no_expose] def fiberwiseSubcategoryFiberIso (s : S _⦋0⦌) :
    strictFiber ((fiberwiseSubcategory q P).ι ≫ q) s ≅
      (HigherToposTheory.fullSubcategory (strictFiber q s) (P s) : SSet.{v}) :=
  (exists_fiberwiseSubcategory_fiberIso s).choose

/-- The isomorphism of fibers is compatible with the inclusions. -/
@[reassoc (attr := simp)]
theorem fiberwiseSubcategoryFiberIso_hom_ι (s : S _⦋0⦌) :
    (fiberwiseSubcategoryFiberIso (q := q) (P := P) s).hom ≫
      (HigherToposTheory.fullSubcategory (strictFiber q s) (P s)).ι =
        mapOnFibers rfl s :=
  (exists_fiberwiseSubcategory_fiberIso (q := q) (P := P) s).choose_spec

/-! ### Reflective subcategories -/

/-- The transport functors of `q` preserve the edges that are inverted by the objects with the
property `P`. -/
def PreservesLocalEdges (q : E ⟶ S)
    (P : ∀ s : S _⦋0⦌, ObjectProperty (strictFiber q s).HomotopyCategory) : Prop :=
  ∀ ⦃s t : S _⦋0⦌⦄ (g : Edge s t) ⦃F : strictFiber q s ⟶ strictFiber q t⦄
    ⦃H : strictFiber q s ⊗ Δ[1] ⟶ E⦄, IsEdgeTransport q g F H →
      ∀ u : (Δ[1] : SSet.{v}) ⟶ strictFiber q s,
        u ∈ arrowsInvertedBy (P s) → u ≫ F ∈ arrowsInvertedBy (P t)

variable [S.Quasicategory]

private theorem isLocalizationMorphism_fst (hq : IsCocartesianFibration q)
    (hT : PreservesLocalEdges q P) {s : S _⦋0⦌} {k : (Δ[1] : SSet.{v}) ⟶ strictFiber q s}
    (hk : IsLocalizationMorphism (P s) k) :
    IsLocalizationMorphism (totalProperty q P) (k ≫ pullback.fst q (SSet.const s)) := by
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
  have := quasicategory_strictFiber (p := q) s
  have hk' := (isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).1 hk
  refine isLocalizationMorphism_of_isEdgeTransport hq ((totalProperty_fst _).2 hk'.1) fun V g ↦ ?_
  obtain ⟨G, H, hG⟩ := exists_isEdgeTransport hq g
  exact ⟨G, H, hG, (congrArg (k ≫ G ∈ arrowsInvertedBy ·)
    (fiberProperty_totalProperty (q := q) (P := P) V)).mpr (hT g hG k hk'.2)⟩

omit [S.Quasicategory] in
/-- Every object of a fiber has a localization morphism in the fiber. -/
private theorem exists_localizationEdge (hq : IsCocartesianFibration q)
    (hP : ∀ s, IsReflectiveSubcategory (P s)) {s : S _⦋0⦌} (c : (strictFiber q s) _⦋0⦌) :
    ∃ (c' : (strictFiber q s) _⦋0⦌) (e : Edge c c'),
      IsLocalizationMorphism (P s) (SSet.yonedaEquiv.symm e.edge) := by
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
  have := quasicategory_strictFiber (p := q) s
  obtain ⟨k, hk₀, hk⟩ :=
    (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism (P s)).1 (hP s) c
  obtain ⟨r, rfl⟩ := SSet.yonedaEquiv.symm.surjective k
  obtain ⟨c₀, c', e, rfl⟩ := Edge.exists_of_simplex r
  obtain rfl := (edgeSource_yonedaEquiv_symm e).symm.trans hk₀
  exact ⟨c', e, hk⟩

omit [S.Quasicategory] in
private theorem exists_fst_eq (x : E _⦋0⦌) : ∃ (s : S _⦋0⦌) (c : (strictFiber q s) _⦋0⦌),
    (pullback.fst q (SSet.const s)).app (op ⦋0⦌) c = x :=
  ⟨_, _, strictFiberVertex_fst q x rfl⟩

private theorem isClosedUnderIsomorphisms_totalProperty (hq : IsCocartesianFibration q)
    [∀ s, (P s).IsClosedUnderIsomorphisms] (hP : ∀ s, IsReflectiveSubcategory (P s))
    (hT : PreservesLocalEdges q P) : (totalProperty q P).IsClosedUnderIsomorphisms := by
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
  have : E.Quasicategory := quasicategory_of_innerFibration q
  refine ⟨fun {x y} i hx ↦ ?_⟩
  induction x using HomotopyCategory.rec with | mk x => ?_
  induction y using HomotopyCategory.rec with | mk y => ?_
  obtain ⟨s, c, rfl⟩ := exists_fst_eq (q := q) y
  have := quasicategory_strictFiber (p := q) s
  obtain ⟨c', e, hk⟩ := exists_localizationEdge hq hP c
  have hc' := ((isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).1 hk).1
  rw [edgeTarget_yonedaEquiv_symm] at hc'
  have he := isLocalizationMorphism_fst hq hT hk
  rw [SSet.yonedaEquiv_symm_comp] at he
  let e' := e.map (pullback.fst q (SSet.const s))
  change IsLocalizationMorphism _ (SSet.yonedaEquiv.symm e'.edge) at he
  have key {A B C : E.HomotopyCategory} (i : A ≅ B) (f : B ⟶ C)
      (h : ∀ Z, Z = A ∨ Z = C → Function.Bijective fun r : C ⟶ Z ↦ f ≫ r) : IsIso f := by
    obtain ⟨r, hr⟩ := (h A (.inl rfl)).2 i.inv
    have hr' : r ≫ i.hom ≫ f = 𝟙 _ := (h C (.inr rfl)).1 (by
      change f ≫ r = _ at hr
      change f ≫ r ≫ i.hom ≫ f = f ≫ 𝟙 _
      rw [reassoc_of% hr, i.inv_hom_id_assoc, Category.comp_id])
    change f ≫ r = _ at hr
    exact ⟨r ≫ i.hom, by rw [reassoc_of% hr, i.inv_hom_id], by rw [Category.assoc, hr']⟩
  have : IsIso (homMk e') := key i _ fun Z hZ ↦ he.bijective_homMk_comp
    (hZ.elim (fun h ↦ h ▸ hx) fun h ↦ h ▸ (totalProperty_fst c').2 hc')
  obtain ⟨l, hl⟩ := exists_strictFiber_edge (p := q) e' (strictFiber_edge_over e)
    (isCocartesianEdge_of_isIso_homMk q e')
  have : IsIso (homMk l) := (isIso_homMk_iff_nonempty_invStruct l).2 hl
  exact (totalProperty_fst _).2 ((P s).prop_of_iso (asIso (homMk l)).symm hc')

/-- Suppose that the given full subcategories of the fibers are reflective and that the transport
functors preserve the local edges. Then these subcategories are the fibers of a coCartesian
fibration, and the reflectors are the fibers of a functor over `S`. -/
theorem exists_fiberwise_reflector (hq : IsCocartesianFibration q)
    [∀ s, (P s).IsClosedUnderIsomorphisms]
    {L : ∀ s, strictFiber q s ⟶
      (HigherToposTheory.fullSubcategory (strictFiber q s) (P s) : SSet.{v})}
    (hL : ∀ s, IsQuasicategoryLeftAdjoint (L s)
      (HigherToposTheory.fullSubcategory (strictFiber q s) (P s)).ι)
    (hT : PreservesLocalEdges q P) :
    IsCocartesianFibration ((fiberwiseSubcategory q P).ι ≫ q) ∧
    ∃ (R : E ⟶ (fiberwiseSubcategory q P : SSet.{v}))
      (hR : R ≫ (fiberwiseSubcategory q P).ι ≫ q = q),
      (∀ e : (Δ[1] : SSet.{v}) ⟶ E, IsCocartesianEdge q e →
        IsCocartesianEdge ((fiberwiseSubcategory q P).ι ≫ q) (e ≫ R)) ∧
      ∀ s, AreHomotopic (mapOnFibers hR s ≫ (fiberwiseSubcategoryFiberIso s).hom) (L s) := by
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
  have : E.Quasicategory := quasicategory_of_innerFibration q
  have hP (s) : IsReflectiveSubcategory (P s) := ⟨L s, hL s⟩
  have := isClosedUnderIsomorphisms_totalProperty hq hP hT
  obtain ⟨R, α, hR, hα, hαu⟩ := exists_reflection_over (P := totalProperty q P) hq fun x ↦ by
    obtain ⟨s, c, rfl⟩ := exists_fst_eq (q := q) x
    obtain ⟨c', e, hk⟩ := exists_localizationEdge hq hP c
    have he := isLocalizationMorphism_fst hq hT hk
    rw [SSet.yonedaEquiv_symm_comp] at he
    exact ⟨_, e.map (pullback.fst q (SSet.const s)), he, (isIso_homMk_iff_nonempty_invStruct _).2
      ⟨(Edge.InvStruct.invStructId s).ofEq (strictFiber_edge_over e).symm⟩⟩
  have hRadj : IsQuasicategoryLeftAdjoint R (fiberwiseSubcategory q P).ι :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨α, hαu⟩
  refine ⟨isCocartesianFibration_fullSubcategory_over hq hRadj hR, R, hR,
    fun _ he ↦ isCocartesianEdge_comp_reflector_over hRadj hR he, fun s ↦ ?_⟩
  have := quasicategory_strictFiber (p := q) s
  let := fullSubcategory_quasicategory (P s)
  refine .of_comp_isFullyFaithful (isFullyFaithful_fullSubcategory_ι (P s)) ?_
  rw [Category.assoc, fiberwiseSubcategoryFiberIso_hom_ι,
    mapOnFibers_comp hR rfl (by rw [Category.assoc, hR])]
  refine areHomotopic_restriction (P := totalProperty q P) α hα
    ((isUnit_iff_forall_isLocalizationMorphism α).1 hαu)
    (isLocalizationEndofunctor_of_leftAdjoint_fullSubcategory (hL s)) (fun k hk ↦ ?_)
    (baseChangeMap_fst _ _)
  rw [essentialImageProperty_of_leftAdjoint_fullSubcategory (hL s)] at hk
  exact isLocalizationMorphism_fst hq hT hk

/-- Suppose in addition that the fibers of `q` have small colimits and that the transport functors
of `q` preserve them. Then the transport functors of the reflective subcategory preserve small
colimits. -/
theorem preservesColimits_transport_of_reflector (hq : IsCocartesianFibration q)
    {L : ∀ s, strictFiber q s ⟶
      (HigherToposTheory.fullSubcategory (strictFiber q s) (P s) : SSet.{v})}
    (hL : ∀ s, IsQuasicategoryLeftAdjoint (L s)
      (HigherToposTheory.fullSubcategory (strictFiber q s) (P s)).ι)
    (hq' : IsCocartesianFibration ((fiberwiseSubcategory q P).ι ≫ q))
    {R : E ⟶ (fiberwiseSubcategory q P : SSet.{v})} (hR : R ≫ (fiberwiseSubcategory q P).ι ≫ q = q)
    (hRc : ∀ e : (Δ[1] : SSet.{v}) ⟶ E, IsCocartesianEdge q e →
      IsCocartesianEdge ((fiberwiseSubcategory q P).ι ≫ q) (e ≫ R))
    (hRL : ∀ s, AreHomotopic (mapOnFibers hR s ≫ (fiberwiseSubcategoryFiberIso s).hom) (L s))
    (hE : ∀ s, AdmitsColimitsIndexedBy smallShapes.{u, v} (strictFiber q s))
    (hF : ∀ ⦃s t : S _⦋0⦌⦄ (g : Edge s t) ⦃F : strictFiber q s ⟶ strictFiber q t⦄
      ⦃H : strictFiber q s ⊗ Δ[1] ⟶ E⦄, IsEdgeTransport q g F H →
        PreservesColimitsIndexedBy smallShapes.{u, v} F)
    {s t : S _⦋0⦌} {g : Edge s t} {F} {H}
    (h : IsEdgeTransport ((fiberwiseSubcategory q P).ι ≫ q) g F H) :
    PreservesColimitsIndexedBy smallShapes.{u, v} F := by
  have := quasicategory_fiber hq
  have : InnerFibration ((fiberwiseSubcategory q P).ι ≫ q) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq').1
  have := quasicategory_strictFiber (p := (fiberwiseSubcategory q P).ι ≫ q)
  have hL' (s) : IsQuasicategoryLeftAdjoint (mapOnFibers hR s)
      (mapOnFibers (g := (fiberwiseSubcategory q P).ι) (p := q) rfl s) := by
    let := fullSubcategory_quasicategory (P s)
    exact (hL s).of_categoricalEquivalences (categoricalEquivalences.id_mem _)
      (categoricalEquivalences.of_isIso (fiberwiseSubcategoryFiberIso s).hom)
      (by simpa using hRL s) (by simpa using .refl _)
  obtain ⟨G, K, hG⟩ := exists_isEdgeTransport hq g
  have hff : SimplicialMap.IsFullyFaithful
      (mapOnFibers (g := (fiberwiseSubcategory q P).ι) (p := q) rfl s) := by
    rw [← fiberwiseSubcategoryFiberIso_hom_ι]
    exact isFullyFaithful_comp (isFullyFaithful_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso _)) (isFullyFaithful_fullSubcategory_ι _)
  have hc := (hG.areHomotopic_comp_baseChangeMap hq' hR hRc h)
  intro C hC
  have : FunctorToTypes.Small.{u} C := hC
  refine ((hL' s).preservesSmallColimits_comp_iff hff fun {C} hC ↦ hE s (K := C) hC).1
    (fun {C} hC c hc' ↦ ?_)
  exact (isColimitDiagram_comp_iff_of_areHomotopic hc c).1
    (isColimitDiagram_assoc.1 ((hL' t).isColimitDiagram_comp _ (hF g hG hC c hc')))

/-! ### Subcategories generated under colimits -/

private theorem prop_of_isCocartesianEdge (hq : IsCocartesianFibration q)
    [∀ s, (P s).IsClosedUnderIsomorphisms]
    (hP : ∀ ⦃s t : S _⦋0⦌⦄ (g : Edge s t) ⦃F : strictFiber q s ⟶ strictFiber q t⦄
      ⦃H : strictFiber q s ⊗ Δ[1] ⟶ E⦄, IsEdgeTransport q g F H → ∀ c,
        P s (HomotopyCategory.mk c) → P t (HomotopyCategory.mk (F.app (op ⦋0⦌) c)))
    {x y : E _⦋0⦌} (e : Edge x y) (he : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge))
    (hx : totalProperty q P (HomotopyCategory.mk x)) :
    totalProperty q P (HomotopyCategory.mk y) := by
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
  have : E.Quasicategory := quasicategory_of_innerFibration q
  obtain ⟨s, c, rfl⟩ := exists_fst_eq (q := q) x
  obtain ⟨t, d, rfl⟩ := exists_fst_eq (q := q) y
  have := quasicategory_strictFiber (p := q) t
  let g : Edge s t := Edge.mk (e.map q).edge ((e.map q).src_eq.trans (strictFiber_over c))
    ((e.map q).tgt_eq.trans (strictFiber_over d))
  obtain ⟨F, H, hF⟩ := exists_isEdgeTransport hq g
  obtain ⟨f, -, hf, hfc⟩ := hF.exists_edge c
  obtain ⟨k, ⟨hk⟩, -, hk'⟩ := exists_invStruct_of_isCocartesianEdge (p := q) f e hfc he hf
  have : IsIso (homMk k) := (isIso_homMk_iff_nonempty_invStruct k).2 ⟨hk⟩
  obtain ⟨l, hl⟩ := exists_strictFiber_edge (p := q) k
    (hk'.trans (congrArg (S.σ 0) (strictFiber_over _))) (isCocartesianEdge_of_isIso_homMk q k)
  have : IsIso (homMk l) := (isIso_homMk_iff_nonempty_invStruct l).2 hl
  exact (totalProperty_fst d).2 ((P t).prop_of_iso (asIso (homMk l))
    (hP g hF c ((totalProperty_fst c).1 hx)))

/-- Let `y : X ⟶ E` be a functor over `S` that preserves coCartesian edges. Suppose that the fibers
of `q : E ⟶ S` have the colimits indexed by `𝒦` and that the transport functors preserve them. Then
the subcategories that are generated by the images of the fibers of `X` under these colimits are the
fibers of a coCartesian fibration, and its transport functors preserve these colimits. -/
theorem exists_fiberwise_colimitClosure (hq : IsCocartesianFibration q) {X : SSet.{v}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) {y : X ⟶ E} (hy : y ≫ q = p)
    (hyc : ∀ e : (Δ[1] : SSet.{v}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ y))
    {𝒦 : ObjectProperty SSet.{v}} (hE : ∀ s, AdmitsColimitsIndexedBy 𝒦 (strictFiber q s))
    (hF : ∀ ⦃s t : S _⦋0⦌⦄ (g : Edge s t) ⦃F : strictFiber q s ⟶ strictFiber q t⦄
      ⦃H : strictFiber q s ⊗ Δ[1] ⟶ E⦄, IsEdgeTransport q g F H →
        PreservesColimitsIndexedBy 𝒦 F) :
    ∃ (E' : SSet.{v}) (q' : E' ⟶ S) (y' : X ⟶ E') (hy' : y' ≫ q' = p),
      IsCocartesianFibration q' ∧
      (∀ e : (Δ[1] : SSet.{v}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q' (e ≫ y')) ∧
      (∀ s, ∃ i : strictFiber q' s ≅ (HigherToposTheory.fullSubcategory (strictFiber q s)
        (colimitClosure 𝒦 (mapOnFibers hy s)) : SSet.{v}),
          mapOnFibers hy' s ≫ i.hom = toColimitClosure 𝒦 (mapOnFibers hy s)) ∧
      ∀ ⦃s t : S _⦋0⦌⦄ (g : Edge s t) ⦃F : strictFiber q' s ⟶ strictFiber q' t⦄
        ⦃H : strictFiber q' s ⊗ Δ[1] ⟶ E'⦄, IsEdgeTransport q' g F H →
          PreservesColimitsIndexedBy 𝒦 F := by
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq).1
  have := quasicategory_strictFiber (p := q)
  have : E.Quasicategory := quasicategory_of_innerFibration q
  let P (s : S _⦋0⦌) := colimitClosure 𝒦 (mapOnFibers hy s)
  let A := fiberwiseSubcategory q P
  have hP {x x' : E _⦋0⦌} (e : Edge x x') := prop_of_isCocartesianEdge (P := P) hq
    (fun s t g F H hF' c hc ↦ by
      obtain ⟨T, K, hT⟩ := exists_isEdgeTransport hp g
      exact colimitClosure_app_of_areHomotopic (hF g hF')
        (hT.areHomotopic_comp_baseChangeMap hq hy hyc hF').symm hc) e
  have hq' : IsCocartesianFibration (A.ι ≫ q) := isCocartesianFibration_fullSubcategory_ι_comp hq hP
  have : InnerFibration (A.ι ≫ q) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hq').1
  have := quasicategory_strictFiber (p := A.ι ≫ q)
  let y' : X ⟶ (A : SSet.{v}) := Subcomplex.lift y (range_le_fullSubcategory_of_vertices _ _
    fun x ↦ by
      obtain ⟨s, c, rfl⟩ := exists_fst_eq (q := p) x
      have h := ConcreteCategory.congr_hom
        (congr_app (baseChangeMap_fst hy (SSet.const s)) (op ⦋0⦌)) c
      exact h ▸ (totalProperty_fst (P := P) _).2 (colimitClosure_app _ c))
  have hy'ι : y' ≫ A.ι = y := Subcomplex.lift_ι _ _
  have hy' : y' ≫ A.ι ≫ q = p := by rw [← Category.assoc, hy'ι, hy]
  have hι (e : (Δ[1] : SSet.{v}) ⟶ (A : SSet.{v})) (he : IsCocartesianEdge (A.ι ≫ q) e) :
      IsCocartesianEdge q (e ≫ A.ι) := by
    obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
    rw [SSet.yonedaEquiv_symm_comp]
    exact (isCocartesianEdge_fullSubcategory_ι_comp_iff_of_isCocartesianFibration hq hP
      (e := Edge.mk e rfl rfl)).1 he
  refine ⟨A, A.ι ≫ q, y', hy', hq', fun e he ↦ ?_,
    fun s ↦ ⟨fiberwiseSubcategoryFiberIso s, ?_⟩, fun s t g F H hF' K hK c hc ↦ ?_⟩
  · refine HigherAlgebra.Operads.isCocartesianEdge_comp _ _ _
      (isCocartesianEdge_fullSubcategory_ι (e ≫ y')) ?_
    rw [Category.assoc, hy'ι]
    exact hyc e he
  · rw [← cancel_mono (HigherToposTheory.fullSubcategory (strictFiber q s) (P s)).ι,
      toColimitClosure_ι, Category.assoc, fiberwiseSubcategoryFiberIso_hom_ι,
      mapOnFibers_comp hy' rfl (by rw [Category.assoc, hy'])]
    congr 1
  · obtain ⟨G, K', hG⟩ := exists_isEdgeTransport hq g
    have h (s) (c : simplicialRightCone K ⟶ strictFiber (A.ι ≫ q) s) : IsColimitDiagram c ↔
        IsColimitDiagram (c ≫ mapOnFibers (g := A.ι) (p := q) rfl s) := by
      let := fullSubcategory_quasicategory (P s)
      rw [← isColimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso (fiberwiseSubcategoryFiberIso s).hom) c,
        ← fiberwiseSubcategoryFiberIso_hom_ι, ← isColimitDiagram_assoc]
      exact ⟨preservesColimitsIndexedBy_colimitClosure_ι (hE s) _ hK _,
        isColimitDiagram_of_fullSubcategory _ _⟩
    have hFG := (hF'.areHomotopic_comp_baseChangeMap hq rfl hι hG).symm
    exact (h t _).2 (isColimitDiagram_assoc.2 ((isColimitDiagram_comp_iff_of_areHomotopic hFG c).1
      (isColimitDiagram_assoc.1 (hF g hG hK _ ((h s c).1 hc)))))

end

end HigherAlgebra.Fibrations
