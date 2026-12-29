module

public import HigherAlgebra.ColoredOperad.CommMonSection
public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.ColoredOperad.CocartesianOfSymmetricMonoidal
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import HigherAlgebra.Quasicategory.NerveSections
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors

/-!
# Commutative algebras in the nerve of a symmetric monoidal category

Let `C` be a symmetric monoidal category. The nerve of its category of operators lies over the nerve
of the category of finite pointed sets. The sections of this map that send inert edges to inert
edges are the commutative algebra objects of the nerve of `C`. They form the simplicial set
`algebraSubcomplex (𝟙 _) (nerveMap projection)`. This file shows that it is equivalent to the nerve
of the category of commutative monoid objects of `C`.

The ordinary category of these sections has the correct nerve by `exists_iso_mapsOverSubcomplex`. So
it is enough to show that the functor from commutative monoid objects to sections is an equivalence
of ordinary categories. A section sends inert edges to coCartesian edges only if its comparison maps
are isomorphisms, because the components of a coCartesian edge are isomorphisms. Hence the functor
is essentially surjective.
-/

public section

open CategoryTheory MonoidalCategory MonObj Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.ColoredOperad HigherAlgebra.ColoredOperad.Operators HigherAlgebra.Quasicategory
open HigherAlgebra.FinitePointed HigherAlgebra.ListTensor
open HigherToposTheory (nerveEdge overMappingSpace overMappingSpaceVertexEquiv)
open scoped Simplicial

universe v u

namespace HigherAlgebra.Operad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

variable (C) in
/-- The projection from the category of operators to finite pointed sets. -/
private noncomputable abbrev proj :
    (ofSymmetricMonoidal.{max u v} C).Operators ⥤ FinitePointed.{max u v} :=
  (ofSymmetricMonoidal.{max u v} C).projection

/-- The section of a commutative monoid object is a map of ∞-operads. -/
theorem isOperadMap_nerveMap_commMonSections (M : CommMon C) :
    IsOperadMap (𝟙 FinitePointed.nerve.{max u v})
      (nerveMap.{max u v, max u v} (ofSymmetricMonoidal.{max u v} C).projection)
      (nerveMap.{max u v, max u v} ((commMonSections.{max u v} C).obj M)) := by
  have h : nerveMap.{max u v, max u v} ((commMonSections.{max u v} C).obj M) ≫
    nerveMap.{max u v, max u v} (proj C) = 𝟙 _ := rfl
  refine ⟨h, fun e ⟨⟨S, T, f, he, hf⟩, _⟩ ↦ ?_⟩
  rw [Category.comp_id] at he
  subst he
  refine ⟨⟨S, T, f, by rw [Category.assoc, h, Category.comp_id], hf⟩, ?_⟩
  have hi (j : ULift.{max u v} (Fin T.arity)) :
      IsIso (iteratedMul η[M.X] μ[M.X] (fiberList f j)) := by
    obtain ⟨x, hx, hu⟩ := hf j
    obtain - | i := x
    · cases f.map_point.symm.trans hx
    have hp : [i].Perm (fiberList f j) := perm_fiberList (List.nodup_singleton i) fun k ↦
      List.mem_singleton.trans ⟨fun hk ↦ hk ▸ hx, fun hk ↦ Option.some_inj.1 (hu _ hk)⟩
    have : IsIso (iteratedMul η[M.X] μ[M.X] [i]) := by
      rw [iteratedMul_singleton (MonObj.mul_one M.X)]
      exact inferInstanceAs (IsIso (ρ_ M.X).hom)
    rw [← permute_iteratedMul M hp.symm (List.nodup_singleton i)]
    infer_instance
  let φ := ((commMonSections.{max u v} C).obj M).map f
  have hφ : (proj C).IsStronglyCocartesian ((proj C).map φ) φ :=
    @isStronglyCocartesian_ofTensor _ _ _ _ (of _ S fun _ ↦ M.X) (of _ T fun _ ↦ M.X) f _ hi
  have e : nerveEdge f ≫ nerveMap.{max u v, max u v} ((commMonSections.{max u v} C).obj M) =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ φ) :=
    (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ (nerveMap_app_mk₁ _ f))
  rw [e]
  exact isCocartesianEdge_nerveMap (proj C) φ

/-- If a section is a map of ∞-operads, then its comparison maps are isomorphisms. -/
theorem isIso_comparison (s : OperatorSection.{max u v} C)
    (h : IsOperadMap (𝟙 FinitePointed.nerve.{max u v})
      (nerveMap.{max u v, max u v} (ofSymmetricMonoidal.{max u v} C).projection)
      (nerveMap.{max u v, max u v} s.toFunctor)) (S i) : IsIso (s.comparison S i) := by
  have hρ : ρ S i = indicator [i] :=
    eq_indicator (perm_fiberList (List.nodup_singleton i) fun k ↦ by
      rw [ρ_toFun, List.mem_singleton]
      split_ifs with hk <;> simp_all)
  have hid (e : (Δ[1] : SSet.{max u v}) ⟶ FinitePointed.nerve.{max u v}) :
      HigherToposTheory.IsCocartesianEdge (𝟙 FinitePointed.nerve.{max u v}) e :=
    (HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
      fun n d c sq _ ↦ CommSq.HasLift.mk' ⟨c, by simpa using sq.w.symm, Category.comp_id _⟩
  have hc := (h.2 (nerveEdge (indicator [i]))
    ⟨⟨S, _, indicator [i], Category.comp_id _, hρ ▸ isInert_ρ S i⟩, hid _⟩).2
  have e : nerveEdge (indicator [i]) ≫ nerveMap.{max u v, max u v} s.toFunctor =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (s.toFunctor.map (indicator [i]))) :=
    (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ (nerveMap_app_mk₁ _ _))
  rw [e] at hc
  have := isIso_of_isCocartesianEdge (A := of _ S (s.obj S)) (B := of _ _ (s.obj _))
    (f := s.map (indicator [i])) hc ⟨0⟩
  rw [OperatorSection.comparison, OperatorSection.mul]
  infer_instance

variable (C) in
/-- The functor from commutative monoid objects to the category of sections that are maps of
∞-operads. -/
private noncomputable def toLifts : CommMon C ⥤ NerveLifts (𝟭 FinitePointed.{max u v}) (proj C)
    (IsOperadMap (𝟙 FinitePointed.nerve.{max u v}) (nerveMap.{max u v, max u v} (proj C))) :=
  (nerveLiftProperty _ _ _).lift
    (Functor.Fiber.inducedFunctor commMonSections_comp_projection)
    isOperadMap_nerveMap_commMonSections

private instance : (toLifts C).Faithful where
  map_injective {M N f g} h := by
    have h' : (commMonSections.{max u v} C).map f = (commMonSections.{max u v} C).map g :=
      congrArg (NerveLifts.forget _ _ _).map h
    exact (existsUnique_commMonSections_map_eq ((commMonSections.{max u v} C).map g)
      fun _ ↦ rfl).unique h' rfl

private instance : (toLifts C).Full where
  map_surjective {M N} θ := by
    let P := (Functor.whiskeringRight FinitePointed.{max u v} _ _).obj (proj C)
    let θ' : (commMonSections.{max u v} C).obj M ⟶ (commMonSections.{max u v} C).obj N :=
      (NerveLifts.forget _ _ _).map θ
    have hθ : P.IsHomLift (𝟙 (𝟭 _)) θ' := θ.hom.2
    have e : 𝟙 (𝟭 FinitePointed.{max u v}) = P.map θ' := @IsHomLift.eq_of_isHomLift _ _ _ _ P
      ((commMonSections.{max u v} C).obj M) ((commMonSections.{max u v} C).obj N) _ θ' hθ
    obtain ⟨f, hf, -⟩ := existsUnique_commMonSections_map_eq θ' fun S ↦
      (congrArg (fun t ↦ t.app S) e).symm
    exact ⟨f, ObjectProperty.hom_ext _ (Subtype.ext hf)⟩

private instance : (toLifts C).EssSurj where
  mem_essImage G := by
    obtain ⟨⟨G, hG⟩, hQ⟩ := G
    obtain ⟨s, rfl⟩ := OperatorSection.exists_toFunctor_eq G hG
    have := isIso_comparison s hQ
    obtain ⟨e, he⟩ := exists_iso_commMonSections s
    let P := (Functor.whiskeringRight FinitePointed.{max u v} _ _).obj (proj C)
    have h₁ : P.map e.hom = 𝟙 (𝟭 _) := NatTrans.ext (funext he)
    have h₂ : P.map e.inv = 𝟙 (𝟭 _) := by
      have h := P.map_comp e.inv e.hom
      rw [e.inv_hom_id, h₁, P.map_id] at h
      exact (Category.comp_id _).symm.trans h.symm
    have l₁ : P.IsHomLift (𝟙 (𝟭 _)) e.hom := h₁ ▸ IsHomLift.map (p := P) e.hom
    have l₂ : P.IsHomLift (𝟙 (𝟭 _)) e.inv := h₂ ▸ IsHomLift.map (p := P) e.inv
    exact ⟨s.toCommMon, ⟨(ObjectProperty.fullyFaithfulι _).preimageIso
      { hom := ⟨e.inv, l₂⟩
        inv := ⟨e.hom, l₁⟩
        hom_inv_id := Subtype.ext e.inv_hom_id
        inv_hom_id := Subtype.ext e.hom_inv_id }⟩⟩

private instance : (toLifts C).IsEquivalence where

/-- The isomorphism between the nerve of a category and the nerve of the category with raised
morphisms. -/
private def nerveULiftHom : nerve (CommMon C) ≅ nerve (ULiftHom.{max u v} (CommMon C)) where
  hom :=
    { app _ := ↾ fun s ↦ s ⋙ ULiftHom.up
      naturality _ _ _ := rfl }
  inv :=
    { app _ := ↾ fun s ↦ s ⋙ ULiftHom.down
      naturality _ _ _ := rfl }

variable (C) in
/-- The ∞-category of commutative algebra objects of the nerve of `C` is equivalent to the nerve of
the category of commutative monoid objects of `C`. The equivalence sends a commutative monoid object
to the nerve of its section. On morphisms it is given by the values of `commMonSections C`. -/
theorem exists_categoricalEquivalence_nerve_commMon :
    ∃ Φ : nerve (CommMon C) ⟶ (algebraSubcomplex (𝟙 FinitePointed.nerve.{max u v})
        (nerveMap.{max u v, max u v} (ofSymmetricMonoidal.{max u v} C).projection) :
          SSet.{max u v}),
      categoricalEquivalences Φ ∧
      (∀ M : CommMon C, (overMappingSpaceVertexEquiv _ _
        (Φ.app (op ⦋0⦌) (ComposableArrows.mk₀ M)).1).left =
          nerveMap ((commMonSections.{max u v} C).obj M)) ∧
      ∀ (S : FinitePointed.{max u v}) {M N : CommMon C} (f : M ⟶ N),
        ((Φ ≫ (algebraSubcomplex _ _).ι) ≫ Limits.pullback.fst _ _ ≫
          lift (SSet.const (ComposableArrows.mk₀ S)) (𝟙 _) ≫
            (ihom.ev FinitePointed.nerve).app _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
          ComposableArrows.mk₁ (((commMonSections.{max u v} C).map f).app S) := by
  let Q := IsOperadMap (𝟙 FinitePointed.nerve.{max u v}) (nerveMap.{max u v, max u v} (proj C))
  obtain ⟨L, hL⟩ := exists_iso_mapsOverSubcomplex (𝟭 FinitePointed.{max u v}) (proj C) Q
  have hL' : categoricalEquivalences L.hom := categoricalEquivalences.of_isIso L.hom
  let F : ULiftHom.{max u v} (CommMon C) ⥤ NerveLifts (𝟭 FinitePointed.{max u v}) (proj C) Q :=
    ULiftHom.down ⋙ toLifts C
  have hd : (ULiftHom.down : ULiftHom.{max u v} (CommMon C) ⥤ CommMon C).IsEquivalence :=
    inferInstanceAs (ULiftHom.equiv (C := CommMon C)).inverse.IsEquivalence
  have hF : F.IsEquivalence := Functor.isEquivalence_trans _ _
  let U := NerveLifts.forget (𝟭 FinitePointed.{max u v}) (proj C) Q
  let κ := HigherToposTheory.nerveFunctorCategoryComparison FinitePointed.{max u v}
    (ofSymmetricMonoidal.{max u v} C).Operators
  have h : (nerveULiftHom.hom ≫ nerveMap F ≫ L.hom) ≫ mapsOverInclusion _ _ Q =
      nerveULiftHom.hom ≫ nerveMap F ≫ nerveMap U ≫ κ := by
    rw [Category.assoc, Category.assoc, hL]
  refine ⟨nerveULiftHom.hom ≫ nerveMap F ≫ L.hom, ?_, fun M ↦ ?_, fun S M N f ↦ ?_⟩
  · exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ (HigherToposTheory.categoricalEquivalences_nerveMap F)
        hL')
  · have e₁ := (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) (ComposableArrows.mk₀ M)).trans
      (congrArg (κ.app (op ⦋0⦌))
        (show _ = nerveEquiv.symm ((commMonSections.{max u v} C).obj M) from
          ComposableArrows.ext₀ rfl))
    exact (functionSpaceVertexEquiv_symm_mapsOverInclusion _).symm.trans ((congrArg _ e₁).trans
      (HigherToposTheory.nerveFunctorCategoryComparison_vertex _))
  · have e := (congrArg (· ≫ lift (SSet.const (ComposableArrows.mk₀ S)) (𝟙 _) ≫
      (ihom.ev FinitePointed.nerve).app _) h).trans
        (show _ = nerveULiftHom.hom ≫ nerveMap F ≫ nerveMap U ≫
          nerveMap ((evaluation _ _).obj S) by
            rw [← nerveFunctorCategoryComparison_comp_ev]
            simp only [Category.assoc]
            rfl)
    refine (ConcreteCategory.congr_hom (congr_app e (op ⦋1⦌)) _).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end HigherAlgebra.Operad
