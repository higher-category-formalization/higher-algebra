module

public import HASpec.Ch04.S02.S04.I002
import HABook.Ch04.S02.S04.I001
import HigherAlgebra.Operads.CocartesianLifts
import HigherAlgebra.Module.FreeLeftModules.Extension
import HigherAlgebra.Module.FreeLeftModules.LeftModulePattern
import HigherAlgebra.Operad.Generalized.Families
import HigherAlgebra.Quasicategory.OverMappingPrecomposition
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.HomotopyCategoryOver
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma

open CategoryTheory HigherAlgebra HigherAlgebra.Quasicategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open HASpec.FreeLeftModules hiding ρ
open HigherAlgebra.FinitePointed (ρ)
open HigherAlgebra.Module (IsInertArrow isInertArrow_iff FreeModulePattern)
open HigherAlgebra.Nerve (WithIsolatedPoint restrictedValue valueMap)
open HigherAlgebra.Adjunction (isUniversalArrowAt_lift_comp isUniversalArrowAt_lift_iff)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration nerveEdge nerveVertex
  overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HABook

/-!
# Free left modules

A module is a map from `LM⊗` to `O` over `LM⊗`. We call a morphism of `LM⊗` strict if the ordered
preimage of every module element has one element, that is, if it does not use the action. A map on
the strict morphisms is a pair of an algebra and an object of `M`. The inclusion of the strict
morphisms has a right adjoint, which adds one algebra input to every module element, and its counit
at `m` is the action morphism. Hence the free module on `(A, M₀)` is a relative left Kan extension
along this inclusion, and the condition of a left Kan extension at `m` is the condition of
Definition 4.2.4.1.
-/

/-! ### Comparison of the two descriptions of `LM⊗` -/

/-- The identity on data, from `LM⊗` to the same category in the library. -/
private noncomputable def toLibrary : LMObj.{u} ⥤ BarrBeck.LMObj.{u} where
  obj X := ⟨X.base, X.isModule⟩
  map f := f

/-- The identity on data, from the category in the library to `LM⊗`. -/
private noncomputable def ofLibrary : BarrBeck.LMObj.{u} ⥤ LMObj.{u} where
  obj X := ⟨X.base, X.isModule⟩
  map f := f

/-- The identity on data, from `Assoc⊗` to the same category in the library. -/
private noncomputable def assocToLibrary : AssocObj.{u} ⥤ BarrBeck.AssocObj.{u} where
  obj X := ⟨X.base⟩
  map f := f

private instance : IsIso (nerveMap toLibrary.{u}) := ⟨nerveMap ofLibrary, rfl, rfl⟩

private instance : IsIso (nerveMap assocToLibrary.{u}) :=
  ⟨nerveMap { obj := fun X ↦ ⟨X.base⟩, map := fun f ↦ f }, rfl, rfl⟩

private instance : assocToLibrary.{u}.Full := ⟨fun f ↦ ⟨f, rfl⟩⟩

private instance : assocToLibrary.{u}.Faithful := ⟨fun h ↦ h⟩

/-- CoCartesian edges do not change under an isomorphism of categories. -/
private theorem isCocartesianEdge_nerveMap_iff {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [IsIso (nerveMap.{u, u} F)] (r : D ⥤ FinitePointed.{u}) {x y : C} (φ : x ⟶ y) :
    IsCocartesianEdge (nerveMap.{u, u} (F ⋙ r)) (nerveEdge φ) ↔
      IsCocartesianEdge (nerveMap.{u, u} r) (nerveEdge (F.map φ)) := by
  have h : IsPullback (nerveMap.{u, u} F) (nerveMap.{u, u} (F ⋙ r)) (nerveMap.{u, u} r) (𝟙 _) :=
    .of_horiz_isIso ⟨rfl⟩
  have h' : IsPullback (inv (nerveMap.{u, u} F)) (nerveMap.{u, u} r) (nerveMap.{u, u} (F ⋙ r))
      (𝟙 _) := .of_horiz_isIso ⟨by rw [IsIso.inv_comp_eq, Category.comp_id]; rfl⟩
  refine ⟨fun e ↦ HigherToposTheory.isCocartesianEdge_of_isPullback h' _ ?_,
    fun e ↦ HigherToposTheory.isCocartesianEdge_of_isPullback h _ ?_⟩
  · rwa [← nerveEdge_comp_nerveMap, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rwa [nerveEdge_comp_nerveMap]

private theorem isCocartesianLift_iff {X Y : LMObj.{u}} {φ : X ⟶ Y} {M N : FinitePointed.{u}}
    {f : M ⟶ N} : IsCocartesianLift (nerveMap.{u, u} lmForget) (nerve.edgeMk φ) f ↔
      IsCocartesianLift (nerveMap.{u, u} BarrBeck.lmForget) (nerve.edgeMk (toLibrary.map φ)) f :=
  and_congr ((iff_of_eq (congrArg (· = _) (nerveMap_app_mk₁ lmForget φ))).trans
    (iff_of_eq (congrArg (· = _) (nerveMap_app_mk₁ BarrBeck.lmForget (toLibrary.map φ)))).symm)
      (isCocartesianEdge_nerveMap_iff toLibrary BarrBeck.lmForget φ)

private theorem isInertArrow_toLibrary_iff {X Y : LMObj.{u}} {φ : X ⟶ Y} :
    IsInertArrow lmForget φ ↔ IsInertArrow BarrBeck.lmForget (toLibrary.map φ) := by
  rw [isInertArrow_iff, isInertArrow_iff]
  exact and_congr Iff.rfl (isCocartesianEdge_nerveMap_iff toLibrary BarrBeck.lmForget φ)

/-- The category `LM⊗` with the morphisms that do not use the action. -/
private abbrev StrictLM : Type u := Module.StrictLM.{u}

/-- The inclusion of the morphisms that do not use the action. -/
private noncomputable abbrev strictIncl : StrictLM.{u} ⥤ LMObj.{u} :=
  Module.strictIncl ⋙ ofLibrary

/-- The algebra objects and the module object `m`. -/
private noncomputable abbrev colors : WithIsolatedPoint AssocObj.{u} ⥤ StrictLM.{u} :=
  Module.strictColors assocToLibrary

/-- The pattern for the operad `LM⊗`. -/
private theorem nonempty_pattern : Nonempty (FreeModulePattern lmForget.{u} strictIncl colors) := by
  obtain ⟨H⟩ := Module.nonempty_freeModulePattern assocToLibrary.{u}
    fun X ↦ ⟨⟨X.base⟩, rfl⟩
  obtain ⟨_, h⟩ := BarrBeck.isInfinityOperad_lmMap.{u}.of_isIso (nerveMap toLibrary)
    (q := nerveMap.{u, u} lmForget) rfl
  exact ⟨{
    hasInertLifts := h.1
    hasSegalMappingSpaces := h.2.1
    J := H.J
    nonempty_J := H.nonempty_J
    c := H.c
    f := H.f
    existsUnique_f := H.existsUnique_f
    exists_f_eq_id := H.exists_f_eq_id
    isInertArrow_f := fun x j ↦ isInertArrow_toLibrary_iff.2 (H.isInertArrow_f x j)
    elements := H.elements
    f_elements := H.f_elements
    T := fun x ↦ H.T (toLibrary.obj x)
    ε := fun x ↦ H.ε (toLibrary.obj x)
    existsUnique_ε := fun x ↦ H.existsUnique_ε (toLibrary.obj x)
    exists_component := fun y b ↦ by
      obtain ⟨d, k, hk⟩ := H.exists_component y b
      exact ⟨d, k, isCocartesianLift_iff.2 hk⟩
    isInertArrow_of_ε := fun hφ _ hg ↦
      isInertArrow_toLibrary_iff.2 (H.isInertArrow_of_ε (isCocartesianLift_iff.1 hφ) hg)
    exists_eq_obj := fun hφ ↦ by
      obtain ⟨d, hd⟩ := H.exists_eq_obj (isCocartesianLift_iff.1 hφ)
      exact ⟨d, congrArg ofLibrary.obj hd⟩
    isIso_unit := H.isIso_unit }⟩

/-- The action morphism is a universal morphism to `m`. -/
private theorem existsUnique_comp_actMor {p : StrictLM.{u}} (g : strictIncl.obj p ⟶ objM) :
    ∃! h : p ⟶ ⟨toLibrary.obj objAM⟩, strictIncl.map h ≫ actMor = g :=
  Module.existsUnique_strict_comp (X := ⟨toLibrary.obj objAM⟩) (a := (⟨0⟩ : ULift (Fin 2)))
    (b := (⟨1⟩ : ULift (Fin 2))) (φ := toLibrary.map actMor) (p := p) (fun ⟨k⟩ ↦ by
      fin_cases k
      · exact .inl rfl
      · exact .inr rfl) rfl rfl rfl (toLibrary.map g)

/-- The projection from the free object on `m` is the action morphism, up to isomorphism. -/
private theorem exists_iso_cover (H : FreeModulePattern lmForget.{u} strictIncl colors) :
    ∃ g : (⟨toLibrary.obj objAM⟩ : StrictLM.{u}) ≅ H.T objM,
      strictIncl.map g.hom ≫ H.ε objM = actMor := by
  obtain ⟨g, hg, -⟩ := H.existsUnique_ε objM ⟨toLibrary.obj objAM⟩ actMor
  obtain ⟨k, hk, -⟩ := existsUnique_comp_actMor (H.ε objM)
  refine ⟨⟨g, k, (existsUnique_comp_actMor (p := ⟨toLibrary.obj objAM⟩) actMor).unique ?_
    (Category.id_comp _), (H.existsUnique_ε objM _ (H.ε objM)).unique ?_ (Category.id_comp _)⟩, hg⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (strictIncl.map g ≫ ·) hk).trans hg)
  · exact (Category.assoc _ _ _).trans ((congrArg (strictIncl.map k ≫ ·) hg).trans hk)

/-! ### Values of algebras and modules -/

/-- The two descriptions of the map that belongs to a vertex agree. -/
private theorem overMap_eq {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (FunOver a p) _⦋0⦌) :
    overMap F = (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left := by
  have h : (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv p a Δ[0]
      (SSet.yonedaEquiv.symm F)).val = uncurry (SSet.yonedaEquiv.symm F ≫
        pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a)) := rfl
  unfold overMap
  rw [overMappingSpaceVertexEquiv_left_eq, h, uncurry_natural_left, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerLeft, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-- The functor `restrictToAlgFun` is precomposition with `Assoc⊗ ⟶ LM⊗`. -/
private theorem ι_comp_restriction {O : SSet.{u}} (q : O ⟶ LM.{u})
    {c : FunOver (𝟙 LM.{u}) q ⟶ FunOver assocIncl q}
    (hc : c ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint assocIncl) =
      pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (𝟙 _)) ≫ (pre assocIncl).app O) :
    (LMod q).ι ≫ c = restrictToAlgFun q := by
  refine overMappingSpace_hom_ext (uncurry_injective ?_)
  rw [Category.assoc, hc, ← Category.assoc, uncurry_pre_app]
  refine Eq.trans ?_ (overMappingSpaceHomEquiv_val _ _ _)
  delta restrictToAlgFun
  refine Eq.trans ?_ (congrArg Subtype.val (Equiv.apply_symm_apply _ _)).symm
  exact congrArg (_ ≫ ·) (overMappingSpaceHomEquiv_val _ _ _).symm

/-- The functor `forgetToFiberM` is evaluation at `m`. -/
private theorem forgetToFiberM_fst {O : SSet.{u}} (q : O ⟶ LM.{u}) :
    forgetToFiberM q ≫ fiberMProj q =
      (LMod q).ι ≫ overEvaluation (𝟙 LM.{u}) q (nerveVertex objM) := by
  delta forgetToFiberM
  rw [pullback.lift_fst, overMappingSpaceHomEquiv_val, overEvaluation,
    ← Category.assoc (LMod q).ι, HigherToposTheory.comp_evalAtVertex]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst]
    exact (SSet.comp_const _ _).trans
      (congrArg (SSet.const (Y := LM.{u})) (ComposableArrows.ext₀ rfl))
  · simp

/-- A morphism over an inert map is a coCartesian edge of `LM⊗`. -/
private theorem isCocartesianEdge_lm {X Y : LMObj.{u}} {φ : X ⟶ Y}
    (hφ : IsInertArrow lmForget φ) : IsCocartesianEdge lmMap (nerveEdge φ) :=
  (isInertArrow_iff.1 hφ).2

/-- Over an inert morphism of `LM⊗`, coCartesian edges relative to `LM⊗` and relative to finite
pointed sets agree. -/
private theorem isCocartesianEdge_iff {O : SSet.{u}} [O.Quasicategory]
    {q : O ⟶ LM.{u}} (hq : IsCocartesianFibration q) {X Y : LMObj.{u}} {φ : X ⟶ Y}
    (hφ : IsInertArrow lmForget φ) {e : (Δ[1] : SSet.{u}) ⟶ O} (he : e ≫ q = nerveEdge φ) :
    IsCocartesianEdge q e ↔ IsCocartesianEdge (q ≫ lmMap) e := by
  refine ⟨fun h ↦ Operads.isCocartesianEdge_comp _ _ _ h (he.symm ▸ isCocartesianEdge_lm hφ),
    fun h ↦ ?_⟩
  have : InnerFibration (q ≫ lmMap) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory (q ≫ lmMap)).2 ‹_›
  refine Operads.isCocartesianEdge_of_comp_of_exists_lift q lmMap hq e h
    ⟨nerveEdge φ, ?_, ?_, isCocartesianEdge_lm hφ⟩
  · rw [he]
  · rw [← Category.assoc, he]

/-- The maps in `LMod(M)` are the maps that preserve inert morphisms. -/
private theorem isOperadMap_iff {O : SSet.{u}} [O.Quasicategory]
    {q : O ⟶ LM.{u}} (hq : IsCocartesianFibration q) (M : (FunOver (𝟙 LM.{u}) q) _⦋0⦌) :
    isOperadMap (𝟙 LM ≫ lmMap) (q ≫ lmMap) (overMap M) ↔
      Module.PreservesInert lmForget (𝟭 LMObj.{u}) M := by
  have hv {X Y : LMObj.{u}} (φ : X ⟶ Y) :
      SSet.yonedaEquiv.symm (valueMap M φ).edge = nerveEdge φ ≫ overMap M := by
    rw [Nerve.yonedaEquiv_symm_valueMap, overMap_eq]
  have hv' {X Y : LMObj.{u}} (φ : X ⟶ Y) : (nerveEdge φ ≫ overMap M) ≫ q = nerveEdge φ := by
    rw [Category.assoc, overMap_over, Category.comp_id]
  have hi {X Y : LMObj.{u}} (φ : X ⟶ Y) : nerveEdge φ ≫ lmMap = nerveEdge (lmForget.map φ) :=
    nerveEdge_comp_nerveMap _ _
  refine (and_iff_right (by rw [← Category.assoc, overMap_over])).trans ?_
  constructor
  · intro h X Y φ hφ
    change IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap M φ).edge)
    rw [hv, isCocartesianEdge_iff hq hφ (hv' φ)]
    refine (h (nerveEdge φ) ⟨⟨_, _, lmForget.map φ, ?_, (isInertArrow_iff.1 hφ).1⟩, ?_⟩).2
    · rw [Category.id_comp, hi]
    · rw [Category.id_comp]
      exact isCocartesianEdge_lm hφ
  · rintro h e ⟨⟨N, N', f, hf, hf'⟩, he⟩
    obtain ⟨X, Y, φ, rfl⟩ : ∃ (X Y : LMObj.{u}) (φ : X ⟶ Y), nerveEdge φ = e := by
      let a : ComposableArrows LMObj.{u} 1 := SSet.yonedaEquiv e
      exact ⟨_, _, a.hom, (congrArg _ (ComposableArrows.mk₁_hom a)).trans
        (Equiv.symm_apply_apply _ e)⟩
    rw [Category.id_comp] at he hf
    have hb : ComposableArrows.mk₁ (lmForget.map φ) = ComposableArrows.mk₁ f :=
      (SSet.yonedaEquiv (X := FinitePointed.nerve.{u})).symm.injective ((hi φ).symm.trans hf)
    have hX : X.base = N := congrArg (fun a ↦ a.obj 0) hb
    have hY : Y.base = N' := congrArg (fun a ↦ a.obj 1) hb
    subst hX hY
    obtain rfl : lmForget.map φ = f := mk₁_injective hb
    have hφ : IsInertArrow lmForget φ := isInertArrow_iff.2 ⟨hf', he⟩
    refine ⟨⟨_, _, lmForget.map φ, ?_, hf'⟩, ?_⟩
    · rw [← Category.assoc, hv', hi]
    · rw [← isCocartesianEdge_iff hq hφ (hv' φ), ← hv]
      exact h φ hφ

/-- The values of an algebra at the morphisms over inert maps are coCartesian. -/
private theorem isCocartesianEdge_algebra {O : SSet.{u}} [O.Quasicategory]
    {q : O ⟶ LM.{u}} (hq : IsCocartesianFibration q) (A : (AlgC q : SSet.{u}) _⦋0⦌)
    {X Y : AssocObj.{u}} (h : X ⟶ Y) (hh : IsInertArrow lmForget (assocToLM.map h)) :
    IsCocartesianEdge q (SSet.yonedaEquiv.symm (valueMap ((AlgC q).ι.app (op ⦋0⦌) A) h).edge) := by
  have hA : isOperadMap (assocIncl ≫ lmMap) (q ≫ lmMap) (overMap ((AlgC q).ι.app (op ⦋0⦌) A)) :=
    (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 A.property
  have hs := BarrBeck.isStronglyCocartesian_assoc_of_inert (assocToLibrary.map h)
    (isInertArrow_iff.1 hh).1
  rw [Nerve.yonedaEquiv_symm_valueMap, ← overMap_eq]
  have hv : (nerveEdge h ≫ overMap ((AlgC q).ι.app (op ⦋0⦌) A)) ≫ q =
      nerveEdge (assocToLM.map h) := by
    rw [Category.assoc, overMap_over]
    exact nerveEdge_comp_nerveMap _ _
  rw [isCocartesianEdge_iff hq hh hv]
  refine (hA.2 (nerveEdge h) ⟨⟨_, _, _, ?_, (isInertArrow_iff.1 hh).1⟩, ?_⟩).2
  · rw [← Category.assoc, show nerveEdge h ≫ assocIncl = _ from nerveEdge_comp_nerveMap _ _]
    exact nerveEdge_comp_nerveMap _ _
  · exact (isCocartesianEdge_nerveMap_iff assocToLibrary BarrBeck.assocForget h).2
      (isCocartesianLift_nerveMap (F := BarrBeck.assocForget) _ _ (h := hs)).2

/-! ### Comparison of the two descriptions of free modules -/

private theorem edgeOver_of_symm {O : SSet.{u}} {q : O ⟶ LM.{u}} {x y : O _⦋0⦌} {e : Edge x y}
    {X Y : LMObj.{u}} {f : X ⟶ Y} (h : SSet.yonedaEquiv.symm e.edge ≫ q = nerveEdge f) :
    EdgeOver q e f :=
  (SSet.yonedaEquiv (X := LM.{u})).symm.injective
    ((SSet.yonedaEquiv_symm_comp e.edge q).symm.trans h)

/-- The edges of the fiber lie over the identity of `m`. -/
private theorem fiberEdge_over {O : SSet.{u}} {q : O ⟶ LM.{u}} {x y : (fiberM q) _⦋0⦌}
    (f : Edge x y) : (SSet.yonedaEquiv.symm f.edge ≫ fiberMProj q) ≫ q = nerveEdge (𝟙 objM) := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, Nerve.nerveEdge_id]
  exact (SSet.comp_const _ _).trans
    (congrArg (SSet.const (Y := LM.{u})) (ComposableArrows.ext₀ rfl))

/-- A triangle of edges as a map of simplicial sets. -/
private theorem triangle_faces {O : SSet.{u}} {x y z : O _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (τ : Edge.CompStruct e f g) :
    stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm τ.simplex = SSet.yonedaEquiv.symm e.edge ∧
    stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm τ.simplex = SSet.yonedaEquiv.symm f.edge ∧
    stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm τ.simplex = SSet.yonedaEquiv.symm g.edge :=
  ⟨(stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ τ.d₂),
    (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ τ.d₀),
    (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ τ.d₁)⟩

private theorem triangle_over {O : SSet.{u}} {q : O ⟶ LM.{u}} {x y z : O _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {g : Edge x z} (τ : Edge.CompStruct e f g) {X Y Z : LMObj.{u}} {a : X ⟶ Y}
    {b : Y ⟶ Z} (he : EdgeOver q e a) (hf : EdgeOver q f b) :
    SSet.yonedaEquiv.symm τ.simplex ≫ q = nerveTwoSimplex a b :=
  (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ (he.app_simplex hf τ))

/-- The free modules are described by any projections, composites and action. -/
private theorem isFreeLeftModule_iff {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ LM.{u}}
    (hq : isOperadCocartesianFibration lmMap q) {Mbar : (LMod q : SSet.{u}) _⦋0⦌}
    {M₀ : (fiberM q) _⦋0⦌} {lam : Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) Mbar)}
    {x y a m₀ m m' : O _⦋0⦌} {e : Edge x y} {μA : Edge y a} {μM : Edge y m} {μ : Edge y m'}
    {pA : Edge x a} {pM : Edge x m₀} {l : Edge m₀ m} {d : Edge x m} {c : Edge x m'}
    (τA : Edge.CompStruct e μA pA) (τM : Edge.CompStruct e μM d) (τF : Edge.CompStruct pM l d)
    (τ : Edge.CompStruct e μ c) (he : EdgeOver q e (𝟙 objAM)) (hpM : EdgeOver q pM ρM)
    (hpA : IsCocartesianEdge q (SSet.yonedaEquiv.symm pA.edge))
    (hpM' : IsCocartesianEdge q (SSet.yonedaEquiv.symm pM.edge))
    (hμA : SSet.yonedaEquiv.symm μA.edge = nerveEdge ρA ≫ overMap ((LMod q).ι.app (op ⦋0⦌) Mbar))
    (hμM : SSet.yonedaEquiv.symm μM.edge = nerveEdge ρM ≫ overMap ((LMod q).ι.app (op ⦋0⦌) Mbar))
    (hμ : SSet.yonedaEquiv.symm μ.edge = nerveEdge actMor ≫ overMap ((LMod q).ι.app (op ⦋0⦌) Mbar))
    (hl : SSet.yonedaEquiv.symm l.edge = SSet.yonedaEquiv.symm lam.edge ≫ fiberMProj q) :
    IsFreeLeftModule q Mbar M₀ lam ↔ IsCocartesianEdge q (SSet.yonedaEquiv.symm c.edge) := by
  have hm {X Y : LMObj.{u}} (f : X ⟶ Y) {x y : O _⦋0⦌} {e : Edge x y}
      (h : SSet.yonedaEquiv.symm e.edge = nerveEdge f ≫ overMap ((LMod q).ι.app (op ⦋0⦌) Mbar)) :
      EdgeOver q e f :=
    edgeOver_of_symm (by rw [h, Category.assoc, overMap_over, Category.comp_id])
  have hl' : EdgeOver q l (𝟙 objM) := edgeOver_of_symm (by rw [hl, fiberEdge_over])
  obtain ⟨hA₂, hA₀, hA₁⟩ := triangle_faces τA
  obtain ⟨hM₂, hM₀, hM₁⟩ := triangle_faces τM
  obtain ⟨hF₂, hF₀, hF₁⟩ := triangle_faces τF
  obtain ⟨h₂, h₀, h₁⟩ := triangle_faces τ
  rw [← h₁]
  exact (((freeLeftModule O q hq Mbar M₀ lam).2.1 _ _ _ _ _ _ _
    ⟨triangle_over τA he (hm _ hμA), hA₂, hA₀.trans hμA, hA₁ ▸ hpA,
      triangle_over τM he (hm _ hμM), hM₂, hM₀.trans hμM, hM₁,
      triangle_over τF hpM hl', hF₂, hpM', hF₀.trans hl, hF₁,
      triangle_over τ he (hm _ hμ), h₂, h₀.trans hμ⟩).1)

/-- The composite of a coCartesian edge with an equivalence is coCartesian. -/
private theorem isCocartesianEdge_of_comp_isIso {O : SSet.{u}} [O.Quasicategory] {q : O ⟶ LM.{u}}
    [InnerFibration q] {x y z : O _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (h : homMk e ≫ homMk f = homMk g) (he : IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge))
    (hf : IsIso (homMk f)) : IsCocartesianEdge q (SSet.yonedaEquiv.symm g.edge) :=
  (isCocartesianEdge_iff_of_compStruct (nonempty_compStruct_iff.2 h).some he).1
    (isCocartesianEdge_of_isIso_homMk q f)

/-- Restriction along `Assoc⊗ ⟶ LM⊗`, along the strict morphisms, and the value at `m`. -/
private structure Restrictions {O : SSet.{u}} (q : O ⟶ LM.{u}) where
  res : FunOver (𝟙 LM.{u}) q ⟶ FunOver (nerveMap strictIncl) q
  κ₁ : FunOver (nerveMap strictIncl) q ⟶ FunOver assocIncl q
  κ₂ : FunOver (nerveMap strictIncl) q ⟶ fiberM q
  hres : res ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (nerveMap strictIncl)) =
    pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (𝟙 _)) ≫
      (pre (nerveMap strictIncl)).app O
  hκ₁ : κ₁ ≫ pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint assocIncl) =
    pullback.fst ((ihom _).map q) (functionSpaceDiagramPoint (nerveMap strictIncl)) ≫
      (pre (nerveMap (WithIsolatedPoint.incl AssocObj.{u} ⋙ colors))).app O
  hκ₂ : κ₂ ≫ pullback.fst _ _ =
    overEvaluation (nerveMap strictIncl) q (nerveVertex (colors.obj .isolated))

/-- The restrictions exist. -/
private theorem exists_restrictions {O : SSet.{u}} (q : O ⟶ LM.{u}) :
    Nonempty (Restrictions q) := by
  obtain ⟨res, hres, -⟩ := exists_overMappingSpace_precomp (p := q) (nerveMap strictIncl.{u})
    (a := nerveMap strictIncl) (b := 𝟙 LM.{u}) (Category.comp_id _)
  obtain ⟨κ₁, hκ₁, -⟩ := exists_overMappingSpace_precomp (p := q)
    (nerveMap (WithIsolatedPoint.incl AssocObj.{u} ⋙ colors)) (a := assocIncl)
    (b := nerveMap strictIncl) rfl
  exact ⟨⟨res, κ₁, pullback.lift (overEvaluation _ q (nerveVertex (colors.obj .isolated)))
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [overEvaluation_comp]
      exact (congrArg (SSet.const (Y := LM.{u})) (ComposableArrows.ext₀ rfl)).trans
        (SSet.comp_const _ _).symm), hres, hκ₁, pullback.lift_fst _ _ _⟩⟩

namespace Restrictions

variable {O : SSet.{u}} {q : O ⟶ LM.{u}} (R : Restrictions q)

/-- The functor to algebras factors through the restriction to strict morphisms. -/
private theorem ι_comp_κ₁ : (LMod q).ι ≫ R.res ≫ R.κ₁ = restrictToAlgFun q := by
  refine ι_comp_restriction q ?_
  rw [Category.assoc, R.hκ₁, ← Category.assoc, R.hres, Category.assoc]
  exact congrArg (_ ≫ ·) (NatTrans.congr_app (pre_map _ _) O).symm

/-- The functor to the fiber factors through the restriction to strict morphisms. -/
private theorem ι_comp_κ₂ : (LMod q).ι ≫ R.res ≫ R.κ₂ = forgetToFiberM q := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [forgetToFiberM_fst, Category.assoc, Category.assoc, R.hκ₂,
    Nerve.overEvaluation_restriction R.hres]
  rfl

/-- The two descriptions of free modules agree. -/
private theorem isFreeLeftModule_iff_isCocartesianAt [O.Quasicategory]
    (hq : isOperadCocartesianFibration lmMap q)
    (H : FreeModulePattern lmForget.{u} strictIncl colors) {Mbar : (LMod q : SSet.{u}) _⦋0⦌}
    {M₀ : (fiberM q) _⦋0⦌} {lam : Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) Mbar)}
    {lam' : Edge M₀ ((R.res ≫ R.κ₂).app (op ⦋0⦌) ((LMod q).ι.app (op ⦋0⦌) Mbar))}
    (hl : lam'.edge = lam.edge)
    (S : Module.ModuleSource lmForget R.res R.κ₁ R.κ₂ ((LMod q).ι.app (op ⦋0⦌) Mbar) lam') :
    IsFreeLeftModule q Mbar M₀ lam ↔ H.IsCocartesianAt R.hres S.arrow objM := by
  have := HASpec.FreeLeftModules.quasicategory_fiberM hq.1
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨g, hg⟩ := exists_iso_cover H
  let M := (LMod q).ι.app (op ⦋0⦌) Mbar
  let p : StrictLM.{u} := ⟨toLibrary.obj objAM⟩
  let fA : p ⟶ colors.obj (.of objOneA) := ⟨ρA, fun _ h ↦ by cases h⟩
  let fM : p ⟶ colors.obj .isolated := ⟨ρM, fun _ _ ↦ ⟨_, rfl⟩⟩
  have hfA : IsInertArrow lmForget (strictIncl.map fA) :=
    isInertArrow_toLibrary_iff.2 <| (Module.isInertArrow_lmForget_iff _).2 fun _ ↦ ⟨_, rfl⟩
  have hfM : IsInertArrow lmForget (strictIncl.map fM) :=
    isInertArrow_toLibrary_iff.2 <| (Module.isInertArrow_lmForget_iff _).2 fun _ ↦ ⟨_, rfl⟩
  let e := restrictedValue R.hres S.arrow p
  obtain ⟨pA, ⟨τA⟩⟩ := exists_compStruct e (valueMap M ρA)
  obtain ⟨d, ⟨τM⟩⟩ := exists_compStruct e (valueMap M ρM)
  obtain ⟨c, ⟨τ⟩⟩ := exists_compStruct e (valueMap M actMor)
  have he : EdgeOver q e (𝟙 objAM) := edgeOver_of_symm (by
    rw [Nerve.yonedaEquiv_symm_restrictedValue, Category.assoc, overEvaluation_comp,
      Nerve.nerveEdge_id]
    exact (SSet.comp_const _ _).trans
      (congrArg (SSet.const (Y := LM.{u})) (ComposableArrows.ext₀ rfl)))
  -- the projection to the algebra
  have hA₁ : IsIso (homMk (restrictedValue R.hres S.arrow (colors.obj (.of objOneA)))) :=
    S.isIso_restrictedValue R.hres R.hκ₁ objOneA
  have hpA : IsCocartesianEdge q (SSet.yonedaEquiv.symm pA.edge) :=
    isCocartesianEdge_of_comp_isIso ((Nerve.homMk_restrictedValue_naturality R.hres S.arrow
      fA).trans (homMk_comp_homMk τA)) (S.preservesInert fA hfA) hA₁
  -- the projection to the module
  have hβ := S.isIso_β₂
  obtain ⟨β, hβ'⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (@inv _ _ _ _ (homMk S.β₂) hβ)
  have hκ (F : (FunOver (nerveMap strictIncl) q) _⦋0⦌) :
      (fiberMProj q).app (op ⦋0⦌) (R.κ₂.app (op ⦋0⦌) F) =
        (overEvaluation (nerveMap strictIncl) q
          (nerveVertex (colors.obj .isolated))).app (op ⦋0⦌) F :=
    ConcreteCategory.congr_hom (congr_app R.hκ₂ (op ⦋0⦌)) F
  obtain ⟨σ⟩ := nonempty_compStruct_iff.2 (show homMk β ≫ homMk lam' = homMk (S.arrow.map R.κ₂) from
    (congrArg (homMk β ≫ ·) S.comp₂.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ homMk (S.arrow.map R.κ₂)) ((congrArg (· ≫ homMk S.β₂) hβ').trans
        (@IsIso.inv_hom_id _ _ _ _ _ hβ))).trans (Category.id_comp _))))
  have hM : (fiberMProj q).app (op ⦋0⦌) ((R.res ≫ R.κ₂).app (op ⦋0⦌) M) =
      (overEvaluation (𝟙 LM.{u}) q (nerveVertex objM)).app (op ⦋0⦌) M :=
    (hκ (R.res.app (op ⦋0⦌) M)).trans
      (Nerve.overEvaluation_restriction_app R.hres (colors.obj .isolated) M)
  let b := (β.map (fiberMProj q)).ofEq (hκ S.F) rfl
  let l := (lam'.map (fiberMProj q)).ofEq rfl hM
  have hb : IsIso (homMk b) := by
    have h : IsIso (homMk β) := hβ'.symm ▸ @IsIso.inv_isIso _ _ _ _ _ hβ
    have h' : IsIso (homMk (β.map (fiberMProj q))) :=
      @Functor.map_isIso _ _ _ _ _ _ (mapHomotopyCategory (fiberMProj q)) _ h
    exact (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff b).1
      ((HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff (β.map (fiberMProj q))).2 h')
  have hv : ((S.arrow.map R.κ₂).map (fiberMProj q)).edge =
      (restrictedValue R.hres S.arrow (colors.obj .isolated)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Nerve.yonedaEquiv_symm_restrictedValue, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, R.hκ₂]
  have σ' : Edge.CompStruct b l (restrictedValue R.hres S.arrow (colors.obj .isolated)) :=
    (σ.map (fiberMProj q)).ofEq rfl rfl hv
  obtain ⟨pM, ⟨τ'⟩⟩ := exists_compStruct (valueMap S.F fM) b
  have hpM : IsCocartesianEdge q (SSet.yonedaEquiv.symm pM.edge) :=
    isCocartesianEdge_of_comp_isIso (homMk_comp_homMk τ') (S.preservesInert fM hfM) hb
  have hb' : EdgeOver q b (𝟙 objM) := edgeOver_of_symm
    ((congrArg (· ≫ q) (SSet.yonedaEquiv_symm_comp _ _)).symm.trans (fiberEdge_over β))
  have hfM' : EdgeOver q (valueMap S.F fM) ρM := edgeOver_of_symm
    ((Nerve.valueMap_over S.F fM).trans (nerveEdge_comp_nerveMap _ _))
  have hpM' : EdgeOver q pM ρM := (Category.comp_id ρM.{u}) ▸ hfM'.comp τ' hb'
  obtain ⟨τF⟩ := nonempty_compStruct_iff.2 (show homMk pM ≫ homMk l = homMk d by
    rw [← homMk_comp_homMk τ', Category.assoc, homMk_comp_homMk σ', ← homMk_comp_homMk τM]
    exact Nerve.homMk_restrictedValue_naturality R.hres S.arrow fM)
  have hv {X Y : LMObj.{u}} (f : X ⟶ Y) : SSet.yonedaEquiv.symm (valueMap M f).edge =
      nerveEdge f ≫ overMap ((LMod q).ι.app (op ⦋0⦌) Mbar) := by
    rw [Nerve.yonedaEquiv_symm_valueMap, overMap_eq]
  rw [isFreeLeftModule_iff hq τA τM τF τ he hpM' hpA hpM (hv _) (hv _) (hv _)
    ((SSet.yonedaEquiv_symm_comp _ _).symm.trans
      (congrArg (fun k ↦ SSet.yonedaEquiv.symm k ≫ fiberMProj q) hl))]
  exact (H.isCocartesianAt_iff_of_iso R.hres g hg (homMk_comp_homMk τ)).symm

/-- The arrow `lam` satisfies Definition 4.2.4.1 if and only if it exhibits the module as the free
module in the sense of the library. -/
private theorem isFreeLeftModule_iff_isFree [O.Quasicategory]
    [(FunOver (nerveMap strictIncl.{u}) q).Quasicategory] [(FunOver assocIncl q).Quasicategory]
    [(FunOver assocIncl q ⊗ fiberM q).Quasicategory] (hq : isOperadCocartesianFibration lmMap q)
    (H : FreeModulePattern lmForget.{u} strictIncl colors) {Mbar : (LMod q : SSet.{u}) _⦋0⦌}
    (hM : Module.PreservesInert lmForget (𝟭 LMObj.{u})
      ((LMod q).ι.app (op ⦋0⦌) Mbar))
    {M₀ : (fiberM q) _⦋0⦌} {lam : Edge M₀ ((forgetToFiberM q).app (op ⦋0⦌) Mbar)}
    {lam' : Edge M₀ ((R.res ≫ R.κ₂).app (op ⦋0⦌) ((LMod q).ι.app (op ⦋0⦌) Mbar))}
    (hl : lam'.edge = lam.edge) :
    IsFreeLeftModule q Mbar M₀ lam ↔ H.IsFree R.κ₁ R.hres lam' := by
  refine ⟨fun h ↦ ?_, fun ⟨S, hS⟩ ↦ (R.isFreeLeftModule_iff_isCocartesianAt hq H hl S).2 hS⟩
  have ha : nerveMap (WithIsolatedPoint.incl AssocObj.{u} ⋙ colors ⋙ strictIncl) = assocIncl := rfl
  have hv : nerveVertex (strictIncl.obj (colors.obj .isolated)) =
    (nerveEquiv.symm objM : LM.{u} _⦋0⦌) := ComposableArrows.ext₀ rfl
  obtain ⟨S⟩ := Module.nonempty_moduleSource H hq.1 hq.2 ha hv R.hres
    R.hκ₁ R.hκ₂ hM lam'
  exact ⟨S, (R.isFreeLeftModule_iff_isCocartesianAt hq H hl S).1 h⟩

end Restrictions

/-- A module whose algebra is `A` comes from a module over `A`. -/
private theorem exists_moduleOfAlgebra {O : SSet.{u}} {q : O ⟶ LM.{u}}
    {A : (AlgC q : SSet.{u}) _⦋0⦌} {M : (LMod q : SSet.{u}) _⦋0⦌}
    (h : (restrictToAlgFun q).app (op ⦋0⦌) M = (AlgC q).ι.app (op ⦋0⦌) A) :
    ∃ M' : (LModOfAlg q A) _⦋0⦌, (lModOfAlgToLMod q A).app (op ⦋0⦌) M' = M := by
  let l : (Δ[0] : SSet.{u}) ⟶ LModOfAlg q A :=
    pullback.lift (SSet.yonedaEquiv.symm M) (𝟙 _) (by
      rw [SSet.yonedaEquiv_symm_comp, h, Category.id_comp, SSet.yonedaEquiv_symm_zero])
  refine ⟨SSet.yonedaEquiv l, ?_⟩
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem quasicategory_funOver {O P : SSet.{u}} {q : O ⟶ LM.{u}} [InnerFibration q]
    (a : P ⟶ LM.{u}) : (FunOver a q).Quasicategory :=
  have : InnerFibration (Over.mk q).hom := ‹_›
  HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _

/-- HA 4.2.4.2. Free left modules exist, and they have the expected mapping spaces. -/
public theorem freeLeftModuleUniversal : HASpec.freeLeftModuleUniversal.{u} := by
  intro O _ q hq A M₀
  have iq : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have : (fiberM q).Quasicategory := HASpec.FreeLeftModules.quasicategory_fiberM hq.1
  have := quasicategory_funOver (q := q) (𝟙 LM.{u})
  have := quasicategory_funOver (q := q) (nerveMap strictIncl.{u})
  have := quasicategory_funOver (q := q) assocIncl.{u}
  have : (LMod q : SSet.{u}).Quasicategory :=
    HigherToposTheory.PointwiseKanExtension.quasicategory_fullSubcategory _
  have : (FunOver assocIncl q ⊗ fiberM q).Quasicategory :=
    quasicategory_of_innerFibration (CartesianMonoidalCategory.snd _ _)
  have : assocToLM.{u}.Faithful := ⟨fun h ↦ congrArg Subtype.val h⟩
  have : Mono assocIncl.{u} := HigherToposTheory.ReedyStage.mono_nerveMap_of_obj_injective
    assocToLM.{u} fun _ _ h ↦ congrArg (fun X ↦ AssocObj.mk X.base) h
  have hX : Operad.IsInfinityOperad (q ≫ lmMap) := hq.2
  have ha : nerveMap (WithIsolatedPoint.incl AssocObj.{u} ⋙ colors ⋙ strictIncl) = assocIncl := rfl
  have hv : nerveVertex (strictIncl.obj (colors.obj .isolated)) =
    (nerveEquiv.symm objM : LM.{u} _⦋0⦌) := ComposableArrows.ext₀ rfl
  obtain ⟨H⟩ := nonempty_pattern.{u}
  obtain ⟨R⟩ := exists_restrictions q
  have hκ₁ (M : (LMod q : SSet.{u}) _⦋0⦌) :
      (R.res ≫ R.κ₁).app (op ⦋0⦌) ((LMod q).ι.app (op ⦋0⦌) M) =
      (restrictToAlgFun q).app (op ⦋0⦌) M :=
    ConcreteCategory.congr_hom (congr_app R.ι_comp_κ₁ (op ⦋0⦌)) M
  have hκ₂ (M : (LMod q : SSet.{u}) _⦋0⦌) :
      (R.res ≫ R.κ₂).app (op ⦋0⦌) ((LMod q).ι.app (op ⦋0⦌) M) =
      (forgetToFiberM q).app (op ⦋0⦌) M :=
    ConcreteCategory.congr_hom (congr_app R.ι_comp_κ₂ (op ⦋0⦌)) M
  have hL (M : (LMod q : SSet.{u}) _⦋0⦌) :
      Module.PreservesInert lmForget (𝟭 LMObj.{u}) ((LMod q).ι.app (op ⦋0⦌) M) :=
    (isOperadMap_iff hq.1 _).1 ((HigherToposTheory.mem_fullSubcategory_obj_zero _ _).1 M.property)
  obtain ⟨hex, huniv⟩ := H.exists_isFree_and_isUniversalArrowAt hq.1 hX ha hv R.hres R.hκ₁ R.hκ₂
  refine ⟨?_, fun M lam hlam B N ↦ ?_⟩
  · obtain ⟨M, lam, hM, hMA, hf⟩ := hex ((AlgC q).ι.app (op ⦋0⦌) A)
      (fun _ _ h hh ↦ isCocartesianEdge_algebra hq.1 A h hh) M₀
    obtain ⟨M, rfl⟩ : ∃ M' : (LMod q : SSet.{u}) _⦋0⦌, (LMod q).ι.app (op ⦋0⦌) M' = M :=
      ⟨⟨M, (HigherToposTheory.mem_fullSubcategory_obj_zero _ _).2 ((isOperadMap_iff hq.1 _).2 hM)⟩,
        rfl⟩
    obtain ⟨M, rfl⟩ := exists_moduleOfAlgebra ((hκ₁ M).symm.trans hMA)
    exact ⟨M, lam.ofEq rfl (hκ₂ _), (R.isFreeLeftModule_iff_isFree hq H hM rfl).2 hf⟩
  · let M' := (lModOfAlgToLMod q A).app (op ⦋0⦌) M
    let N' := (lModOfAlgToLMod q B).app (op ⦋0⦌) N
    have h := huniv _ M₀ (lam.ofEq rfl (hκ₂ M').symm) (hL M')
      ((R.isFreeLeftModule_iff_isFree hq H (hL M') rfl).1 hlam) _ (hL N')
    have hi := HigherToposTheory.isIso_rightMappingSpaceMap_fullSubcategory_ι _ M' N'
    have h' : Adjunction.IsUniversalArrowAt (CartesianMonoidalCategory.lift (restrictToAlgFun q)
        (forgetToFiberM q)) (x := ((restrictToAlgFun q).app (op ⦋0⦌) M', M₀))
        ((Edge.id _).tensor lam) N' :=
      isUniversalArrowAt_lift_comp R.ι_comp_κ₁ R.ι_comp_κ₂ rfl
        (@HigherToposTheory.hasSimplicialHomotopyInverse_of_isIso _ _ _ hi) h
    exact isUniversalArrowAt_lift_iff.1 h'

end HABook
