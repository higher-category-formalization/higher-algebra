module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.ParameterizedUnitDiagonals
import HigherAlgebra.Limits.ConeTransformations
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategories.MappingSpaceFamilies
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import LeanFormalizations.Quasicategories.RightConeSeparatedLabels
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Transformations from a diagram to constant diagrams

Let `c` be a colimit cone in a quasicategory `C` with base `F : K ⟶ C` and cone point `x`. We show
that the homotopy category of `Fun(K, C)` has a map `e` from `F` to the constant diagram on `x` such
that, for each object `z` of `C`, composition with `e` is a bijection from the maps `x ⟶ z` to the
maps from `F` to the constant diagram on `z` (`exists_hom_bijective_of_isColimitDiagram`).

There are two steps. A colimit cone is a left Kan extension of its base, so restriction to the base
is a bijection on the maps from the cone `c` to a constant cone
(`bijective_mapHomotopyCategory_pre_simplicialJoinInl`). The cone point is a final object of
the shape of the cone. For a shape `A` with a final object `v`, evaluation at `v` is a bijection
from the maps in the homotopy category of functors from `F` to a constant functor `z` to the maps
`F v ⟶ z` (`bijective_mapHomotopyCategory_evalAtVertex_const`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.LocalEquivalences (functionSpaceVertexEquiv_symm_app)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda homEdge_naturality)
open LeanFormalizations.Quasicategories (IsFinal isFinal_constFunctor_quasicategory
  exists_edge_of_homotopyCategory_hom isFinal_rightConeApex rightConeApex
  quasicategory_simplicialJoin)
open HigherToposTheory.WeakExponentialLimit (constantDiagrams curry_constantDiagrams)
open HigherAlgebra.Quasicategories
open SSet (Edge functionSpaceVertexEquiv functionSpaceVertexEquiv_pre
  mapHomotopyCategory)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {A K C : SSet.{u}}

/-- The cylinder of the transformation between restriction functors that is given by a homotopy. -/
private noncomputable def restriction (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ A) :
    (ihom A).obj C ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom K).obj C :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) ≫ (ihom.ev A).app C)

private theorem lift_const_restriction (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ A) (i : Fin 2) :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ restriction (C := C) h =
      (pre (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ h)).app C := by
  have h₁ : K ◁ lift (𝟙 ((ihom A).obj C)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) =
        (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ h) ▷ (ihom A).obj C := rfl
  rw [restriction, ← curry_natural_left, reassoc_of% h₁]
  exact (curry_pre_app _ _).symm.trans (by
    rw [← uncurry_id_eq_ev, curry_uncurry, Category.id_comp])

private theorem lift_restriction (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ A) (F : A ⟶ C) :
    lift (SSet.const (functionSpaceVertexEquiv A C F)) (𝟙 _) ≫ restriction h = curry (h ≫ F) := by
  have h₁ : K ◁ lift (SSet.const (functionSpaceVertexEquiv A C F)) (𝟙 _) ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) =
        h ≫ lift (𝟙 _) (SSet.const (functionSpaceVertexEquiv A C F)) := by
    rw [CartesianMonoidalCategory.comp_lift h, SSet.comp_const, Category.comp_id]
    rfl
  have h₂ : lift (𝟙 A) (SSet.const (functionSpaceVertexEquiv A C F)) ≫ (ihom.ev A).app C = F := by
    have h := functionSpaceVertexEquiv_symm_app (𝟙 _) (functionSpaceVertexEquiv A C F)
    rw [uncurry_id_eq_ev, NatTrans.id_app, ConcreteCategory.id_apply, Equiv.symm_apply_apply] at h
    exact h.symm
  rw [restriction, ← curry_natural_left, reassoc_of% h₁, h₂]

/-- Restriction along a constant map is evaluation, followed by the inclusion of the constant
functors. -/
private theorem pre_const_app (v : A _⦋0⦌) :
    (pre (SSet.const v : K ⟶ A)).app C = evalAtVertex v C ≫ constantDiagrams K C := by
  apply uncurry_injective
  refine (uncurry_pre _ _).trans ?_
  have h : evalAtVertex v C = lift (SSet.const v) (𝟙 _) ≫ (ihom.ev A).app C := by
    rw [← Category.id_comp (evalAtVertex v C), comp_evalAtVertex, uncurry_id_eq_ev]
  rw [uncurry_natural_left, constantDiagrams, uncurry_curry,
    CartesianMonoidalCategory.whiskerLeft_snd, h, ← Category.assoc,
    CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
  rfl

/-- If `v` is a final object of `A`, then every functor from `A` has a transformation to the
constant functor on its value at `v`. It is natural, it is the identity on constant functors, and
its component at `v` is the image of a map `v ⟶ v`. -/
private theorem exists_homotopy (C : SSet.{u}) [A.Quasicategory] {v : A _⦋0⦌}
    (hv : IsFinal A v) :
    ∃ η : SSet.Homotopy (𝟙 ((ihom A).obj C)) (evalAtVertex v C ≫ constantDiagrams A C),
      (∀ z : C _⦋0⦌, SSet.yonedaEquiv.symm
        (homEdge η (functionSpaceVertexEquiv A C (SSet.const z))).edge =
          SSet.const (functionSpaceVertexEquiv A C (SSet.const z))) ∧
      ∃ e : Edge v v, ∀ F : A ⟶ C, SSet.yonedaEquiv.symm (homEdge η
        (functionSpaceVertexEquiv A C F)).edge ≫ evalAtVertex v C =
          SSet.yonedaEquiv.symm e.edge ≫ F := by
  obtain ⟨hq, hc⟩ := isFinal_constFunctor_quasicategory A hv
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hc).isTerminal_homotopyCategory
  obtain ⟨a, -⟩ := exists_edge_of_homotopyCategory_hom
    (t.from (mk (functionSpaceVertexEquiv A A (𝟙 A))))
  let h : SSet.Homotopy (𝟙 A) (SSet.const v) := functorSimplicialSetEdgeEquiv _ _ a
  let H : A ⊗ (Δ[1] : SSet.{u}) ⟶ A := h.h
  have H₀ : lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H = 𝟙 A := h.h₀
  have H₁ : lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H = SSet.const v := h.h₁
  have hs (F : A ⟶ C) := lift_restriction (C := C) H F
  refine ⟨⟨restriction H, ?_, ?_, ((SSet.Subcomplex.isInitialBot).isInitialObj
      (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _⟩, fun z ↦ ?_, ?_⟩
  · refine (lift_const_restriction H 0).trans ?_
    exact (congrArg (fun f ↦ (pre f).app C) H₀).trans (congrArg (NatTrans.app · C) (pre_id A))
  · refine (lift_const_restriction H 1).trans ?_
    exact (congrArg (fun f ↦ (pre f).app C) H₁).trans (pre_const_app v)
  · refine (homEdge_yoneda _ _).trans ((hs _).trans ?_)
    rw [← constVertex, ← constantDiagrams_app, ← SSet.const_comp, ← curry_constantDiagrams,
      SSet.comp_const, SSet.comp_const]
  · have key (i : Fin 2) (f : A ⟶ A)
        (hf : lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H = f) :
        (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ H).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm i) = f.app (op ⦋0⦌) v := by
      subst hf
      refine congrArg (H.app (op ⦋0⦌)) (Prod.ext ?_ ?_)
      · exact const_app_zero_vertex (A := (Δ[1] : SSet.{u})) v (SSet.stdSimplex.obj₀Equiv.symm i)
      · exact (const_app_zero_vertex (A := A) (SSet.stdSimplex.obj₀Equiv.symm i) v).symm
    obtain ⟨e, he⟩ := HigherAlgebra.Quasicategories.exists_edge_yonedaEquiv_symm _
      (key 0 _ H₀) ((key 1 _ H₁).trans (const_app_zero_vertex v v))
    refine ⟨e, fun F ↦ ?_⟩
    rw [he, Category.assoc]
    refine (congrArg (· ≫ evalAtVertex v C) ((homEdge_yoneda _ _).trans (hs F))).trans ?_
    rw [comp_evalAtVertex, uncurry_curry]

private theorem curry_comp_evalAtVertex (v : A _⦋0⦌) :
    mapHomotopyCategory (constantDiagrams A C) ⋙ mapHomotopyCategory (evalAtVertex v C) = 𝟭 _ := by
  refine (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)).symm.trans ?_
  rw [constantDiagrams_comp_evalAtVertex]
  exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id C)

/-- Let `v` be a final object of `A`. Evaluation at `v` is a bijection from the maps in the homotopy
category from a functor `F` on `A` to the constant functor on `z` to the maps from `F v` to `z`. -/
theorem bijective_mapHomotopyCategory_evalAtVertex_const [A.Quasicategory] [C.Quasicategory]
    {v : A _⦋0⦌} (hv : IsFinal A v) (F : A ⟶ C) (z : C _⦋0⦌) :
    Function.Bijective ((mapHomotopyCategory (evalAtVertex v C)).map
      (X := mk (functionSpaceVertexEquiv A C F))
      (Y := mk (functionSpaceVertexEquiv A C (SSet.const z)))) := by
  have : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨η, hη, e, he⟩ := exists_homotopy C hv
  let c := functionSpaceVertexEquiv A C (SSet.const z)
  let E := mapHomotopyCategory (evalAtVertex v C)
  let R := mapHomotopyCategory (constantDiagrams A C)
  have hER : R ⋙ E = 𝟭 _ := curry_comp_evalAtVertex v
  have hE : (R ⋙ E).Faithful := by rw [hER]; infer_instance
  let I : mk c ⟶ R.obj (E.obj (mk c)) := homMk (homEdge η c)
  let J : mk (functionSpaceVertexEquiv A C F) ⟶
      R.obj (E.obj (mk (functionSpaceVertexEquiv A C F))) := homMk (homEdge η _)
  have hnat (φ : mk (functionSpaceVertexEquiv A C F) ⟶ mk c) :
      φ ≫ I = J ≫ R.map (E.map φ) := by
    obtain ⟨a, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
    exact homEdge_naturality η a
  have hI : IsIso I := isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.const c))) _
    ((Equiv.symm_apply_eq _).1 (hη z)).symm (isEquivalenceEdge_const c)
  have hJ : IsIso (E.map J) := by
    obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hv).isTerminal_homotopyCategory
    have h : IsIso (homMk e) := by rw [t.hom_ext (homMk e) (𝟙 _)]; infer_instance
    refine isIso_homMk_of_edge_eq (e.map F) _ (SSet.yonedaEquiv.symm.injective ?_) ?_
    · exact (yonedaEquiv_symm_edge_map _ _).trans
        ((he F).symm.trans (yonedaEquiv_symm_edge_map _ _).symm)
    · exact Functor.map_isIso (mapHomotopyCategory F) (homMk e)
  refine ⟨fun φ ψ h ↦ ?_, fun g ↦ ?_⟩
  · rw [← cancel_mono I, hnat, hnat]
    exact congrArg (fun k ↦ J ≫ R.map k) h
  · refine ⟨J ≫ R.map g ≫ inv I, (R ⋙ E).map_injective ?_⟩
    have h := congrArg E.map (hnat (J ≫ R.map g ≫ inv I))
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, E.map_comp,
      E.map_comp] at h
    exact ((cancel_epi _).1 h).symm

private theorem exists_hom_bijective {X Y Z : Type*} [Category X] [Category Y] [Category Z]
    {E : X ⥤ Y} {R : Y ⥤ X} {T : X ⥤ Z} {R' : Y ⥤ Z} (hRE : R ⋙ E = 𝟭 Y) (hRT : R ⋙ T = R')
    {F : X} {F' : Z} {x : Y} (hF : T.obj F = F') (hx : E.obj F = x)
    (hE : ∀ z, Function.Bijective (E.map (X := F) (Y := R.obj z)))
    (hT : ∀ z, Function.Bijective (T.map (X := F) (Y := R.obj z))) :
    ∃ e : F' ⟶ R'.obj x, ∀ z, Function.Bijective fun g : x ⟶ z ↦ e ≫ R'.map g := by
  subst hRT hF
  have hR (z : Y) : E.obj (R.obj z) = z := Functor.congr_obj hRE z
  obtain ⟨φ, hφ⟩ := (hE x).2 (eqToHom (hx.trans (hR x).symm))
  refine ⟨T.map φ, fun z ↦ ?_⟩
  have h : Function.Bijective fun g : x ⟶ z ↦ φ ≫ R.map g := by
    refine (Function.Bijective.of_comp_iff' (hE z) _).1 ?_
    have key : E.map ∘ (fun g : x ⟶ z ↦ φ ≫ R.map g) = fun g ↦
        (Iso.homCongr (eqToIso hx.symm) (eqToIso (hR z).symm)) g := by
      funext g
      have := Functor.congr_hom hRE g
      simp only [Functor.comp_map, Functor.id_map] at this
      simp [hφ, this]
    rw [key]
    exact Equiv.bijective _
  have h' : (fun g : x ⟶ z ↦ T.map φ ≫ (R ⋙ T).map g) = T.map ∘ fun g ↦ φ ≫ R.map g :=
    funext fun g ↦ (T.map_comp _ _).symm
  rw [h']
  exact (hT z).comp h

private theorem evalAtVertex_rightConeApex (c : simplicialJoin K Δ[0] ⟶ C) :
    (evalAtVertex (K := simplicialJoin K Δ[0]) (rightConeApex K) C).app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ C c) =
      SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ c) :=
  (evalAtVertex_functionSpaceVertexEquiv c _).trans
    (congrArg ((simplicialJoinInr K Δ[0] ≫ c).app (op ⦋0⦌))
      (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))

/-- Let `c` be a colimit cone with base `F : K ⟶ C` and cone point `x`. There is a map `e` in the
homotopy category of `Fun(K, C)` from `F` to the constant functor on `x` such that, for each object
`z`, composition with `e` is a bijection from the maps `x ⟶ z` to the maps from `F` to the constant
functor on `z`. -/
theorem exists_hom_bijective_of_isColimitDiagram [K.Quasicategory] [C.Quasicategory]
    {c : simplicialJoin K Δ[0] ⟶ C} (hc : IsColimitDiagram c) :
    ∃ e : mk (functionSpaceVertexEquiv K C (simplicialJoinInl K Δ[0] ≫ c)) ⟶
        (mapHomotopyCategory (constantDiagrams K C)).obj
          (mk (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ c))),
      ∀ z : C.HomotopyCategory, Function.Bijective
        fun g : mk (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ c)) ⟶ z ↦
          e ≫ (mapHomotopyCategory (constantDiagrams K C)).map g := by
  have : (simplicialJoin K Δ[0]).Quasicategory := quasicategory_simplicialJoin K Δ[0]
  have hRT : mapHomotopyCategory (constantDiagrams (simplicialJoin K (Δ[0] : SSet.{u})) C) ⋙
      mapHomotopyCategory ((pre (simplicialJoinInl K Δ[0])).app C) =
        mapHomotopyCategory (constantDiagrams K C) := by
    refine (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)).symm.trans ?_
    exact congrArg mapHomotopyCategory ((curry_pre_app _ _).trans
      (congrArg curry (CartesianMonoidalCategory.whiskerRight_snd _ _)))
  refine exists_hom_bijective
    (curry_comp_evalAtVertex (A := simplicialJoin K Δ[0]) (rightConeApex K)) hRT
    (F := mk (functionSpaceVertexEquiv _ C c)) (congrArg mk (functionSpaceVertexEquiv_pre _ _))
    (congrArg mk (evalAtVertex_rightConeApex c))
    (fun z ↦ ?_) fun z ↦ ?_
  · have := bijective_mapHomotopyCategory_evalAtVertex_const
      (A := simplicialJoin K Δ[0]) (isFinal_rightConeApex K) c
      (SSet.HomotopyCategory.objEquiv z)
    rw [← constVertex, ← constantDiagrams_app] at this
    exact this
  · have := bijective_mapHomotopyCategory_pre_simplicialJoinInl hc
      (SSet.const (SSet.HomotopyCategory.objEquiv z))
    rw [← constVertex, ← constantDiagrams_app] at this
    exact this

end HigherAlgebra.Limits
