module

public import HigherAlgebra.Operad.NaturalPreoperad
public import HigherAlgebra.Operad.TrivialOperad
import HigherAlgebra.MarkedSimplicialSet.Cofibrations
import HigherAlgebra.MarkedSimplicialSet.LeftMarkedAnodyneOver
import HigherAlgebra.MarkedSimplicialSet.TensorCotensor
import HigherAlgebra.Module.OperadicModuleTildeAlgebras.SemiInertHelpers
import HigherAlgebra.Operad.TrivialOperadFiber
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
-- The cylinder of a natural transformation is not exposed in this file.
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherAlgebra.MarkedSimplicialSet.PatternHomotopies
-- The lemma that left marked anodyne maps are weak equivalences is private in this file.
import all HigherAlgebra.Operad.PointedOperadTensorUnit

/-!
# Contractions of preoperads to the trivial ∞-operad

Let `C` be a category with a functor `S` to the category of finite pointed sets and inert
morphisms, and with a class `I` of marked morphisms. The nerve of `C` is then a preoperad
`classPreoperad I S`. We give a condition under which the inclusion of one object over `⟨1⟩` into
this preoperad is a weak equivalence in the model structure for ∞-operads.

The condition is a contraction (`TrivialContraction`): a section `σ` of `S` with values in `I` and
maps `σ(S(X)) ⟶ X ⟶ σ(S(X))` whose composite is the identity. The first map is natural and lies over
an identity, and the second map is in `I`. Under this condition maps from the preoperad to an
∞-operad are the same, up to homotopy, as objects of its fiber over `⟨1⟩`
(`TrivialContraction.simplicialGeometricWeakEquivalences_precomp`).

For the proof let `F` be a marked map from the preoperad to an ∞-operad. It sends `X ⟶ σ(S(X))` to
an inert edge over an isomorphism, so to an equivalence, and hence it also sends `σ(S(X)) ⟶ X` to an
equivalence. So the natural map gives a marked homotopy from `F` restricted along `σ ∘ S` to `F`. It
follows that `σ` is a weak equivalence from the trivial ∞-operad to the preoperad. The inclusion of
`⟨1⟩` into the trivial ∞-operad is a weak equivalence as well.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.MarkedOver HigherAlgebra.Quasicategory
open HigherAlgebra.SimplicialCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherAlgebra.FinitePointed (inert IsInert)
open HigherToposTheory (MarkedSSet MarkedSSetOver nerveEdge nerveNatTransCylinder
  simplicialGeometricWeakEquivalences)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {C : Type u} [SmallCategory C]

/-- A contraction of a category `C` with a class `I` of morphisms to the category of finite pointed
sets and inert morphisms. It consists of a section of the functor `S` and of maps between an object
`X` and the value of the section at `S(X)`. -/
structure TrivialContraction (I : MorphismProperty C) (S : C ⥤ WideSubcategory inert.{u}) where
  /-- The section of `S`. -/
  sec : WideSubcategory inert.{u} ⥤ C
  /-- It is a section. -/
  sec_comp : sec ⋙ S = 𝟭 _
  /-- The section has values in the class `I`. -/
  sec_mem {M N : WideSubcategory inert.{u}} (f : M ⟶ N) : I (sec.map f)
  /-- The natural map from the value of the section. -/
  toObj : S ⋙ sec ⟶ 𝟭 C
  /-- The image of the natural map under `S` is an identity. -/
  map_toObj (X : C) : ∃ h, S.map (toObj.app X) = eqToHom h
  /-- The projection to the value of the section. -/
  fromObj (X : C) : X ⟶ sec.obj (S.obj X)
  /-- The projection is in the class `I`. -/
  fromObj_mem (X : C) : I (fromObj X)
  /-- The natural map is a section of the projection. -/
  toObj_fromObj (X : C) : toObj.app X ≫ fromObj X = 𝟙 _

private theorem nerveEdge_id (X : C) :
    nerveEdge (𝟙 X) = SSet.const (HigherToposTheory.nerveVertex X) := by
  refine Eq.trans ?_ (HigherToposTheory.yonedaEquiv_symm_id_edge (X := nerve C) _)
  refine congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₁ rfl rfl ?_)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

private theorem const_comp_nerveMap {D : Type u} [SmallCategory D] (F : C ⥤ D) (X : C)
    {K : SSet.{u}} : (SSet.const (nerveEquiv.symm X) : K ⟶ nerve C) ≫ nerveMap F =
      SSet.const (nerveEquiv.symm (F.obj X)) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

/-- The nerve of a category `C` with a functor to the category of finite pointed sets and inert
morphisms, where the morphisms in `I` are marked. -/
def classPreoperad (I : MorphismProperty C) [I.ContainsIdentities]
    (S : C ⥤ WideSubcategory inert.{u}) : MarkedOver inertEdges.{u} :=
  ⟨MarkedSSetOver.mk ⟨nerve C, {e | ∃ (X Y : C) (f : X ⟶ Y), e = nerveEdge f ∧ I f}, fun x ↦ by
      obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
      exact ⟨X, X, 𝟙 X, (nerveEdge_id X).symm, I.id_mem X⟩⟩
      (nerveMap.{u, u} S ≫ trivialOperad), by
    rintro _ ⟨X, Y, f, rfl, -⟩
    exact ⟨_, _, (S.map f).1, by
      change nerveEdge f ≫ nerveMap S ≫ trivialOperad = _
      rw [← Category.assoc, nerveEdge_comp_nerveMap, nerveEdge_comp_nerveMap]
      rfl, (S.map f).2⟩⟩

section Cylinder

variable [ModelCategory (MarkedOver inertEdges.{u})]
  (hW : ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y), WeakEquivalence f ↔
    ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp f Z))

include hW

/-- The two ends of a homotopy become equal in the localization at the weak equivalences. -/
private theorem localization_map_tensorAt_eq {X Y : MarkedOver inertEdges.{u}}
    (H : ((tensor inertEdges).obj X).obj Δ[1] ⟶ Y) (k l : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (weakEquivalences (MarkedOver inertEdges.{u})).Q.map (tensorAt X k ≫ H) =
      (weakEquivalences (MarkedOver inertEdges.{u})).Q.map (tensorAt X l ≫ H) := by
  let L := (weakEquivalences (MarkedOver inertEdges.{u})).Q
  let k₀ : (Δ[1] : SSet.{u}) _⦋0⦌ :=
    SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
  have hk₀ : (SSet.const k₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have h₀ : leftMarkedAnodyneOver inertEdges
      (((tensor inertEdges).obj X).map (SSet.const k₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
    have := isLocallyPresentable const_mem_inertEdges.{u}
    have (K : SSet.{u}) : ((tensor inertEdges).flip.obj K).IsLeftAdjoint :=
      ((tensorCotensor const_mem_inertEdges).tensorCotensor.adj K).isLeftAdjoint
    let P := Functor.PushoutObjObj.ofIsInitialLeft (tensor inertEdges) (initial.to X)
      (SSet.const k₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1]) initialIsInitial
    exact leftMarkedAnodyneOver_pushoutObjObj' const_mem_inertEdges
      (cofibrations_initial const_mem_inertEdges X)
      (hk₀ ▸ LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialVertex 1) P
  have h₁ : IsIso (L.map (tensorAt X k₀)) := by
    have h : IsIso (L.map (((tensor inertEdges).obj X).map
        (SSet.const k₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1]))) :=
      (HigherToposTheory.weakEquivalence_iff_localization_isIso _).1 ((hW _).2 fun Z hZ ↦
        simplicialGeometricWeakEquivalences_precomp_of_leftMarkedAnodyneOver _ h₀ hZ)
    rw [← tensorFst_tensorAt, Functor.map_comp] at h
    exact (isIso_comp_left_iff _ _).1 h
  have h₂ : IsIso (L.map (tensorFst X Δ[1])) := by
    have : L.map (tensorAt X k₀) ≫ L.map (tensorFst X Δ[1]) = 𝟙 _ := by
      rw [← Functor.map_comp, tensorAt_fst, CategoryTheory.Functor.map_id]
    exact (isIso_comp_left_iff (L.map (tensorAt X k₀)) _).1 (this ▸ inferInstance)
  rw [Functor.map_comp, Functor.map_comp]
  congr 1
  rw [← cancel_mono (L.map (tensorFst X Δ[1])), ← L.map_comp, ← L.map_comp, tensorAt_fst,
    tensorAt_fst]

end Cylinder

namespace TrivialContraction

variable {I : MorphismProperty C} [I.ContainsIdentities] {S : C ⥤ WideSubcategory inert.{u}}

/-- The functor `S` as a map to the trivial ∞-operad. -/
private def proj (I : MorphismProperty C) [I.ContainsIdentities]
    (S : C ⥤ WideSubcategory inert.{u}) :
    classPreoperad I S ⟶ naturalPreoperad trivialOperad.{u} :=
  ObjectProperty.homMk (Over.homMk ⟨nerveMap S, fun _ ↦ Or.inl
    ⟨exists_isInert_of_range_le le_rfl _, isCocartesianEdge_trivialOperad _⟩⟩
    (MarkedSSet.hom_ext rfl))

/-- The section as a map from the trivial ∞-operad. -/
private def secMap (T : TrivialContraction I S) :
    naturalPreoperad trivialOperad.{u} ⟶ classPreoperad I S :=
  ObjectProperty.homMk (Over.homMk ⟨nerveMap T.sec, fun {e} _ ↦ by
      obtain ⟨M, N, f, rfl⟩ : ∃ (M N : WideSubcategory inert.{u}) (f : M ⟶ N), e = nerveEdge f := by
        obtain ⟨M, N, f, hf⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv e)
        exact ⟨M, N, f, SSet.yonedaEquiv.injective (hf.trans (Equiv.apply_symm_apply _ _).symm)⟩
      exact ⟨_, _, _, nerveEdge_comp_nerveMap _ _, T.sec_mem f⟩⟩
    (MarkedSSet.hom_ext (by
      change nerveMap T.sec ≫ nerveMap S ≫ trivialOperad = trivialOperad
      rw [← Category.assoc]
      change nerveMap (T.sec ⋙ S) ≫ _ = _
      rw [T.sec_comp]
      rfl)))

private theorem secMap_proj (T : TrivialContraction I S) : T.secMap ≫ proj I S = 𝟙 _ :=
  MarkedOver.hom_ext (congrArg (fun F : WideSubcategory inert.{u} ⥤ _ ↦ nerveMap F) T.sec_comp)

private theorem natTransCylinderFunctor_eqToHom {D : Type u} [SmallCategory D] {F G : C ⥤ D}
    (h : F = G) : HigherToposTheory.natTransCylinderFunctor (eqToHom h) =
      CategoryTheory.Prod.fst _ _ ⋙ G := by
  subst h
  refine CategoryTheory.Functor.ext (fun ⟨X, i⟩ ↦ ?_) fun ⟨X, i⟩ ⟨Y, j⟩ f ↦ ?_
  · obtain ⟨i⟩ := i
    fin_cases i <;> rfl
  · obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    fin_cases i <;> fin_cases j
    case «1».«0» => exact absurd (Fin.le_def.1 (ULift.down_le.2 (leOfHom f.2))) (by simp)
    all_goals
      simp only [HigherToposTheory.natTransCylinderFunctor]
      simp
      exact (Category.id_comp _).symm

omit [I.ContainsIdentities] in
/-- The homotopy from `proj ≫ sec` to the identity, followed by the map to the base. -/
private theorem cylinder_comp (T : TrivialContraction I S) :
    nerveNatTransCylinder T.toObj ≫ nerveMap S = fst _ _ ≫ nerveMap S := by
  have h : S ⋙ T.sec ⋙ S = S := by rw [T.sec_comp, Functor.comp_id]
  have h₁ : Functor.whiskerRight T.toObj S = eqToHom h := by
    ext X
    obtain ⟨h', hX⟩ := T.map_toObj X
    rw [Functor.whiskerRight_app, hX, eqToHom_app]
  have h₂ : HigherToposTheory.natTransCylinderFunctor T.toObj ⋙ S =
      HigherToposTheory.natTransCylinderFunctor (Functor.whiskerRight T.toObj S) := by
    refine CategoryTheory.Functor.ext (fun ⟨X, i⟩ ↦ ?_) fun ⟨X, i⟩ ⟨Y, j⟩ f ↦ ?_
    · obtain ⟨i⟩ := i
      fin_cases i <;> rfl
    · obtain ⟨i⟩ := i
      obtain ⟨j⟩ := j
      fin_cases i <;> fin_cases j
      case «1».«0» => exact absurd (Fin.le_def.1 (ULift.down_le.2 (leOfHom f.2))) (by simp)
      all_goals
        simp only [HigherToposTheory.natTransCylinderFunctor]
        simp
        exact (Category.id_comp _).symm
  rw [HigherToposTheory.nerveNatTransCylinder, Category.assoc, Category.assoc]
  change _ ≫ _ ≫ nerveMap (HigherToposTheory.natTransCylinderFunctor T.toObj ⋙ S) = _
  rw [h₂, h₁, natTransCylinderFunctor_eqToHom]
  rfl

section Values

variable {Z : SSet.{u}} [Z.Quasicategory] {q : Z ⟶ FinitePointed.nerve.{u}}
  {F : nerve C ⟶ Z} (hF : F ≫ q = nerveMap S ≫ trivialOperad)
  (hI : ∀ {X Y : C} (f : X ⟶ Y), I f → IsInertEdge q (nerveEdge f ≫ F))

omit [I.ContainsIdentities] [Z.Quasicategory] in
private theorem nerveEdge_comp {X Y : C} (f : X ⟶ Y) (F : nerve C ⟶ Z) :
    nerveEdge f ≫ F = SSet.yonedaEquiv.symm ((nerve.edgeMk f).map F).edge :=
  SSet.yonedaEquiv_symm_comp _ _

omit [I.ContainsIdentities] in
/-- The values of a map on two composable morphisms. -/
private theorem isInertEdge_comp {X Y X' : C} {f : X ⟶ Y} {g : Y ⟶ X'}
    (hf : IsInertEdge q (nerveEdge f ≫ F)) (hg : IsInertEdge q (nerveEdge g ≫ F)) :
    IsInertEdge q (nerveEdge (f ≫ g) ≫ F) := by
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  have h := Module.OperadicModuleTildeAlgebras.isInertEdge_of_simplex (p := q)
    (SSet.yonedaEquiv.symm τ.simplex ≫ F)
  rw [τ.δ_one_yonedaEquiv_symm_assoc, τ.δ_two_yonedaEquiv_symm_assoc,
    τ.δ_zero_yonedaEquiv_symm_assoc] at h
  exact h hf hg

omit [I.ContainsIdentities] in
include hF hI in
/-- A map to an ∞-operad that sends the class `I` to inert edges sends the natural maps from the
values of the section to inert edges. -/
private theorem isInertEdge_toObj (T : TrivialContraction I S) (X : C) :
    IsInertEdge q (nerveEdge (T.toObj.app X) ≫ F) := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  obtain ⟨τ⟩ := (nerve.nonempty_compStruct_iff (T.toObj.app X) (T.fromObj X) (𝟙 _)).2
    (T.toObj_fromObj X)
  -- the projection goes to a coCartesian edge over an isomorphism
  have hS : IsIso (S.map (T.fromObj X)) := by
    obtain ⟨h, hX⟩ := T.map_toObj X
    have : S.map (T.toObj.app X) ≫ S.map (T.fromObj X) = 𝟙 _ := by
      rw [← S.map_comp, T.toObj_fromObj, S.map_id]
    rw [hX] at this
    exact (isIso_comp_left_iff (eqToHom h) _).1 (this ▸ inferInstance)
  have h₁ : IsIso (HomotopyCategory.homMk ((nerve.edgeMk (T.fromObj X)).map F)) := by
    refine (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).2
      (nonempty_invStruct_of_isCocartesianEdge (p := q) _ ?_ ?_)
    · have := (hI _ (T.fromObj_mem X)).2
      rwa [nerveEdge_comp] at this
    · have h₂ : IsIso (HomotopyCategory.homMk (nerve.edgeMk (S.map (T.fromObj X)).1)) :=
        (HigherToposTheory.isIso_homMk_nerve_iff _).2 (inferInstanceAs
          (IsIso ((wideSubcategoryInclusion inert).map (S.map (T.fromObj X)))))
      obtain ⟨J⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 h₂
      exact ⟨J.ofEq ((ConcreteCategory.congr_hom (congr_app hF (op ⦋1⦌)) _).trans
        (nerveMap_app_mk₁ (S ⋙ wideSubcategoryInclusion inert) _)).symm⟩
  have h₂ : HomotopyCategory.homMk ((nerve.edgeMk (T.toObj.app X)).map F) ≫
      HomotopyCategory.homMk ((nerve.edgeMk (T.fromObj X)).map F) = 𝟙 _ := by
    rw [HomotopyCategory.homMk_comp_homMk (τ.map F), ← HomotopyCategory.homMk_id]
    refine congrArg HomotopyCategory.homMk ((congrArg (Edge.map · F) (Edge.ext ?_)).trans
      (Edge.map_id _ F))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h₃ : IsIso (HomotopyCategory.homMk ((nerve.edgeMk (T.toObj.app X)).map F)) :=
    (isIso_comp_right_iff _ (HomotopyCategory.homMk ((nerve.edgeMk (T.fromObj X)).map F))).1
      (h₂ ▸ inferInstance)
  refine Module.OperadicModuleTildeAlgebras.isInertEdge_of_isEquivalenceEdge ?_
  rw [nerveEdge_comp]
  exact (HigherToposTheory.EdgeClass.isEquivalenceEdge_edge_iff _).2 h₃

omit [I.ContainsIdentities] in
include hF hI in
/-- The homotopy sends the product of a morphism in `I` and an edge of `Δ[1]` to an inert edge. -/
private theorem isInertEdge_cylinder (T : TrivialContraction I S) {X Y : C} (f : X ⟶ Y) (hf : I f)
    (κ : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    IsInertEdge q (lift (nerveEdge f) κ ≫ nerveNatTransCylinder T.toObj ≫ F) := by
  let κ' := κ ≫ (stdSimplex.isoNerve.{u} 1).hom
  obtain ⟨⟨i⟩, ⟨j⟩, k, hk⟩ : ∃ (i j : ULift.{u} (Fin 2)) (k : i ⟶ j), κ' = nerveEdge k := by
    obtain ⟨M, N, f, hf⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv κ')
    exact ⟨M, N, f, SSet.yonedaEquiv.injective (hf.trans (Equiv.apply_symm_apply _ _).symm)⟩
  have h : lift (nerveEdge f) κ ≫ nerveNatTransCylinder T.toObj =
      nerveEdge ((HigherToposTheory.natTransCylinderFunctor T.toObj).map
        (CategoryTheory.Prod.mkHom f k)) := by
    have h' : lift (nerveEdge f) (nerveEdge k) ≫ HigherToposTheory.nerveProdComparison _ _ =
        nerveEdge (CategoryTheory.Prod.mkHom f k) := by
      refine SSet.yonedaEquiv.injective ?_
      refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
      change (ComposableArrows.mk₁ f).prod' (ComposableArrows.mk₁ k) = _
      refine ComposableArrows.ext₁ rfl rfl ?_
      change CategoryTheory.Prod.mkHom f k = 𝟙 _ ≫ CategoryTheory.Prod.mkHom f k ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
    rw [← nerveEdge_comp_nerveMap, ← h', ← hk, nerveNatTransCylinder, Category.assoc,
      lift_whiskerLeft_assoc]
  rw [← Category.assoc, h]
  clear_value κ'
  clear h hk
  fin_cases i <;> fin_cases j
  case «1».«0» => exact absurd (Fin.le_def.1 (ULift.down_le.2 (leOfHom k))) (by simp)
  · have : (HigherToposTheory.natTransCylinderFunctor T.toObj).map
        (CategoryTheory.Prod.mkHom f k) = T.sec.map (S.map f) := by
      simp [HigherToposTheory.natTransCylinderFunctor]
    exact this ▸ hI _ (T.sec_mem _)
  · have : (HigherToposTheory.natTransCylinderFunctor T.toObj).map
        (CategoryTheory.Prod.mkHom f k) = T.toObj.app X ≫ f := by
      simpa [HigherToposTheory.natTransCylinderFunctor] using T.toObj.naturality f
    exact this ▸ isInertEdge_comp (T.isInertEdge_toObj hF hI X) (hI f hf)
  · have : (HigherToposTheory.natTransCylinderFunctor T.toObj).map
        (CategoryTheory.Prod.mkHom f k) = f := by
      simp [HigherToposTheory.natTransCylinderFunctor]
    rw [this]
    exact hI f hf

end Values

/-- The section is a weak equivalence. -/
private theorem isIso_localization_secMap (T : TrivialContraction I S)
    [ModelCategory (MarkedOver inertEdges.{u})]
    (hW : ∀ ⦃X Y : MarkedOver inertEdges.{u}⦄ (f : X ⟶ Y), WeakEquivalence f ↔
      ∀ Z, IsMarkedOperad Z → simplicialGeometricWeakEquivalences (precomp f Z))
    (hF : ∀ Z : MarkedOver inertEdges.{u}, IsFibrant Z ↔ IsMarkedOperad Z) :
    IsIso ((weakEquivalences (MarkedOver inertEdges.{u})).Q.map T.secMap) := by
  let L := (weakEquivalences (MarkedOver inertEdges.{u})).Q
  obtain ⟨Z, hZ, j, -, hw⟩ := FibrantObject.HoCat.exists_resolution (classPreoperad I S)
  obtain ⟨Z, _, q, hq, rfl⟩ := ((hF Z).1 hZ).exists_eq_naturalPreoperad
  have hj : IsIso (L.map j) := (HigherToposTheory.weakEquivalence_iff_localization_isIso _).1
    hw
  let F : nerve C ⟶ Z := j.hom.left.hom
  have hF : F ≫ q = nerveMap S ≫ trivialOperad := congrArg MarkedSSet.Hom.hom (Over.w j.hom)
  have hI : ∀ {X Y : C} (f : X ⟶ Y), I f → IsInertEdge q (nerveEdge f ≫ F) := fun f hf ↦ by
    have := j.hom.left.map_mem (e := nerveEdge f) ⟨_, _, f, rfl, hf⟩
    rwa [marked_naturalPreoperad] at this
  let H : ((tensor inertEdges).obj (classPreoperad I S)).obj Δ[1] ⟶ naturalPreoperad q :=
    ObjectProperty.homMk (Over.homMk
      { hom := nerveNatTransCylinder T.toObj ≫ F
        map_mem := by
          intro e he
          obtain ⟨⟨X, Y, f, hf, hfI⟩, -⟩ := (MarkedSSet.mem_tensorObj_marked_iff _ _ e).1 he
          rw [marked_naturalPreoperad]
          have := T.isInertEdge_cylinder hF hI f hfI (e ≫ snd _ _)
          rw [← hf] at this
          exact (congrArg (IsInertEdge q) (congrArg (· ≫ nerveNatTransCylinder T.toObj ≫ F)
            (lift_comp_fst_snd e))).mp this }
      (MarkedSSet.hom_ext (by
        change (nerveNatTransCylinder T.toObj ≫ F) ≫ q = fst _ _ ≫ nerveMap S ≫ trivialOperad
        rw [Category.assoc, hF, ← Category.assoc, T.cylinder_comp, Category.assoc])))
  have h₀ : tensorAt _ (stdSimplex.obj₀Equiv.symm 0) ≫ H = (proj I S ≫ T.secMap) ≫ j :=
    MarkedOver.hom_ext (congrArg (· ≫ F)
      (HigherToposTheory.ι₀_nerveNatTransCylinder T.toObj))
  have h₁ : tensorAt _ (stdSimplex.obj₀Equiv.symm 1) ≫ H = j :=
    MarkedOver.hom_ext ((congrArg (· ≫ F)
      (HigherToposTheory.ι₁_nerveNatTransCylinder T.toObj)).trans (Category.id_comp F))
  have h := localization_map_tensorAt_eq hW H (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 1)
  rw [h₀, h₁, Functor.map_comp] at h
  have h' : L.map (proj I S) ≫ L.map T.secMap = 𝟙 _ := by
    rw [← L.map_comp, ← cancel_mono (L.map j)]
    exact h.trans (Category.id_comp _).symm
  exact ⟨L.map (proj I S), by rw [← L.map_comp, T.secMap_proj, L.map_id], h'⟩

/-- Let `T` be a contraction of `C` and let `Z` be an ∞-operad. Then the inclusion of the value of
the section at `⟨1⟩` induces a weak homotopy equivalence on the mapping spaces into `Z`. -/
theorem simplicialGeometricWeakEquivalences_precomp (T : TrivialContraction I S)
    {A : MarkedOver inertEdges.{u}} (i : A ⟶ classPreoperad I S) (φ : A.obj.left.obj ≅ Δ[0])
    (hi : i.hom.left.hom = SSet.const (nerveEquiv.symm (T.sec.obj ⟨FinitePointed.obj 1⟩)))
    {Z : MarkedOver inertEdges.{u}} (hZ : IsMarkedOperad Z) :
    simplicialGeometricWeakEquivalences (precomp i Z) := by
  obtain ⟨M, -, hW, -, -, -, hF, -⟩ := exists_modelCategory.{u}
  let := M
  have h₁ := (HigherToposTheory.weakEquivalence_iff_localization_isIso _).2
    (T.isIso_localization_secMap hW hF)
  have hc : (i ≫ proj I S).hom.left.hom =
      SSet.const (ComposableArrows.mk₀ ⟨FinitePointed.obj 1⟩) := by
    change i.hom.left.hom ≫ nerveMap S = _
    refine (congrArg (· ≫ nerveMap S) hi).trans ((const_comp_nerveMap S _).trans ?_)
    exact congrArg (fun M ↦ (SSet.const (nerveEquiv.symm M) :
      _ ⟶ nerve (WideSubcategory inert.{u}))) (Functor.congr_obj T.sec_comp _)
  have h₂ : WeakEquivalence (i ≫ proj I S) :=
    (hW _).2 fun Z ↦ simplicialGeometricWeakEquivalences_precomp_trivialOperad _ φ hc
  have h₃ : (i ≫ proj I S) ≫ T.secMap = i := by
    refine MarkedOver.hom_ext ?_
    change (i ≫ proj I S).hom.left.hom ≫ nerveMap T.sec = _
    exact (congrArg (· ≫ nerveMap T.sec) hc).trans ((const_comp_nerveMap T.sec _).trans hi.symm)
  exact (hW i).1 (h₃ ▸ inferInstance) Z hZ

end TrivialContraction

end HigherAlgebra.Operad
