module

public import HASpec.Ch04.S07.S03.I001
import all HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all LeanFormalizations.Quasicategories.EnrichedEquivalence
import HigherToposTheory.Chapter5.AdjunctionUnitExchange
import LeanFormalizations.Quasicategories.MappingSpacesKan
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter5.LocalizationColimits

/-!
# Endomorphisms of a right adjoint

The adjunction triangles in the opposite functor categories give compatible unit and
counit cylinders in the original categories. Restricting along the two adjoints
then gives inverse maps on the enriched Hom objects. The comparison with right
mapping spaces identifies the forward map with the specified counit whiskering.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpacePostcompose
  isIso_toKanHomotopyCategory_map_iff_of_kan simplicialHomotopyOfCylinder)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial

universe u

namespace HABook

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex
local notation "Pre" => eHomWhiskerRight H
local notation "Post" => eHomWhiskerLeft H
local notation "ho" => SSet.HomotopyCategory.homMk
local notation "ob" => SSet.HomotopyCategory.mk

private abbrev homMap {A B : SSet.{u}} (f : A ⟶ B) (a b : A _⦋0⦌) :=
  homotopyHomMap f (x := a) (y := b) rfl rfl

set_option backward.isDefEq.respectTransparency false in
private theorem homMap_identity {A : SSet.{u}} (x y : A _⦋0⦌) :
    mapHom (𝟙 A) x y = 𝟙 _ := by
  unfold mapHom homotopyHomMap
  rw [LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap_id _ _ rfl]
  exact (Q).map_id _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem map_postcompose {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) (a : A _⦋0⦌) {b c : A _⦋0⦌} (e : Edge b c) :
    Post (ForgetEnrichment.of H (vtx A a)) (eEdge e) ≫ homMap f a c =
      homMap f a b ≫ Post (ForgetEnrichment.of H (vtx B (f.app (op ⦋0⦌) a))) (eEdge (e.map f)) := by
  unfold eEdge
  rw [← homotopyEnrichmentEdge_map]
  simp only [homMap, homotopyHomMap_normalize]
  let F := SimplicialMap.homotopyEnrichedFunctor f
  have aux {a b c : SimplicialMap.homotopyEnrichment A}
      {a' b' c' : SimplicialMap.homotopyEnrichment B}
      (ha : F.obj a = a') (hb : F.obj b = b') (hc : F.obj c = c')
      (p : 𝟙_ H ⟶ (b ⟶[H] c)) :
      Post (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H p) ≫
        (F.map a c ≫ eqToHom (congrArg₂ (fun l r ↦ l ⟶[H] r) ha hc)) =
      (F.map a b ≫ eqToHom (congrArg₂ (fun l r ↦ l ⟶[H] r) ha hb)) ≫
        Post (ForgetEnrichment.of H a') (ForgetEnrichment.homOf H
          (p ≫ (F.map b c ≫ eqToHom (congrArg₂ (fun l r ↦ l ⟶[H] r) hb hc)))) := by
    subst a' b' c'
    have h := LeanFormalizations.Quasicategories.EnrichedEquivalence.map_postcomp F
      (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H p)
    change Post (ForgetEnrichment.of H a) (ForgetEnrichment.homOf H p) ≫ F.map a c =
      F.map a b ≫ Post (ForgetEnrichment.of H (F.obj a))
        (ForgetEnrichment.homOf H (p ≫ F.map b c)) at h
    simpa only [eqToHom_refl, Category.comp_id] using h
  exact aux (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map _ _ f a)
    (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map _ _ f b)
    (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map _ _ f c)
    (homotopyEnrichmentEdge e)

private theorem enriched_triangle {X : SSet.{u}} {a b : X _⦋0⦌} {e : Edge a b}
    {d : Edge b a} (h : ho e ≫ ho d = 𝟙 (ob a)) :
    eEdge e ≫ eEdge d = 𝟙 (ForgetEnrichment.of H (vtx X a)) := by
  rw [eEdge_eq e, eEdge_eq d]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← Functor.map_comp_assoc, h]
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_isIso {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {L : A ⟶ B} {R : B ⟶ A}
    (η : SSet.Homotopy (𝟙 A) (L ≫ R)) (ε : SSet.Homotopy (R ≫ L) (𝟙 B))
    (x : A _⦋0⦌) (y : B _⦋0⦌)
    (hL : ho ((atVertex η x).map L) ≫ ho (atVertex ε (L.app (op ⦋0⦌) x)) =
      𝟙 (ob (L.app (op ⦋0⦌) x)))
    (hR : ho (atVertex η (R.app (op ⦋0⦌) y)) ≫ ho ((atVertex ε y).map R) =
      𝟙 (ob (R.app (op ⦋0⦌) y))) :
    IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap L x (R.app (op ⦋0⦌) y) ≫
        rightMappingSpacePostcompose (L.app (op ⦋0⦌) x) (atVertex ε y))) := by
  let lx := L.app (op ⦋0⦌) x
  let ry := R.app (op ⦋0⦌) y
  -- Apply the left functor and postcompose by the counit.
  let α := homMap L x ry ≫ Post (ForgetEnrichment.of H (vtx B lx)) (eEdge (atVertex ε y))
  -- Apply the right functor and precompose by the unit.
  let β := homMap R lx y ≫ Pre (eEdge (atVertex η x)) (ForgetEnrichment.of H (vtx A ry))
  have hαβ : α ≫ β = 𝟙 _ := by
    dsimp only [α, β]
    rw [Category.assoc, map_postcompose_assoc R lx (atVertex ε y),
      reassoc_of% (homotopyHomMap_comp L R _ rfl (x := x) (y := ry) rfl rfl rfl rfl rfl rfl)]
    erw [eHom_whisker_exchange H (eEdge (atVertex η x)) (eEdge ((atVertex ε y).map R))]
    erw [← reassoc_of% (mapHom_naturality η x ry)]
    erw [homMap_identity x ry, Category.id_comp, ← eHomWhiskerLeft_comp,
      enriched_triangle hR, eHomWhiskerLeft_id]
    rfl
  have hβα : β ≫ α = 𝟙 _ := by
    dsimp only [α, β]
    rw [Category.assoc, reassoc_of% (preHom_map L (atVertex η x) ry),
      reassoc_of% (homotopyHomMap_comp R L _ rfl (x := lx) (y := y) rfl rfl rfl rfl rfl rfl)]
    erw [← eHom_whisker_exchange H (eEdge ((atVertex η x).map L))
      (eEdge (atVertex ε y))]
    erw [reassoc_of% (mapHom_naturality ε lx y)]
    erw [homMap_identity lx y, Category.id_comp, ← eHomWhiskerRight_comp,
      enriched_triangle hL, eHomWhiskerRight_id]
    rfl
  have : IsIso α := ⟨β, hαβ, hβα⟩
  let m := LeanFormalizations.Quasicategories.rightMappingSpaceMap L x ry ≫
    rightMappingSpacePostcompose lx (atVertex ε y)
  have hm : (Q).map m ≫ (rightMappingSpaceHomotopyIso lx y).hom =
      (rightMappingSpaceHomotopyIso x ry).hom ≫ α := by
    rw [Functor.map_comp, Category.assoc]
    erw [rightMappingSpaceHomotopyIso_postcompose lx (atVertex ε y),
      ← Category.assoc, rightMappingSpaceHomotopyIso_naturality L x ry, Category.assoc]
    rfl
  have : IsIso ((Q).map m ≫ (rightMappingSpaceHomotopyIso lx y).hom) := hm ▸ inferInstance
  exact (isIso_geometricMap_iff (f := m)).1
    (IsIso.of_isIso_comp_right ((Q).map m) (rightMappingSpaceHomotopyIso lx y).hom)

/-! ### Restriction by a family of functors -/

private abbrev FunS (K X : SSet.{u}) := (ihom K).obj X

private def restrictionFamily {K L T : SSet.{u}} (h : K ⊗ T ⟶ L) (X : SSet.{u}) :
    FunS L X ⊗ T ⟶ FunS K X :=
  (β_ (FunS L X) T).hom ≫ curry h ▷ FunS L X ≫ MonoidalClosed.comp K L X

private theorem restrictionFamily_naturality {K L T S : SSet.{u}} (h : K ⊗ T ⟶ L)
    (X : SSet.{u}) (f : S ⟶ T) :
    FunS L X ◁ f ≫ restrictionFamily h X = restrictionFamily (K ◁ f ≫ h) X := by
  rw [restrictionFamily, restrictionFamily, curry_natural_left, comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right_assoc]

private theorem restrictionFamily_fst {K L : SSet.{u}} (f : K ⟶ L) (X T : SSet.{u}) :
    restrictionFamily (fst K T ≫ f) X = fst (FunS L X) T ≫ (pre f).app X := by
  have h : curry (fst K T ≫ f) = toUnit T ≫ curry' f := by
    rw [curry', ← curry_natural_left, whiskerLeft_toUnit_comp_rightUnitor_hom_assoc]
  rw [restrictionFamily, h, comp_whiskerRight_assoc, curry'_whiskerRight_comp,
    whiskerRight_toUnit_comp_leftUnitor_hom_assoc, braiding_hom_snd_assoc]

private theorem restrictionFamily_atVertex {K L T : SSet.{u}} (h : K ⊗ T ⟶ L)
    {X : SSet.{u}} (g : L ⟶ X) :
    vertexEvaluation (functionSpaceVertexEquiv L X g) (restrictionFamily h X) = curry (h ≫ g) := by
  have hv : (SSet.const (functionSpaceVertexEquiv L X g) : T ⟶ FunS L X) =
      toUnit T ≫ curry' g := by
    let e := isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀
    let q : T ⟶ Δ[0] := SSet.const (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    have hq : q ≫ e.inv = toUnit T := isTerminalTensorUnit.hom_ext _ _
    simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply, Iso.homCongr_apply,
      Iso.refl_hom, Category.comp_id]
    change SSet.const (SSet.yonedaEquiv (e.inv ≫ curry' g)) = toUnit T ≫ curry' g
    rw [show (SSet.const (SSet.yonedaEquiv (e.inv ≫ curry' g)) : T ⟶ FunS L X) =
      q ≫ e.inv ≫ curry' g from (SSet.const_comp (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) (e.inv ≫ curry' g)).symm,
      ← Category.assoc, hq]
  have hg : lift (SSet.const (functionSpaceVertexEquiv L X g)) (𝟙 T) ≫ (β_ (FunS L X) T).hom =
      (ρ_ T).inv ≫ T ◁ curry' g := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [hv]
  rw [vertexEvaluation, restrictionFamily, ← Category.assoc, hg, Category.assoc,
    whisker_exchange_assoc, whiskerLeft_curry'_comp,
    rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc, curry_natural_right]

private theorem cylinderFace_restriction {K L : SSet.{u}} (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ L)
    (X : SSet.{u}) (i : Fin 2) :
    lift (𝟙 (FunS L X)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ restrictionFamily h X =
      (pre (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h)).app X := by
  let v : 𝟙_ SSet.{u} ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  have face (A : SSet.{u}) :
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i)) = (ρ_ A).inv ≫ A ◁ v := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [v, SSet.comp_const]
  rw [face, face, Category.assoc, restrictionFamily_naturality]
  have h' : K ◁ v ≫ h = fst K (𝟙_ SSet.{u}) ≫ (ρ_ K).inv ≫ K ◁ v ≫ h := by
    rw [← CartesianMonoidalCategory.rightUnitor_hom, Iso.hom_inv_id_assoc]
  conv_lhs => rw [h']
  rw [restrictionFamily_fst, ← CartesianMonoidalCategory.rightUnitor_hom, Iso.inv_hom_id_assoc,
    Category.assoc]

private theorem pre_app_comp {K L M : SSet.{u}} (f : K ⟶ L) (g : L ⟶ M) (X : SSet.{u}) :
    (pre (f ≫ g)).app X = (pre g).app X ≫ (pre f).app X := by
  exact congrArg (fun k ↦ k.app X) (pre_map f g)

private def restrictionHomotopy {K L : SSet.{u}} (X : SSet.{u}) {f g : K ⟶ L}
    (h : SSet.Homotopy f g) :
    SSet.Homotopy ((pre f).app X) ((pre g).app X) :=
  simplicialHomotopyOfCylinder (restrictionFamily h.h X)
    (by
      rw [show (ι₀ : FunS L X ⟶ _) =
        lift (𝟙 (FunS L X)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) from rfl,
        cylinderFace_restriction]
      exact congrArg (fun k ↦ (pre k).app X) h.h₀)
    (by
      rw [show (ι₁ : FunS L X ⟶ _) =
        lift (𝟙 (FunS L X)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) from rfl,
        cylinderFace_restriction]
      exact congrArg (fun k ↦ (pre k).app X) h.h₁)

private theorem restrictionHomotopy_component {K L X : SSet.{u}} {f g : K ⟶ L}
    (h : SSet.Homotopy f g) (z : L ⟶ X) :
    (Edge.ofSimplicialObjectHomotopy (restrictionHomotopy X h).toSimplicialObjectHomotopy
      (functionSpaceVertexEquiv L X z)).edge = SSet.yonedaEquiv (curry (h.h ≫ z)) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda, Equiv.symm_apply_apply]
  exact restrictionFamily_atVertex h.h z

/-! ### Compatible triangles -/

private def reverseFamily {A B : SSet.{u}} {n : ℕ} (t : A.op ⊗ (Δ[n] : SSet.{u}) ⟶ B.op) :
    A ⊗ (Δ[n] : SSet.{u}) ⟶ B :=
  (opFunctorCompOpFunctorIso.inv.app A ⊗ₘ (stdSimplex.opIso ⦋n⦌).inv) ≫
    (Functor.Monoidal.μIso opFunctor A.op Δ[n]).hom ≫ opFunctor.map t ≫
      opFunctorCompOpFunctorIso.hom.app B

private theorem reverseFace (i : Fin 3) :
    (stdSimplex.δ i : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ (stdSimplex.opIso ⦋2⦌).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases i <;> fin_cases j <;> rfl

private theorem reverseFamily_face {A B : SSet.{u}} (t : A.op ⊗ (Δ[2] : SSet.{u}) ⟶ B.op)
    (i : Fin 3) :
    A ◁ stdSimplex.δ i ≫ reverseFamily t =
      reverseFamily (A.op ◁ stdSimplex.δ i.rev ≫ t) := by
  ext d : 1
  apply ConcreteCategory.hom_ext
  intro x
  have e := ConcreteCategory.congr_hom ((NatTrans.congr_app (reverseFace i) d)) x.2
  exact congrArg (fun y ↦ t.app _ (x.1, y)) e

private theorem reverseFamily_pre {A B C : SSet.{u}} (f : A ⟶ B)
    (t : B.op ⊗ (Δ[1] : SSet.{u}) ⟶ C.op) :
    reverseFamily (opFunctor.map f ▷ (Δ[1] : SSet.{u}) ≫ t) =
      f ▷ (Δ[1] : SSet.{u}) ≫ reverseFamily t := by
  ext d : 1
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem reverseFamily_post {A B C : SSet.{u}}
    (t : A.op ⊗ (Δ[1] : SSet.{u}) ⟶ B.op) (f : B ⟶ C) :
    reverseFamily (t ≫ opFunctor.map f) = reverseFamily t ≫ f := by
  ext d : 1
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem reverseFamily_fst {A B : SSet.{u}} (f : A ⟶ B) :
    reverseFamily (fst A.op (Δ[1] : SSet.{u}) ≫ opFunctor.map f) =
      fst A (Δ[1] : SSet.{u}) ≫ f := by
  ext d : 1
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private def reverseCounit {C D : SSet.{u}} {G : D ⟶ C} {F : C ⟶ D}
    (w : SSet.Homotopy (opFunctor.map F ≫ opFunctor.map G) (𝟙 C.op)) :
    SSet.Homotopy (𝟙 C) (F ≫ G) :=
  simplicialHomotopyOfCylinder (reverseFamily w.h)
    (by
      change ι₀ ≫ reverseCylinder w.h = 𝟙 C
      rw [reverseCylinder_zero, w.h₁, opFunctor.map_id]
      exact (congrArg (opFunctorCompOpFunctorIso.inv.app C ≫ ·) (Category.id_comp _)).trans
        (opFunctorCompOpFunctorIso.inv_hom_id_app C))
    (by
      change ι₁ ≫ reverseCylinder w.h = F ≫ G
      rw [reverseCylinder_one, w.h₀, ← opFunctor.map_comp]
      change opFunctorCompOpFunctorIso.inv.app C ≫
        (opFunctor ⋙ opFunctor).map (F ≫ G) ≫ opFunctorCompOpFunctorIso.hom.app C = F ≫ G
      rw [opFunctorCompOpFunctorIso.hom.naturality, ← Category.assoc, Iso.inv_hom_id_app,
        Category.id_comp, Functor.id_map])

private theorem uncurry_idEdge {A B : SSet.{u}} (f : A ⟶ B) :
    uncurry (SSet.yonedaEquiv.symm (Edge.id (functionSpaceVertexEquiv A B f)).edge) =
      fst A (Δ[1] : SSet.{u}) ≫ f := by
  have h : SSet.yonedaEquiv.symm (Edge.id (functionSpaceVertexEquiv A B f)).edge =
      toUnit (Δ[1] : SSet.{u}) ≫ curry' f := by
    rw [Edge.id_edge, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm]
    simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply, Iso.homCongr_apply,
      Iso.refl_hom, Category.comp_id, Equiv.symm_apply_apply]
    rw [← Category.assoc]
    exact congrArg (· ≫ curry' f) (isTerminalTensorUnit.hom_ext _ _)
  rw [h, curry', uncurry_natural_left, uncurry_curry, whiskerLeft_toUnit_comp_rightUnitor_hom_assoc]

private theorem triangleFamily {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (p : SSet.Homotopy f g) (q : SSet.Homotopy g f)
    (h : natTransHom p ≫ natTransHom q = 𝟙 _) :
    ∃ t : A ⊗ (Δ[2] : SSet.{u}) ⟶ B,
      A ◁ stdSimplex.δ (2 : Fin 3) ≫ t = p.h ∧
      A ◁ stdSimplex.δ (0 : Fin 3) ≫ t = q.h ∧
      A ◁ stdSimplex.δ (1 : Fin 3) ≫ t = fst A (Δ[1] : SSet.{u}) ≫ f := by
  let : ((ihom A).obj B).Quasicategory := functorSimplicialSet_quasicategory A B
  have ht : SSet.HomotopyCategory.homMk (natTransEdge p) ≫
      SSet.HomotopyCategory.homMk (natTransEdge q) =
        SSet.HomotopyCategory.homMk (Edge.id (functionSpaceVertexEquiv A B f)) := by
    rw [SSet.HomotopyCategory.homMk_id]
    exact h
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq ht
  refine ⟨uncurry (SSet.yonedaEquiv.symm t.simplex), ?_, ?_, ?_⟩
  · rw [← uncurry_natural_left, t.δ_two_yonedaEquiv_symm]
    change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry p.h))) = p.h
    rw [Equiv.symm_apply_apply, uncurry_curry]
  · rw [← uncurry_natural_left, t.δ_zero_yonedaEquiv_symm]
    change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry q.h))) = q.h
    rw [Equiv.symm_apply_apply, uncurry_curry]
  · rw [← uncurry_natural_left, t.δ_one_yonedaEquiv_symm, uncurry_idEdge]

private theorem compatibleUnit {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {G : D ⟶ C} {F : C ⟶ D}
    (ε : AdjunctionUnitTransformation (opFunctor.map G) (opFunctor.map F))
    (hε : letI : D.op.Quasicategory := HigherToposTheory.quasicategory_op; ε.IsUnit) :
    ∃ (η : AdjunctionUnitTransformation F G)
      (tF : C ⊗ (Δ[2] : SSet.{u}) ⟶ D) (tG : D ⊗ (Δ[2] : SSet.{u}) ⟶ C),
      (C ◁ stdSimplex.δ (2 : Fin 3) ≫ tF = η.h ≫ F) ∧
      (C ◁ stdSimplex.δ (0 : Fin 3) ≫ tF = F ▷ (Δ[1] : SSet.{u}) ≫ ε.opCounit.h) ∧
      (C ◁ stdSimplex.δ (1 : Fin 3) ≫ tF = fst C (Δ[1] : SSet.{u}) ≫ F) ∧
      (D ◁ stdSimplex.δ (2 : Fin 3) ≫ tG = G ▷ (Δ[1] : SSet.{u}) ≫ η.h) ∧
      (D ◁ stdSimplex.δ (0 : Fin 3) ≫ tG = ε.opCounit.h ≫ G) ∧
      (D ◁ stdSimplex.δ (1 : Fin 3) ≫ tG = fst D (Δ[1] : SSet.{u}) ≫ G) := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  let f := opFunctor.map F
  let g := opFunctor.map G
  obtain ⟨w, hw⟩ := exists_natTransHom_eq hε.counit
  let pF : SSet.Homotopy f (f ≫ g ≫ f) :=
    simplicialHomotopyOfCylinder (f ▷ (Δ[1] : SSet.{u}) ≫ ε.h)
      (by rw [SSet.ι₀_comp_assoc, ε.h₀, Category.comp_id])
      (by rw [SSet.ι₁_comp_assoc, ε.h₁])
  let qF : SSet.Homotopy (f ≫ g ≫ f) f :=
    simplicialHomotopyOfCylinder (w.h ≫ f)
      (by rw [← Category.assoc, w.h₀, Category.assoc])
      (by rw [← Category.assoc, w.h₁, Category.id_comp])
  let pG : SSet.Homotopy g (g ≫ f ≫ g) :=
    simplicialHomotopyOfCylinder (ε.h ≫ g)
      (by rw [← Category.assoc, ε.h₀, Category.id_comp])
      (by rw [← Category.assoc, ε.h₁, Category.assoc])
  let qG : SSet.Homotopy (g ≫ f ≫ g) g :=
    simplicialHomotopyOfCylinder (g ▷ (Δ[1] : SSet.{u}) ≫ w.h)
      (by rw [SSet.ι₀_comp_assoc, w.h₀])
      (by rw [SSet.ι₁_comp_assoc, w.h₁, Category.comp_id])
  have tF : natTransHom pF ≫ natTransHom qF = 𝟙 _ := by
    have t := hε.right_triangle
    rw [← hw, natTransWhiskerLeft_natTransHom f _ _ ε pF rfl,
      natTransWhiskerRight_natTransHom f _ _ w qF rfl] at t
    exact t
  have tG : natTransHom pG ≫ natTransHom qG = 𝟙 _ := by
    have t := hε.left_triangle
    rw [← hw, natTransWhiskerRight_natTransHom g _ _ ε pG rfl,
      natTransWhiskerLeft_natTransHom g _ _ w qG rfl] at t
    exact t
  obtain ⟨sF, sF₂, sF₀, sF₁⟩ := triangleFamily pF qF tF
  obtain ⟨sG, sG₂, sG₀, sG₁⟩ := triangleFamily pG qG tG
  refine ⟨reverseCounit w, reverseFamily sF, reverseFamily sG, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reverseFamily_face, show (2 : Fin 3).rev = 0 from rfl, sF₀]
    exact reverseFamily_post w.h F
  · rw [reverseFamily_face, show (0 : Fin 3).rev = 2 from rfl, sF₂]
    exact reverseFamily_pre F ε.h
  · rw [reverseFamily_face, show (1 : Fin 3).rev = 1 from rfl, sF₁]
    exact reverseFamily_fst F
  · rw [reverseFamily_face, show (2 : Fin 3).rev = 0 from rfl, sG₀]
    exact reverseFamily_pre G w.h
  · rw [reverseFamily_face, show (0 : Fin 3).rev = 2 from rfl, sG₂]
    exact reverseFamily_post ε.h G
  · rw [reverseFamily_face, show (1 : Fin 3).rev = 1 from rfl, sG₁]
    exact reverseFamily_fst G

/-! ### The unit and counit for restriction -/

private def preUnit {C D : SSet.{u}} {F : C ⟶ D} {G : D ⟶ C} (X : SSet.{u})
    (η : SSet.Homotopy (𝟙 C) (F ≫ G)) :
    SSet.Homotopy (𝟙 (FunS C X)) ((pre G).app X ≫ (pre F).app X) :=
  simplicialHomotopyOfCylinder (restrictionFamily η.h X)
    ((restrictionHomotopy X η).h₀.trans (by simp))
    ((restrictionHomotopy X η).h₁.trans (pre_app_comp F G X))

private def preCounit {C D : SSet.{u}} {F : C ⟶ D} {G : D ⟶ C} (X : SSet.{u})
    (ε : SSet.Homotopy (G ≫ F) (𝟙 D)) :
    SSet.Homotopy ((pre F).app X ≫ (pre G).app X) (𝟙 (FunS D X)) :=
  simplicialHomotopyOfCylinder (restrictionFamily ε.h X)
    ((restrictionHomotopy X ε).h₀.trans (pre_app_comp G F X))
    ((restrictionHomotopy X ε).h₁.trans (by simp))

private theorem preUnit_component {C D X : SSet.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (η : SSet.Homotopy (𝟙 C) (F ≫ G)) (z : C ⟶ X) :
    (atVertex (preUnit X η) (functionSpaceVertexEquiv C X z)).edge =
      SSet.yonedaEquiv (curry (η.h ≫ z)) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda, Equiv.symm_apply_apply]
  exact restrictionFamily_atVertex η.h z

private theorem preCounit_component {C D X : SSet.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (ε : SSet.Homotopy (G ≫ F) (𝟙 D)) (z : D ⟶ X) :
    (atVertex (preCounit X ε) (functionSpaceVertexEquiv D X z)).edge =
      SSet.yonedaEquiv (curry (ε.h ≫ z)) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda, Equiv.symm_apply_apply]
  exact restrictionFamily_atVertex ε.h z

private theorem homMk_comp_eq_id_of_faces {X : SSet.{u}} {a b : X _⦋0⦌}
    (e : Edge a b) (d : Edge b a) (t : (Δ[2] : SSet.{u}) ⟶ X)
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ t = SSet.yonedaEquiv.symm e.edge)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ t = SSet.yonedaEquiv.symm d.edge)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ t = SSet.yonedaEquiv.symm (Edge.id a).edge) :
    ho e ≫ ho d = 𝟙 (ob a) := by
  rw [← SSet.HomotopyCategory.homMk_id]
  refine SSet.HomotopyCategory.homMk_comp_homMk (show Edge.CompStruct e d (Edge.id a) from ?_)
  exact ⟨SSet.yonedaEquiv t,
    by
      change X.δ (2 : Fin 3) (SSet.yonedaEquiv t) = e.edge
      rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply],
    by
      change X.δ (0 : Fin 3) (SSet.yonedaEquiv t) = d.edge
      rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply],
    by
      change X.δ (1 : Fin 3) (SSet.yonedaEquiv t) = (Edge.id a).edge
      rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem pre_left_triangle {C D X : SSet.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (η : SSet.Homotopy (𝟙 C) (F ≫ G)) (ε : SSet.Homotopy (G ≫ F) (𝟙 D))
    (z : C ⟶ X) (t : D ⊗ (Δ[2] : SSet.{u}) ⟶ C)
    (h₂ : D ◁ stdSimplex.δ (2 : Fin 3) ≫ t = G ▷ (Δ[1] : SSet.{u}) ≫ η.h)
    (h₀ : D ◁ stdSimplex.δ (0 : Fin 3) ≫ t = ε.h ≫ G)
    (h₁ : D ◁ stdSimplex.δ (1 : Fin 3) ≫ t = fst D (Δ[1] : SSet.{u}) ≫ G) :
    let x := functionSpaceVertexEquiv C X z
    let lx := ((pre G).app X).app (op ⦋0⦌) x
    ho ((atVertex (preUnit X η) x).map ((pre G).app X)) ≫ ho (atVertex (preCounit X ε) lx) =
      𝟙 (ob lx) := by
  dsimp only
  apply homMk_comp_eq_id_of_faces _ _ (curry (t ≫ z))
  · rw [← curry_natural_left, ← Category.assoc, h₂, Category.assoc, ← curry_pre_app,
      Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, preUnit_component, Equiv.symm_apply_apply]
  · rw [← curry_natural_left, ← Category.assoc, h₀, Category.assoc]
    change curry (ε.h ≫ G ≫ z) = SSet.yonedaEquiv.symm
      (atVertex (preCounit X ε) (((pre G).app X).app (op ⦋0⦌)
        (functionSpaceVertexEquiv C X z))).edge
    rw [functionSpaceVertexEquiv_pre, preCounit_component, Equiv.symm_apply_apply]
  · rw [← curry_natural_left, ← Category.assoc, h₁, Category.assoc]
    apply uncurry_injective
    rw [uncurry_curry]
    change fst D (Δ[1] : SSet.{u}) ≫ G ≫ z = uncurry
      (SSet.yonedaEquiv.symm (Edge.id (((pre G).app X).app (op ⦋0⦌)
        (functionSpaceVertexEquiv C X z))).edge)
    rw [functionSpaceVertexEquiv_pre, uncurry_idEdge]

set_option backward.isDefEq.respectTransparency false in
private theorem pre_right_triangle {C D X : SSet.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (η : SSet.Homotopy (𝟙 C) (F ≫ G)) (ε : SSet.Homotopy (G ≫ F) (𝟙 D))
    (z : D ⟶ X) (t : C ⊗ (Δ[2] : SSet.{u}) ⟶ D)
    (h₂ : C ◁ stdSimplex.δ (2 : Fin 3) ≫ t = η.h ≫ F)
    (h₀ : C ◁ stdSimplex.δ (0 : Fin 3) ≫ t = F ▷ (Δ[1] : SSet.{u}) ≫ ε.h)
    (h₁ : C ◁ stdSimplex.δ (1 : Fin 3) ≫ t = fst C (Δ[1] : SSet.{u}) ≫ F) :
    let y := functionSpaceVertexEquiv D X z
    let ry := ((pre F).app X).app (op ⦋0⦌) y
    ho (atVertex (preUnit X η) ry) ≫ ho ((atVertex (preCounit X ε) y).map ((pre F).app X)) =
      𝟙 (ob ry) := by
  dsimp only
  apply homMk_comp_eq_id_of_faces _ _ (curry (t ≫ z))
  · rw [← curry_natural_left, ← Category.assoc, h₂, Category.assoc]
    change curry (η.h ≫ F ≫ z) = SSet.yonedaEquiv.symm
      (atVertex (preUnit X η) (((pre F).app X).app (op ⦋0⦌)
        (functionSpaceVertexEquiv D X z))).edge
    rw [functionSpaceVertexEquiv_pre, preUnit_component, Equiv.symm_apply_apply]
  · rw [← curry_natural_left, ← Category.assoc, h₀, Category.assoc, ← curry_pre_app,
      Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, preCounit_component, Equiv.symm_apply_apply]
  · rw [← curry_natural_left, ← Category.assoc, h₁, Category.assoc]
    apply uncurry_injective
    rw [uncurry_curry]
    change fst C (Δ[1] : SSet.{u}) ≫ F ≫ z = uncurry
      (SSet.yonedaEquiv.symm (Edge.id (((pre F).app X).app (op ⦋0⦌)
        (functionSpaceVertexEquiv D X z))).edge)
    rw [functionSpaceVertexEquiv_pre, uncurry_idEdge]

set_option maxHeartbeats 1000000 in
/-- The counit of an adjunction exhibits the associated endofunctor as the object
classifying endomorphisms of the right adjoint. -/
public theorem adjunctionEndomorphismClassifying : HASpec.adjunctionEndomorphismClassifying.{u} := by
  intro C D _ _ G F ε hε h e0 e_v U
  let : (FunS C C).Quasicategory := functorSimplicialSet_quasicategory C C
  let : (FunS D C).Quasicategory := functorSimplicialSet_quasicategory D C
  obtain ⟨η, tF, tG, hF₂, hF₀, hF₁, hG₂, hG₀, hG₁⟩ := compatibleUnit ε hε
  let L := (pre G).app C
  let R := (pre F).app C
  let x := functionSpaceVertexEquiv C C U
  let y := functionSpaceVertexEquiv D C G
  let c := atVertex (preCounit C ε.opCounit) y
  have hc := preCounit_component ε.opCounit G
  have hinv := comparison_isIso (preUnit C η) (preCounit C ε.opCounit) x y
    (pre_left_triangle η ε.opCounit U tG hG₂ hG₀ hG₁)
    (pre_right_triangle η ε.opCounit G tF hF₂ hF₀ hF₁)
  have transfer (z : (FunS C C) _⦋0⦌) (hz : R.app (op ⦋0⦌) y = z)
      (e : Edge (L.app (op ⦋0⦌) z) y) (he : e.edge = SSet.yonedaEquiv (curry (ε.opCounit.h ≫ G))) :
      IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap L x z ≫
          rightMappingSpacePostcompose (L.app (op ⦋0⦌) x) e)) := by
    subst z
    have h : e = c := Edge.ext (he.trans hc.symm)
    rw [h]
    exact hinv
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x
      (functionSpaceVertexEquiv C C (F ≫ G))).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (L.app (op ⦋0⦌) x) y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (transfer _ (functionSpaceVertexEquiv_pre F G) e_v rfl)

end

end HABook
