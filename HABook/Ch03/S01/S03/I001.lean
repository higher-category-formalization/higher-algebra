module

public import HASpec.Ch03.S01.S03.I001
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.Operad.RelativeAlgebras
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategories.SimplexVertices
import all HigherToposTheory.Chapter1.SimplicialOvercategories
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.ContravariantModelStructure
import all HigherToposTheory.Chapter2.HomotopySubcategories
import all HigherToposTheory.Chapter2.OvercategoryRightFibration
import all HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.RightAnodyneJoins
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter7.PosetPresheafMappingSections
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory
open HigherToposTheory.PresheafToposCotensors (curry_app_vertex)
open LeanFormalizations.Quasicategories (exists_cylinderLift_of_rightFibrations leftFibrations
  mono_rightConeInclusion rightFibrations rightAnodyneExtensions_terminalCylinderEndpoint
  sectionSpace sectionSpaceHomEquiv sectionSpaceRestriction
  sectionSpaceHomEquiv_comp_parameter sectionSpaceHomEquiv_comp_restriction)
open scoped Simplicial

universe u

namespace HABook

/-- Regard the operad map as a map between the structure maps induced from the
common base operad. -/
private theorem isOperadMap_relative_restriction {A B O : SSet.{u}}
    {r : O ⟶ FinitePointed.nerve.{u}} {sA : A ⟶ FinitePointed.nerve.{u}}
    {sB : B ⟶ FinitePointed.nerve.{u}} {i : A ⟶ B} {j : B ⟶ O}
    (hi : IsOperadMap sA sB i) (hj : IsOperadMap sB r j) :
    IsOperadMap ((i ≫ j) ≫ r) (j ≫ r) i :=
  ⟨(Category.assoc _ _ _).symm, fun e he ↦ by
    rw [hj.1]
    apply hi.2 e
    rwa [(hi.comp hj).1] at he⟩

private def activeSubcomplex {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) : X.Subcomplex where
  obj n := {s | ∀ e : ⦋1⦌ ⟶ n.unop,
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      SSet.yonedaEquiv.symm (X.map e.op s) ≫ p = nerveEdge f ∧ f.toFun ⁻¹' {none} = {none}}
  map f s hs e := by
    have h := hs (e ≫ f.unop)
    rwa [op_comp, Functor.map_comp_apply] at h

private theorem activeSubcomplex_preimage {X Y : SSet.{u}} (f : X ⟶ Y)
    (p : Y ⟶ FinitePointed.nerve.{u}) :
    activeSubcomplex (f ≫ p) = (activeSubcomplex p).preimage f := by
  ext n x
  change (∀ e : ⦋1⦌ ⟶ n.unop,
      ∃ (M N : FinitePointed.{u}) (g : M ⟶ N),
        SSet.yonedaEquiv.symm (X.map e.op x) ≫ f ≫ p = nerveEdge g ∧ _) ↔
    (∀ e : ⦋1⦌ ⟶ n.unop,
      ∃ (M N : FinitePointed.{u}) (g : M ⟶ N),
        SSet.yonedaEquiv.symm (Y.map e.op (f.app n x)) ≫ p = nerveEdge g ∧ _)
  have he (e : ⦋1⦌ ⟶ n.unop) :
      SSet.yonedaEquiv.symm (Y.map e.op (f.app n x)) =
        SSet.yonedaEquiv.symm (X.map e.op x) ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      NatTrans.naturality_apply]
  simp only [he, Category.assoc]

/-- Restriction to active simplices is the ordinary base change along the active subcomplex. -/
private theorem isPullback_activeSubcomplex {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
    (r : Y ⟶ FinitePointed.nerve.{u}) (f : X ⟶ Y) (w : f ≫ r = p)
    (a : (activeSubcomplex p : SSet.{u}) ⟶ (activeSubcomplex r : SSet.{u}))
    (ha : a ≫ (activeSubcomplex r).ι = (activeSubcomplex p).ι ≫ f) :
    IsPullback (activeSubcomplex p).ι a f (activeSubcomplex r).ι := by
  subst p
  revert a
  rw [activeSubcomplex_preimage]
  intro a ha
  have h : a = (activeSubcomplex r).fromPreimage f := by
    apply (cancel_mono (activeSubcomplex r).ι).1
    rw [ha, Subcomplex.fromPreimage_ι]
  subst a
  exact ((activeSubcomplex r).isPullback_fromPreimage f).flip

/-- Transport the prescribed terminal cone along a cylinder over a fixed base diagram. -/
private theorem exists_coneLift {K X O : SSet.{u}} (q : X ⟶ O) [InnerFibration q]
    (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ X) (C : simplicialRightCone K ⟶ X)
    (h₁ : ι₁ ≫ H = simplicialRightConeDiagram.app K ≫ C)
    (hO : H ≫ q = fst K Δ[1] ≫ simplicialRightConeDiagram.app K ≫ C ≫ q) :
    ∃ G : simplicialRightCone (K ⊗ (Δ[1] : SSet.{u})) ⟶ X,
      simplicialRightConeDiagram.app _ ≫ G = H ∧
      simplicialRightConePoint.app _ ≫ G = simplicialRightConePoint.app _ ≫ C ∧
      simplicialRightConeFunctor.map ι₁ ≫ G = C ∧
      G ≫ q = simplicialRightConeFunctor.map (fst K Δ[1]) ≫ C ≫ q := by
  let b : (Δ[0] : SSet.{u}) ⟶ X := simplicialRightConePoint.app K ≫ C
  let Y := K ⊗ (Δ[1] : SSet.{u})
  let e := simplicialOvercategoryHomEquiv b K
  let eO := simplicialOvercategoryHomEquiv (b ≫ q) Y
  let α := e.symm ⟨C, rfl⟩
  let CO : simplicialRightCone Y ⟶ O := simplicialRightConeFunctor.map (fst K Δ[1]) ≫ C ≫ q
  have hapex {L M : SSet.{u}} (f : L ⟶ M) :
      simplicialRightConePoint.app L ≫ simplicialRightConeFunctor.map f =
        simplicialRightConePoint.app M := by
    simpa using (simplicialRightConePoint.naturality f).symm
  have hCO : simplicialRightConePoint.app Y ≫ CO = b ≫ q := by
    change simplicialRightConePoint.app Y ≫ (simplicialRightConeFunctor.map (fst K Δ[1]) ≫ C ≫ q) = b ≫ q
    rw [← Category.assoc, hapex]
    exact (Category.assoc _ _ _).symm
  let γ := eO.symm ⟨CO, hCO⟩
  have hγ : (eO γ).val = CO :=
    congrArg Subtype.val (eO.apply_symm_apply _)
  have hα : (e α).val = C :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have hproj : H ≫ q = γ ≫ simplicialOvercategoryProjection (b ≫ q) := by
    rw [simplicialOvercategoryProjection_homEquiv, hγ, hO]
    change _ = simplicialRightConeDiagram.app Y ≫ (simplicialRightConeFunctor.map (fst K Δ[1]) ≫ C ≫ q)
    have h := (simplicialRightConeDiagram.naturality (fst K Δ[1])).symm
    change simplicialRightConeDiagram.app Y ≫ simplicialRightConeFunctor.map (fst K Δ[1]) =
      fst K Δ[1] ≫ simplicialRightConeDiagram.app K at h
    rw [reassoc_of% h]
  let β := pullback.lift H γ hproj
  let p := simplicialOvercategoryRelativeProjection b q
  have hw : α ≫ p = ι₁ ≫ β := by
    apply pullback.hom_ext
    · simp only [p, β, Category.assoc, simplicialOvercategoryRelativeProjection_fst,
        pullback.lift_fst]
      rw [simplicialOvercategoryProjection_homEquiv, hα, h₁]
      rfl
    · simp only [p, β, Category.assoc, simplicialOvercategoryRelativeProjection_snd,
        pullback.lift_snd]
      apply (simplicialOvercategoryHomEquiv (b ≫ q) K).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_postcomp, hα,
        simplicialOvercategoryHomEquiv_naturality, hγ]
      change C ≫ q = simplicialRightConeFunctor.map ι₁ ≫ CO
      simp [CO, ← CategoryTheory.Functor.map_comp_assoc]
  obtain ⟨g, h₁g, hpg⟩ := exists_cylinderLift_of_rightFibrations p
    ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryRelativeProjection b q)) α β hw
  let G := (simplicialOvercategoryHomEquiv b Y g).val
  have hfst := congrArg (· ≫ pullback.fst _ _) hpg
  have hsnd := congrArg (· ≫ pullback.snd _ _) hpg
  simp only [p, β, Category.assoc, simplicialOvercategoryRelativeProjection_fst,
    simplicialOvercategoryRelativeProjection_snd, pullback.lift_fst, pullback.lift_snd] at hfst hsnd
  refine ⟨G, ?_, (simplicialOvercategoryHomEquiv b Y g).property, ?_, ?_⟩
  · exact (simplicialOvercategoryProjection_homEquiv b g).symm.trans hfst
  · have h := congrArg (fun f ↦ (e f).val) h₁g
    rw [hα, simplicialOvercategoryHomEquiv_naturality] at h
    exact h
  · change (simplicialOvercategoryHomEquiv b Y g).val ≫ q = CO
    rw [← simplicialOvercategoryHomEquiv_postcomp, hsnd]
    exact hγ


/-- Transport a terminal cone along the specified diagram in the total operad. The
base-change square for active simplices supplies the diagram in the active subcomplex. -/
private theorem exists_activeConeLift {K X O : SSet.{u}} (q : X ⟶ O) [InnerFibration q]
    (s : X ⟶ FinitePointed.nerve.{u}) (r : O ⟶ FinitePointed.nerve.{u}) (w : q ≫ r = s)
    (a : (activeSubcomplex s : SSet.{u}) ⟶ (activeSubcomplex r : SSet.{u}))
    (wa : a ≫ (activeSubcomplex r).ι = (activeSubcomplex s).ι ≫ q)
    (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (C : simplicialRightCone K ⟶ (activeSubcomplex s : SSet.{u}))
    (h₁ : ι₁ ≫ H = simplicialRightConeDiagram.app K ≫ C ≫ (activeSubcomplex s).ι)
    (hO : H ≫ q = fst K Δ[1] ≫ simplicialRightConeDiagram.app K ≫ C ≫ a ≫
      (activeSubcomplex r).ι) :
    ∃ G : simplicialRightCone (K ⊗ (Δ[1] : SSet.{u})) ⟶ (activeSubcomplex s : SSet.{u}),
      simplicialRightConeDiagram.app _ ≫ G ≫ (activeSubcomplex s).ι = H ∧
      simplicialRightConePoint.app _ ≫ G = simplicialRightConePoint.app _ ≫ C ∧
      simplicialRightConeFunctor.map ι₁ ≫ G = C ∧
      G ≫ a = simplicialRightConeFunctor.map (fst K Δ[1]) ≫ C ≫ a := by
  let pb := isPullback_activeSubcomplex s r q w a wa
  let B := fst K Δ[1] ≫ simplicialRightConeDiagram.app K ≫ C ≫ a
  let h : H ≫ q = B ≫ (activeSubcomplex r).ι := by simpa only [B, Category.assoc] using hO
  let H' := pb.lift H B h
  have hX : H' ≫ (activeSubcomplex s).ι = H := pb.lift_fst _ _ _
  have hBase : H' ≫ a = B := pb.lift_snd _ _ _
  have : InnerFibration a :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback pb (mem_innerFibrations q))
  have hTerm : ι₁ ≫ H' = simplicialRightConeDiagram.app K ≫ C := by
    apply (cancel_mono (activeSubcomplex s).ι).1
    simpa only [Category.assoc, hX] using h₁
  obtain ⟨G, hG, hapex, hterm, hbase⟩ := exists_coneLift a H' C hTerm hBase
  exact ⟨G, by rw [← Category.assoc, hG, hX], hapex, hterm, hbase⟩

set_option backward.isDefEq.respectTransparency false in
/-- The uncurried algebra edge has the prescribed restriction at its terminal endpoint. -/
private theorem freeAlgebraRestriction_terminal {A B C O : SSet.{u}}
    {r : O ⟶ FinitePointed.nerve.{u}} {i : A ⟶ B} {j : B ⟶ O} {q : C ⟶ O}
    {θ : (relativeAlgebraSubcomplex r j q : SSet.{u}) ⟶
      (relativeAlgebraSubcomplex r (i ≫ j) q : SSet.{u})}
    (hθ : θ ≫ mapsOverInclusion (i ≫ j) q (IsOperadMap ((i ≫ j) ≫ r) (q ≫ r)) =
      mapsOverInclusion j q (IsOperadMap (j ≫ r) (q ≫ r)) ≫ (pre i).app C)
    {F : (relativeAlgebraSubcomplex r (i ≫ j) q : SSet.{u}) _⦋0⦌}
    (F' : (relativeAlgebraSubcomplex r j q : SSet.{u}) _⦋0⦌)
    (f : Edge F (θ.app (op ⦋0⦌) F')) :
    ι₁ ≫ uncurry (SSet.yonedaEquiv.symm f.edge ≫
      mapsOverInclusion (i ≫ j) q (IsOperadMap ((i ≫ j) ≫ r) (q ≫ r))) =
      i ≫ (overMappingSpaceVertexEquiv (Over.mk j) (Over.mk q) F'.1).left := by
  apply (functionSpaceVertexEquiv A C).injective
  rw [SSet.ι₁, ← curry_app_vertex _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)), curry_uncurry]
  change ((SSet.yonedaEquiv.symm f.edge ≫ mapsOverInclusion (i ≫ j) q
    (IsOperadMap ((i ≫ j) ≫ r) (q ≫ r))).app (op ⦋0⦌) _) = _
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, HigherAlgebra.Quasicategories.edge_app_one]
  have ht := ConcreteCategory.congr_hom (NatTrans.congr_app hθ (op ⦋0⦌)) F'
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    NatTrans.comp_app, ConcreteCategory.comp_apply] at ht
  rw [ht, ← functionSpaceVertexEquiv_symm_mapsOverInclusion]
  let v := (mapsOverInclusion j q (IsOperadMap (j ≫ r) (q ≫ r))).app (op ⦋0⦌) F'
  change ((pre i).app C).app (op ⦋0⦌) v =
    functionSpaceVertexEquiv A C (i ≫ (functionSpaceVertexEquiv B C).symm v)
  simpa only [Equiv.apply_symm_apply] using
    functionSpaceVertexEquiv_pre i ((functionSpaceVertexEquiv B C).symm v)

private def activePointed : MorphismProperty FinitePointed.{u} :=
  fun _ _ f ↦ f.toFun ⁻¹' {none} = {none}

private instance : activePointed.{u}.IsMultiplicative where
  id_mem X := FinitePointed.active_iso X X (Iso.refl X)
  comp_mem f g := FinitePointed.active_comp _ _ _ f g

private theorem activeNerve_eq_range :
    activeSubcomplex (𝟙 FinitePointed.nerve.{u}) =
      Subcomplex.range (nerveMap (wideSubcategoryInclusion activePointed.{u})) := by
  let W := activePointed.{u}
  ext n x
  change (∀ e : ⦋1⦌ ⟶ n.unop, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      SSet.yonedaEquiv.symm (FinitePointed.nerve.map e.op x) ≫ 𝟙 _ = nerveEdge f ∧ W f) ↔
    (x ∈ (Subcomplex.range (nerveMap (wideSubcategoryInclusion W))).obj n)
  have hRange :
      (x ∈ (Subcomplex.range (nerveMap (wideSubcategoryInclusion W))).obj n) ↔
        ∀ ⦃a b : Fin (n.unop.len + 1)⦄ (f : a ⟶ b), W (x.map f) := by
    constructor
    · rintro ⟨s, rfl⟩ a b f
      exact (s.map f).property
    · intro h
      let s : (nerve (WideSubcategory W)).obj n :=
        { obj a := ⟨x.obj a⟩
          map f := ⟨x.map f, h f⟩
          map_id a := WideSubcategory.hom_ext W (x.map_id a)
          map_comp f g := WideSubcategory.hom_ext W (x.map_comp f g) }
      refine ⟨s, ?_⟩
      change s ⋙ wideSubcategoryInclusion W = x
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
      intro a b f
      simp [s]
      exact (Category.id_comp _).symm
  rw [hRange]
  constructor
  · intro h a b f
    obtain ⟨M, N, g, hg, hactive⟩ := h (edgeOfOrdinalArrow f)
    rw [Category.comp_id, nerve_map_edgeOfOrdinalArrow] at hg
    have heq : ComposableArrows.mk₁ (x.map f) = ComposableArrows.mk₁ g :=
      SSet.yonedaEquiv.symm.injective hg
    have hactiveEq : W (x.map f) = W g :=
      congrArg (fun σ : ComposableArrows FinitePointed.{u} 1 ↦ W σ.hom) heq
    exact hactiveEq.symm ▸ hactive
  · intro h e
    let F : Fin 2 ⥤ Fin (n.unop.len + 1) := (SimplexCategory.toCat.map e).toFunctor
    let f := F.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    refine ⟨_, _, x.map f, ?_, h f⟩
    rw [Category.comp_id]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change (FinitePointed.nerve.map e.op x) = ComposableArrows.mk₁ (x.map f)
    refine ComposableArrows.ext₁ rfl rfl ?_
    rfl

private theorem quasicategory_activeSubcomplex {X : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ FinitePointed.nerve.{u}) : (activeSubcomplex p : SSet.{u}).Quasicategory := by
  let W := activePointed.{u}
  let F := wideSubcategoryInclusion W
  have : Mono (nerveMap F) :=
    LeanFormalizations.Quasicategories.nerveMap_mono_of_injective F
      (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg WideSubcategory.mk h)
  let e : nerve (WideSubcategory W) ≅ (Subcomplex.range (nerveMap F) : SSet.{u}) :=
    asIso (Subcomplex.toRange (nerveMap F))
  have : (Subcomplex.range (nerveMap F) : SSet.{u}).Quasicategory := by
    let : InnerFibration e.inv :=
      (innerFibration_iff _).2 (MorphismProperty.of_isIso _ _)
    exact quasicategory_of_innerFibration e.inv
  have : (activeSubcomplex (𝟙 FinitePointed.nerve.{u}) : SSet.{u}).Quasicategory :=
    activeNerve_eq_range ▸ inferInstance
  have hA : activeSubcomplex p =
      (activeSubcomplex (𝟙 FinitePointed.nerve.{u})).preimage p := by
    simpa only [Category.comp_id] using
      activeSubcomplex_preimage p (𝟙 FinitePointed.nerve.{u})
  rw [hA]
  let : InnerFibration p := (innerFibration_nerve_iff_quasicategory _).2 inferInstance
  let a := (activeSubcomplex (𝟙 FinitePointed.nerve.{u})).fromPreimage p
  let : InnerFibration a := (innerFibration_iff _).2 (innerFibrations.of_isPullback
    ((activeSubcomplex (𝟙 FinitePointed.nerve.{u})).isPullback_fromPreimage p).flip
    (mem_innerFibrations p))
  exact quasicategory_of_innerFibration a

private noncomputable def coherentEndpoint (K : SSet.{u}) (v : coherentIso.{u} _⦋0⦌) :
    K ⟶ K ⊗ coherentIso.{u} :=
  lift (𝟙 K) (SSet.const v)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_coherentInitialLiftFamily {K X Y : SSet.{u}}
    (p : X ⟶ Y) (hp : rightFibrations p) (b : K ⊗ (Δ[1] : SSet.{u}) ⟶ Y)
    (s t : K ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (hs : s ≫ p = b) (ht : t ≫ p = b)
    (h₁ : ι₁ ≫ s = ι₁ ≫ t) :
    ∃ H : K ⊗ coherentIso.{u} ⟶ X,
      coherentEndpoint K coherentIso.x₀ ≫ H = ι₀ ≫ s ∧
      coherentEndpoint K coherentIso.x₁ ≫ H = ι₀ ≫ t ∧
      H ≫ p = fst K coherentIso ≫ ι₀ ≫ b := by
  let YK := K ⊗ (Δ[1] : SSet.{u})
  let E := sectionSpaceHomEquiv p b (Δ[0] : SSet.{u})
  let S := E.symm ⟨fst YK Δ[0] ≫ s, by rw [Category.assoc, hs]⟩
  let T := E.symm ⟨fst YK Δ[0] ≫ t, by rw [Category.assoc, ht]⟩
  have hS : (E S).val = fst YK Δ[0] ≫ s := congrArg Subtype.val (E.apply_symm_apply _)
  have hT : (E T).val = fst YK Δ[0] ≫ t := congrArg Subtype.val (E.apply_symm_apply _)
  let ev := sectionSpaceRestriction (ι₁ (X := K)) p b
  have he : S ≫ ev = T ≫ ev := by
    apply (sectionSpaceHomEquiv p (ι₁ ≫ b) Δ[0]).injective
    apply Subtype.ext
    change (sectionSpaceHomEquiv p (ι₁ ≫ b) Δ[0]
      (S ≫ sectionSpaceRestriction ι₁ p b)).val =
      (sectionSpaceHomEquiv p (ι₁ ≫ b) Δ[0]
        (T ≫ sectionSpaceRestriction ι₁ p b)).val
    rw [sectionSpaceHomEquiv_comp_restriction, sectionSpaceHomEquiv_comp_restriction, hS, hT,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      ← Category.assoc, Category.assoc, h₁]
  obtain ⟨R, hR₀, hR₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    (rlp_monomorphisms_sectionSpaceRestriction_of_rightAnodyne hp
      (rightAnodyneExtensions_terminalCylinderEndpoint K) b) rfl he.symm
  let j : coherentIso.{u} ⟶ (Δ[0] : SSet.{u}) ⊗ coherentIso.{u} :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  let U := j ≫ R
  let G := (sectionSpaceHomEquiv p b coherentIso U).val
  let H := (ι₀ ▷ coherentIso.{u}) ≫ G
  have hEnd (v : coherentIso.{u} _⦋0⦌) (a : YK ⟶ X) (A : Δ[0] ⟶ sectionSpace p b)
      (ha : (E A).val = fst YK Δ[0] ≫ a)
      (hR : coherentEndpoint Δ[0] v ≫ R = A) :
      coherentEndpoint K v ≫ H = ι₀ ≫ a := by
    let v₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u} := SSet.const v
    let vK : K ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from K
    have hj : v₀ ≫ j = coherentEndpoint Δ[0] v := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp only [j, coherentEndpoint, Category.assoc, CartesianMonoidalCategory.lift_snd,
          Category.comp_id, v₀]
    have hAU : v₀ ≫ U = A := by
      change v₀ ≫ j ≫ R = A
      rw [← Category.assoc, hj, hR]
    have hWhisker : coherentEndpoint K v ≫ (ι₀ ▷ coherentIso.{u}) =
        lift ι₀ vK ≫ (YK ◁ v₀) := by
      rw [coherentEndpoint, CartesianMonoidalCategory.lift_whiskerRight,
        CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
      rw [show vK ≫ v₀ = SSet.const v from SSet.comp_const _ _]
    have hG := sectionSpaceHomEquiv_comp_parameter p b U v₀
    rw [hAU, ha] at hG
    change coherentEndpoint K v ≫ (ι₀ ▷ coherentIso.{u}) ≫ G = _
    rw [reassoc_of% hWhisker, ← hG, ← Category.assoc, CartesianMonoidalCategory.lift_fst]
  refine ⟨H, hEnd _ s S hS hR₀, hEnd _ t T hT hR₁, ?_⟩
  change ((ι₀ ▷ coherentIso.{u}) ≫ G) ≫ p = _
  rw [Category.assoc, (sectionSpaceHomEquiv p b coherentIso U).property,
    CartesianMonoidalCategory.whiskerRight_fst_assoc]


set_option backward.isDefEq.respectTransparency false in
private theorem exists_coherentConeFamily_of_lifts {K X O : SSet.{u}} (q : X ⟶ O) [InnerFibration q]
    (G₀ G₁ : simplicialRightCone (K ⊗ (Δ[1] : SSet.{u})) ⟶ X)
    (hapex : simplicialRightConePoint.app _ ≫ G₁ = simplicialRightConePoint.app _ ≫ G₀)
    (hdiag : simplicialRightConeDiagram.app _ ≫ G₁ = simplicialRightConeDiagram.app _ ≫ G₀)
    (hbase : G₁ ≫ q = G₀ ≫ q)
    (h₁ : simplicialRightConeFunctor.map ι₁ ≫ G₁ = simplicialRightConeFunctor.map ι₁ ≫ G₀) :
    ∃ H : simplicialRightCone (K ⊗ coherentIso.{u}) ⟶ X,
      simplicialRightConeFunctor.map (coherentEndpoint K coherentIso.x₀) ≫ H =
        simplicialRightConeFunctor.map ι₀ ≫ G₀ ∧
      simplicialRightConeFunctor.map (coherentEndpoint K coherentIso.x₁) ≫ H =
        simplicialRightConeFunctor.map ι₀ ≫ G₁ := by
  let Y := K ⊗ (Δ[1] : SSet.{u})
  let b : (Δ[0] : SSet.{u}) ⟶ X := simplicialRightConePoint.app Y ≫ G₀
  let e := simplicialOvercategoryHomEquiv b Y
  let z₀ := e.symm ⟨G₀, rfl⟩
  let z₁ := e.symm ⟨G₁, hapex⟩
  have hz₀ : (e z₀).val = G₀ := congrArg Subtype.val (e.apply_symm_apply _)
  have hz₁ : (e z₁).val = G₁ := congrArg Subtype.val (e.apply_symm_apply _)
  let p := simplicialOvercategoryRelativeProjection b q
  have hp := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryRelativeProjection b q)
  have hz : z₁ ≫ p = z₀ ≫ p := by
    apply pullback.hom_ext
    · simp only [p, Category.assoc, simplicialOvercategoryRelativeProjection_fst]
      rw [simplicialOvercategoryProjection_homEquiv, simplicialOvercategoryProjection_homEquiv]
      change simplicialRightConeDiagram.app Y ≫ (e z₁).val =
        simplicialRightConeDiagram.app Y ≫ (e z₀).val
      rw [hz₁, hz₀, hdiag]
    · simp only [p, Category.assoc, simplicialOvercategoryRelativeProjection_snd]
      apply (simplicialOvercategoryHomEquiv (b ≫ q) Y).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_postcomp,
        hz₁, hz₀, hbase]
  have he : ι₁ ≫ z₀ = ι₁ ≫ z₁ := by
    apply (simplicialOvercategoryHomEquiv b K).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_naturality, hz₀, hz₁]
    exact h₁.symm
  obtain ⟨H, hH₀, hH₁, _⟩ := exists_coherentInitialLiftFamily p hp (z₀ ≫ p) z₀ z₁ rfl hz he
  let η := (simplicialOvercategoryHomEquiv b (K ⊗ coherentIso.{u}) H).val
  refine ⟨η, ?_, ?_⟩
  · have h := congrArg (fun f ↦ (simplicialOvercategoryHomEquiv b K f).val) hH₀
    rw [simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_naturality, hz₀] at h
    exact h
  · have h := congrArg (fun f ↦ (simplicialOvercategoryHomEquiv b K f).val) hH₁
    rw [simplicialOvercategoryHomEquiv_naturality, simplicialOvercategoryHomEquiv_naturality, hz₁] at h
    exact h

private def restrictMap {X A B : SSet.{u}} (W : X.Subcomplex)
    {pA : A ⟶ X} {pB : B ⟶ X} (f : A ⟶ B) (hf : f ≫ pB = pA) :
    (W.preimage pA : SSet.{u}) ⟶ (W.preimage pB : SSet.{u}) := by
  subst pA
  exact (W.preimage pB).fromPreimage f

@[reassoc]
private theorem restrictMap_ι {X A B : SSet.{u}} (W : X.Subcomplex)
    {pA : A ⟶ X} {pB : B ⟶ X} (f : A ⟶ B) (hf : f ≫ pB = pA) :
    restrictMap W f hf ≫ (W.preimage pB).ι = (W.preimage pA).ι ≫ f := by
  subst pA
  rfl

private theorem isPullback_restrictMap {X A B : SSet.{u}} (W : X.Subcomplex)
    {pA : A ⟶ X} {pB : B ⟶ X} (f : A ⟶ B) (hf : f ≫ pB = pA) :
    IsPullback (W.preimage pA).ι (restrictMap W f hf) f (W.preimage pB).ι := by
  subst pA
  exact ((W.preimage pB).isPullback_fromPreimage f).flip

private theorem trivialKanFibrations_pullback_of_square {X A B C D : SSet.{u}} (W : X.Subcomplex)
    (pD : D ⟶ X) (f : A ⟶ B) (g : C ⟶ D) (rA : A ⟶ C) (rB : B ⟶ D)
    (sq : f ≫ rB = rA ≫ g) (hf : IsLeftFibration f) (hg : IsLeftFibration g)
    (hA : trivialKanFibrations rA) (hB : trivialKanFibrations rB) :
    trivialKanFibrations (pullback.snd f (W.preimage (rB ≫ pD)).ι) ↔
      trivialKanFibrations (pullback.snd g (W.preimage pD).ι) := by
  let pB := rB ≫ pD
  let pC := g ≫ pD
  let pA := f ≫ pB
  have comm : rA ≫ pC = pA := by simp only [pA, pB, pC, ← Category.assoc, sq]
  let f' := restrictMap W f (rfl : f ≫ pB = pA)
  let g' := restrictMap W g (rfl : g ≫ pD = pC)
  let a' := restrictMap W rA comm
  let b' := restrictMap W rB (rfl : rB ≫ pD = pB)
  let pbF : IsPullback (W.preimage pA).ι f' f (W.preimage pB).ι := isPullback_restrictMap W f (rfl : f ≫ pB = pA)
  let pbG : IsPullback (W.preimage pC).ι g' g (W.preimage pD).ι := isPullback_restrictMap W g (rfl : g ≫ pD = pC)
  have eqF : trivialKanFibrations f' ↔ trivialKanFibrations (pullback.snd f (W.preimage pB).ι) := by
    have e : trivialKanFibrations pbF.isoPullback.hom :=
      MorphismProperty.of_isIso _ _
    constructor
    · intro h
      rw [← Category.id_comp (pullback.snd f (W.preimage pB).ι), ← pbF.isoPullback.inv_hom_id,
        Category.assoc, pbF.isoPullback_hom_snd]
      exact trivialKanFibrations.comp_mem _ _ (MorphismProperty.of_isIso _ _) h
    · intro h
      rw [← pbF.isoPullback_hom_snd]
      exact trivialKanFibrations.comp_mem _ _ e h
  have eqG : trivialKanFibrations g' ↔ trivialKanFibrations (pullback.snd g (W.preimage pD).ι) := by
    constructor
    · intro h
      rw [← Category.id_comp (pullback.snd g (W.preimage pD).ι), ← pbG.isoPullback.inv_hom_id,
        Category.assoc, pbG.isoPullback_hom_snd]
      exact trivialKanFibrations.comp_mem _ _ (MorphismProperty.of_isIso _ _) h
    · intro h
      rw [← pbG.isoPullback_hom_snd]
      exact trivialKanFibrations.comp_mem _ _ (MorphismProperty.of_isIso _ _) h
  have ha' : trivialKanFibrations a' :=
    trivialKanFibrations.of_isPullback (isPullback_restrictMap W rA comm) hA
  have hb' : trivialKanFibrations b' :=
    trivialKanFibrations.of_isPullback (isPullback_restrictMap W rB rfl) hB
  have hf' : IsLeftFibration f' := (isLeftFibration_iff_leftFibrations _).2
    (leftFibrations.of_isPullback pbF ((isLeftFibration_iff_leftFibrations _).1 hf))
  have hg' : IsLeftFibration g' := (isLeftFibration_iff_leftFibrations _).2
    (leftFibrations.of_isPullback pbG ((isLeftFibration_iff_leftFibrations _).1 hg))
  have sq' : f' ≫ b' = a' ≫ g' := by
    apply (cancel_mono (W.preimage pD).ι).1
    have hhf : f' ≫ (W.preimage pB).ι = (W.preimage pA).ι ≫ f := restrictMap_ι W f rfl
    have hhg : g' ≫ (W.preimage pD).ι = (W.preimage pC).ι ≫ g := restrictMap_ι W g rfl
    have hha : a' ≫ (W.preimage pC).ι = (W.preimage pA).ι ≫ rA := restrictMap_ι W rA comm
    have hhb : b' ≫ (W.preimage pD).ι = (W.preimage pB).ι ≫ rB := restrictMap_ι W rB rfl
    simp only [Category.assoc, hhb, hhg, reassoc_of% hhf, reassoc_of% hha]
    exact (Category.assoc _ _ _).trans ((congrArg ((W.preimage pA).ι ≫ ·) sq).trans
      (Category.assoc _ _ _).symm)
  rw [← eqF, ← eqG]
  constructor
  · intro h
    have hComp : trivialKanFibrations (a' ≫ g') := by
      rw [← sq']
      exact trivialKanFibrations.comp_mem _ _ h hb'
    exact trivialKanFibrations_of_isLeftFibration_of_comp_left ha' hg' hComp
  · intro h
    have hComp : trivialKanFibrations (f' ≫ b') := by
      rw [sq']
      exact trivialKanFibrations.comp_mem _ _ ha' h
    exact trivialKanFibrations_of_isLeftFibration_of_comp_right hf' hb' hComp


private noncomputable abbrev targetProjection {K L X O : SSet.{u}} (k : K ⟶ L) (C : L ⟶ X) (q : X ⟶ O) :
    relativeSimplicialUndercategory k C q ⟶ X :=
  pullback.fst _ _ ≫ simplicialUndercategoryProjection (k ≫ C)

/-- Right-anodyne changes of cone shape preserve the colimit comparison restricted to
targets lying in a fixed subcomplex of the total quasicategory. -/
private theorem restrictedComparison_of_rightAnodyne_square
    {K K' L L' X O : SSet.{u}} [X.Quasicategory] [O.Quasicategory]
    (W : X.Subcomplex) (k : K ⟶ L) [Mono k] (k' : K' ⟶ L') [Mono k']
    (u₀ : K ⟶ K') (hu₀ : IsRightAnodyne u₀) (u : L ⟶ L') (hu : IsRightAnodyne u)
    (hsq : k ≫ u = u₀ ≫ k') (H : L' ⟶ X) (q : X ⟶ O) [InnerFibration q] :
    trivialKanFibrations (pullback.snd (simplicialUndercategoryRelativeComparison k (u ≫ H) q)
      (W.preimage (targetProjection k (u ≫ H) q)).ι) ↔
    trivialKanFibrations (pullback.snd (simplicialUndercategoryRelativeComparison k' H q)
      (W.preimage (targetProjection k' H q)).ι) := by
  let rL : simplicialUndercategory H ⟶ simplicialUndercategory (u ≫ H) :=
    simplicialUndercategoryChange (r := u ≫ H) H u (𝟙 X) (by simp)
  have hrL : trivialKanFibrations rL :=
    trivialKanFibrations_simplicialUndercategoryRestrict u hu H
  let rR := relativeRestrictionMap₁ k k' u₀ u hsq H q ≫ relativeRestrictionMap₂ k k' u₀ u hsq H q
  have hrR : trivialKanFibrations rR := trivialKanFibrations.comp_mem _ _
      (trivialKanFibrations_relativeRestrictionMap₁ k k' u₀ hu₀ u hsq H q)
      (trivialKanFibrations_relativeRestrictionMap₂ k k' u₀ u hu hsq H q)
  have hSq : simplicialUndercategoryRelativeComparison k' H q ≫ rR =
      rL ≫ simplicialUndercategoryRelativeComparison k (u ≫ H) q := by
    apply pullback.hom_ext
    · simp only [rL, rR, relativeRestrictionMap₁, relativeRestrictionMap₂, Category.assoc,
        pullback.lift_fst, simplicialUndercategoryRelativeComparison_fst_assoc,
        simplicialUndercategoryRelativeComparison_fst]
      rw [undercategoryChange_comp, undercategoryChange_comp]
      exact simplicialUndercategoryChange_eq H _ (k ≫ u) _ (𝟙 X ≫ 𝟙 X) hsq.symm rfl _
    · simp only [rL, rR, relativeRestrictionMap₁, relativeRestrictionMap₂, Category.assoc,
        pullback.lift_snd, pullback.lift_snd_assoc, simplicialUndercategoryRelativeComparison_snd_assoc,
        simplicialUndercategoryRelativeComparison_snd]
      rw [undercategoryChange_comp, undercategoryChange_comp]
      exact simplicialUndercategoryChange_eq H _ (𝟙 L ≫ u) _ (𝟙 X ≫ q) (by simp) (by simp) _
  have hp : rR ≫ targetProjection k (u ≫ H) q = targetProjection k' H q := by
    simp only [targetProjection, rR, relativeRestrictionMap₁, relativeRestrictionMap₂,
      Category.assoc, pullback.lift_fst_assoc]
    rw [simplicialUndercategoryChange_projection, Category.comp_id]
  have h := trivialKanFibrations_pullback_of_square W (targetProjection k (u ≫ H) q)
    _ _ rL rR hSq
    (isLeftFibration_simplicialUndercategoryRelativeComparison k' H q)
    (isLeftFibration_simplicialUndercategoryRelativeComparison k (u ≫ H) q) hrL hrR
  rw [hp] at h
  exact h.symm


private theorem fullSubcategory_preimage_of_vertices {X B : SSet.{u}} (v : B ⟶ X)
    (P : X _⦋0⦌ → Prop) :
    fullSubcategory B (fun b ↦ P (v.app (op ⦋0⦌) (HomotopyCategory.objEquiv b))) =
      (fullSubcategory X (fun b ↦ P (HomotopyCategory.objEquiv b))).preimage v := by
  ext n x
  change (∀ e : ⦋0⦌ ⟶ n.unop, P (v.app _ (B.map e.op x))) ↔
    (∀ e : ⦋0⦌ ⟶ n.unop, P (X.map e.op (v.app n x)))
  simp only [NatTrans.naturality_apply]

private def restrictedColimit {K X O : SSet.{u}} (P : X _⦋0⦌ → Prop) (q : X ⟶ O)
    (C : simplicialRightCone K ⟶ X) : Prop :=
  let k := simplicialRightConeDiagram.app K
  let v := targetProjection k C q
  let W := fullSubcategory X (fun b ↦ P (HomotopyCategory.objEquiv b))
  trivialKanFibrations (pullback.snd (simplicialUndercategoryRelativeComparison k C q)
    (W.preimage v).ι)

/-- The restricted colimit test transfers between the endpoints of a coherent family
of cones with a common cone point. -/
private theorem restrictedColimit_iff_of_coherentConeFamily {K X O : SSet.{u}}
    [X.Quasicategory] [O.Quasicategory] (P : X _⦋0⦌ → Prop) (q : X ⟶ O) [InnerFibration q]
    (H : simplicialRightCone (K ⊗ coherentIso.{u}) ⟶ X) :
    restrictedColimit P q
      (simplicialRightConeFunctor.map (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const coherentIso.x₀)) ≫ H) ↔
    restrictedColimit P q
      (simplicialRightConeFunctor.map (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const coherentIso.x₁)) ≫ H) := by
  let W := fullSubcategory X (fun b ↦ P (HomotopyCategory.objEquiv b))
  let k := simplicialRightConeDiagram.app K
  let k' := simplicialRightConeDiagram.app (K ⊗ coherentIso.{u})
  have : Mono k := mono_rightConeInclusion _
  have : Mono k' := mono_rightConeInclusion _
  have aux (v : coherentIso.{u} _⦋0⦌) :
      restrictedColimit P q
        (simplicialRightConeFunctor.map (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const v)) ≫ H) ↔
      restrictedColimit P q H := by
    let e : K ⟶ K ⊗ coherentIso.{u} := CartesianMonoidalCategory.lift (𝟙 K) (SSet.const v)
    have he : IsRightAnodyne e := isRightAnodyne_coherentIso_endpoint K v
    let : Mono e := mono_of_isRightAnodyne he
    have hcone : IsRightAnodyne (simplicialRightConeFunctor.map e) :=
      isRightAnodyne_simplicialJoin_map_point e
    have sq : k ≫ simplicialRightConeFunctor.map e = e ≫ k' :=
      (simplicialRightConeDiagram.naturality e).symm
    exact restrictedComparison_of_rightAnodyne_square W k k' e he
      (simplicialRightConeFunctor.map e) hcone sq H q
  exact (aux coherentIso.x₀).trans (aux coherentIso.x₁).symm


/-- Changing the chosen lift preserves the restricted colimit test after postcomposition
by any fixed map on the active simplicial set, including tensoring with a fixed object. -/
private theorem restrictedColimit_iff_of_coneLifts {K X O : SSet.{u}}
    [X.Quasicategory] [O.Quasicategory] (P : X _⦋0⦌ → Prop) (q : X ⟶ O) [InnerFibration q]
    (G₀ G₁ : simplicialRightCone (K ⊗ (Δ[1] : SSet.{u})) ⟶ X)
    (hapex : simplicialRightConePoint.app _ ≫ G₁ = simplicialRightConePoint.app _ ≫ G₀)
    (hdiag : simplicialRightConeDiagram.app _ ≫ G₁ = simplicialRightConeDiagram.app _ ≫ G₀)
    (hbase : G₁ ≫ q = G₀ ≫ q)
    (h₁ : simplicialRightConeFunctor.map ι₁ ≫ G₁ = simplicialRightConeFunctor.map ι₁ ≫ G₀)
    (t : X ⟶ X) :
    restrictedColimit P q (simplicialRightConeFunctor.map ι₀ ≫ G₀ ≫ t) ↔
      restrictedColimit P q (simplicialRightConeFunctor.map ι₀ ≫ G₁ ≫ t) := by
  obtain ⟨J, hJ₀, hJ₁⟩ := exists_coherentConeFamily_of_lifts q G₀ G₁ hapex hdiag hbase h₁
  have hTransfer := restrictedColimit_iff_of_coherentConeFamily P q (J ≫ t)
  change restrictedColimit P q (simplicialRightConeFunctor.map
      (coherentEndpoint K coherentIso.x₀) ≫ J ≫ t) ↔
    restrictedColimit P q (simplicialRightConeFunctor.map
      (coherentEndpoint K coherentIso.x₁) ≫ J ≫ t) at hTransfer
  rw [← Category.assoc, ← Category.assoc, hJ₀, hJ₁] at hTransfer
  simpa only [Category.assoc] using hTransfer

/-- The restriction functor and terminal-endpoint lift used in HA Definition 3.1.3.1
exist, and the operadic colimit condition is independent of the lift. -/
public theorem freeAlgebra : HASpec.freeAlgebra.{u} := by
  unfold HASpec.freeAlgebra
  intro inert active ρ β isInfinityOperad inertEdge activeEdge isOperadMap isOperadFibration
    vertex one actSub actMap ActFin isOplus isWeakOperadicColimit isOperadicColimit Fun map AlgOver
    O C A B _ _ _ _ r sC sA sB q i j _ _ _ _ hq hi hj AlgB AlgA qAct iAct jAct
  obtain ⟨θ, hθ⟩ := exists_mapsOverSubcomplex_precomp i (p := q) (b := j) rfl
    (Q := IsOperadMap (j ≫ r) (q ≫ r))
    (Q' := IsOperadMap ((i ≫ j) ≫ r) (q ≫ r))
    (fun _ _ hF ↦ (isOperadMap_relative_restriction hi hj).comp hF)
  refine ⟨θ, hθ, ?_⟩
  intro F F' f mapF'Act η b _ BOver Kb canB coneB coneO αbar' isLift
  have : InnerFibration q := SimplicialMap.IsCategoricalFibration.innerFibration hq.2
  have hqAct : qAct ≫ (actSub r).ι = (actSub sC).ι ≫ q :=
    Subcomplex.lift_ι _ _
  have hiAct : iAct ≫ (actSub sB).ι = (actSub sA).ι ≫ i :=
    Subcomplex.lift_ι _ _
  have hjAct : jAct ≫ (actSub r).ι = (actSub sB).ι ≫ j :=
    Subcomplex.lift_ι _ _
  have hF'Act : mapF'Act ≫ (actSub sC).ι = (actSub sB).ι ≫ map F'.1 :=
    Subcomplex.lift_ι _ _
  have hF'q : map F'.1 ≫ q = j := Over.w (overMappingSpaceVertexEquiv (Over.mk j) (Over.mk q) F'.1)
  have hApex : simplicialRightConePoint.app Kb ≫ αbar' =
      SSet.const (mapF'Act.app (op ⦋0⦌) b) := by
    have hB : simplicialRightConePoint.app BOver ≫ canB = SSet.const b :=
      (simplicialOvercategoryHomEquiv _ _ (𝟙 BOver)).property
    have h := (simplicialRightConePoint.naturality
      (pullback.snd iAct (simplicialOvercategoryProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _)))).symm
    change _ = 𝟙 (Δ[0] : SSet.{u}) ≫ simplicialRightConePoint.app BOver at h
    simp only [Category.id_comp] at h
    change simplicialRightConePoint.app Kb ≫
      (simplicialRightConeFunctor.map (pullback.snd _ _) ≫ canB) ≫ mapF'Act = _
    rw [← Category.assoc, reassoc_of% h, hB, SSet.const_comp]
  have hCone : αbar' ≫ qAct = coneO := by
    have hh : mapF'Act ≫ qAct = jAct := by
      apply (cancel_mono (actSub r).ι).1
      rw [Category.assoc, hqAct, ← Category.assoc, hF'Act, Category.assoc, hF'q, hjAct]
    change (coneB ≫ mapF'Act) ≫ qAct = coneB ≫ jAct
    rw [Category.assoc, hh]
  let d : Kb ⟶ A := pullback.fst _ _ ≫ (actSub sA).ι
  have hDiag : simplicialRightConeDiagram.app Kb ≫ coneB = pullback.fst _ _ ≫ iAct := by
    have hn := (simplicialRightConeDiagram.naturality
      (pullback.snd iAct (simplicialOvercategoryProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _)))).symm
    change _ = pullback.snd _ _ ≫ simplicialRightConeDiagram.app BOver at hn
    change simplicialRightConeDiagram.app Kb ≫ simplicialRightConeFunctor.map (pullback.snd _ _) ≫
      canB = _
    rw [reassoc_of% hn]
    have hpB : simplicialRightConeDiagram.app BOver ≫ canB =
        simplicialOvercategoryProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _) := rfl
    simp only [hpB]
    exact pullback.condition.symm
  have hD : simplicialRightConeDiagram.app Kb ≫ coneB ≫ (actSub sB).ι = d ≫ i := by
    rw [← Category.assoc, hDiag, Category.assoc, hiAct]
    exact (Category.assoc _ _ _).symm
  have hη : η ≫ q = fst A Δ[1] ≫ i ≫ j :=
    (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv q (i ≫ j) _
      (SSet.yonedaEquiv.symm f.edge ≫ AlgA.ι)).property
  have hη₁ : ι₁ ≫ η = i ≫ map F'.1 := freeAlgebraRestriction_terminal hθ F' f
  have h₁ : ι₁ ≫ (d ▷ (Δ[1] : SSet.{u})) ≫ η =
      simplicialRightConeDiagram.app Kb ≫ αbar' ≫ (actSub sC).ι := by
    have h : ι₁ ≫ (d ▷ (Δ[1] : SSet.{u})) = d ≫ ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
    rw [reassoc_of% h, hη₁]
    change d ≫ i ≫ map F'.1 =
      simplicialRightConeDiagram.app Kb ≫ (coneB ≫ mapF'Act) ≫ (actSub sC).ι
    rw [Category.assoc coneB, hF'Act, ← reassoc_of% hD]
  have hO : ((d ▷ (Δ[1] : SSet.{u})) ≫ η) ≫ q =
      fst Kb Δ[1] ≫ simplicialRightConeDiagram.app Kb ≫ αbar' ≫ qAct ≫ (actSub r).ι := by
    rw [Category.assoc, hη, CartesianMonoidalCategory.whiskerRight_fst_assoc]
    rw [← Category.assoc αbar', hCone]
    change _ = fst Kb Δ[1] ≫ simplicialRightConeDiagram.app Kb ≫
      (coneB ≫ jAct) ≫ (actSub r).ι
    rw [Category.assoc coneB, hjAct, ← reassoc_of% hD]
  obtain ⟨G, hG, hp, hterm, hbG⟩ := exists_activeConeLift q sC r hq.1.1 qAct hqAct
    ((d ▷ (Δ[1] : SSet.{u})) ≫ η) αbar' h₁ hO
  have hG' : isLift G :=
    ⟨hG, hp.trans hApex, hterm, by rw [← hCone]; exact hbG⟩
  refine ⟨⟨G, hG'⟩, ⟨?_, fun h ↦ ⟨G, hG', h G hG'⟩⟩⟩
  rintro ⟨G₀, hG₀, m, hm, hcolim⟩ G₁ hG₁
  have : InnerFibration qAct := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (isPullback_activeSubcomplex sC r q hq.1.1 qAct hqAct)
      (mem_innerFibrations q))
  have : (actSub sC : SSet.{u}).Quasicategory := quasicategory_activeSubcomplex sC
  have : (actSub r : SSet.{u}).Quasicategory := quasicategory_activeSubcomplex r
  have hSameDiag : simplicialRightConeDiagram.app _ ≫ G₁ =
      simplicialRightConeDiagram.app _ ≫ G₀ :=
    (cancel_mono (actSub sC).ι).1 (by
      simpa only [Category.assoc] using hG₁.1.trans hG₀.1.symm)
  let P : (actSub sC : SSet.{u}) _⦋0⦌ → Prop := fun x ↦
    sC.app (op ⦋0⦌) ((actSub sC).ι.app (op ⦋0⦌) x) = one
  have hWeak (L : simplicialRightCone Kb ⟶ (actSub sC : SSet.{u})) :
      isWeakOperadicColimit hq.1.1 L ↔ restrictedColimit P qAct L := by
    let k := simplicialRightConeDiagram.app Kb
    let v := targetProjection k L qAct
    change trivialKanFibrations (pullback.snd (simplicialUndercategoryRelativeComparison k L qAct)
      (fullSubcategory _ (fun b ↦ P (v.app (op ⦋0⦌) (HomotopyCategory.objEquiv b)))).ι) ↔ _
    rw [fullSubcategory_preimage_of_vertices]
    rfl
  refine ⟨m, hm, fun c ↦ ?_⟩
  let t := lift (𝟙 (actSub sC : SSet.{u})) (SSet.const c) ≫ m
  have hTransfer := restrictedColimit_iff_of_coneLifts P qAct G₀ G₁
    (hG₁.2.1.trans hG₀.2.1.symm) hSameDiag
    (hG₁.2.2.2.trans hG₀.2.2.2.symm) (hG₁.2.2.1.trans hG₀.2.2.1.symm) t
  exact (hWeak _).2 (hTransfer.mp ((hWeak _).1 (hcolim c)))

end HABook
