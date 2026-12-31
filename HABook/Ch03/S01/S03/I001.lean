module

public import HASpec.Ch03.S01.S03.I001
import HigherAlgebra.Operad.RelativeAlgebras
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter6.PresheafToposCotensors
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

open CategoryTheory HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst)
open HigherToposTheory
open HigherToposTheory.PresheafToposCotensors (curry_app_vertex)
open LeanFormalizations.Quasicategories (exists_cylinderLift_of_rightFibrations)
open scoped Simplicial

universe u

namespace HABook

/-- Precomposition by the operad map (i) on the relative algebra full subcomplexes. -/
private theorem exists_freeAlgebraRestriction {A B C O : SSet.{u}}
    {r : O ⟶ FinitePointed.nerve.{u}} {sA : A ⟶ FinitePointed.nerve.{u}}
    {sB : B ⟶ FinitePointed.nerve.{u}} {i : A ⟶ B} {j : B ⟶ O} {q : C ⟶ O}
    (hi : IsOperadMap sA sB i) (hj : IsOperadMap sB r j) :
    ∃ θ : (relativeAlgebraSubcomplex r j q : SSet.{u}) ⟶
        (relativeAlgebraSubcomplex r (i ≫ j) q : SSet.{u}),
      θ ≫ mapsOverInclusion (i ≫ j) q (IsOperadMap ((i ≫ j) ≫ r) (q ≫ r)) =
        mapsOverInclusion j q (IsOperadMap (j ≫ r) (q ≫ r)) ≫ (pre i).app C := by
  apply exists_mapsOverSubcomplex_precomp i rfl
  intro F _ hF
  have hIJ : IsOperadMap ((i ≫ j) ≫ r) (j ≫ r) i :=
    ⟨(Category.assoc _ _ _).symm, fun e he ↦ by
      rw [hj.1]
      apply hi.2 e
      rwa [(hi.comp hj).1] at he⟩
  exact hIJ.comp hF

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

end HABook
