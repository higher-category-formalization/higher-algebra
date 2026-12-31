module

public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherAlgebra.Quasicategory.CocartesianHomotopies
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MappingSpaceComponents
-- For the private lemmas `ι_comp_curry`, `eq_ι_app`, `prop_app` and `isIso_homMk_of_edge_eq` on
-- cylinders of maps over a base.
import all HigherAlgebra.Quasicategory.MapsOverColocalization

/-!
# Comparison of pointwise coCartesian lifts

Let `p : X ⟶ S` be a coCartesian fibration. Two natural transformations with the same source, the
same image in `S` and coCartesian components have equivalent targets: one factors through the other
by a natural transformation over the identity, and its components are coCartesian edges over
degenerate edges, hence invertible. We state this for families of maps over a base
(`areHomotopic_of_cocartesian_lifts`).
-/

open CategoryTheory HigherToposTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {P T X S : SSet.{u}}

/-- An endpoint of a homotopy between families of maps, as a homotopy of maps with values in the
simplicial set of maps. -/
private theorem ι_comp_curry_associator (j : Fin 2) (V : (P ⊗ T) ⊗ Δ[1] ⟶ X) :
    lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ curry ((α_ P T Δ[1]).inv ≫ V) =
      curry (lift (𝟙 (P ⊗ T)) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ V) := by
  have h := ι_comp_curry j (curry (𝟙 (P ⊗ T))) V
  rwa [uncurry_curry, id_whiskerRight, Category.id_comp, ← curry_natural_right,
    Category.id_comp] at h

/-- The component at `t` of a homotopy between families of maps has at `v` the component at
`(v, t)` as its value. -/
private theorem lift_curry_associator_evalAtVertex (V : (P ⊗ T) ⊗ Δ[1] ⟶ X) (v : P _⦋0⦌)
    (t : T _⦋0⦌) :
    lift (SSet.const t) (𝟙 _) ≫ curry ((α_ P T Δ[1]).inv ≫ V) ≫ evalAtVertex v X =
      lift (SSet.const ((v, t) : (P ⊗ T) _⦋0⦌)) (𝟙 _) ≫ V := by
  rw [← Category.assoc, comp_evalAtVertex, uncurry_natural_left, uncurry_curry]
  rfl

/-- Two natural transformations with the same source, the same image in the base and coCartesian
components differ by a natural transformation over the identity with invertible components. -/
private theorem exists_homotopy_isIso_homMk [X.Quasicategory] [S.Quasicategory] {p : X ⟶ S}
    (hp : IsCocartesianFibration p) {b F G : T ⟶ X} (H : SSet.Homotopy b F)
    (K : SSet.Homotopy b G) (w : H.h ≫ p = K.h ≫ p)
    (hH : ∀ x : T _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H.h))
    (hK : ∀ x : T _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ K.h)) :
    ∃ C : SSet.Homotopy F G, C.h ≫ p = fst _ _ ≫ G ≫ p ∧ ∀ x, IsIso (homMk (homEdge C x)) := by
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have hH' x := (congrArg (IsCocartesianEdge p) (homEdge_yoneda H x)).mpr (hH x)
  have hK' x := (congrArg (IsCocartesianEdge p) (homEdge_yoneda K x)).mpr (hK x)
  obtain ⟨C, hC, hC'⟩ := exists_homotopy_over_of_isCocartesianEdge hp K H w.symm hH'
  refine ⟨C, hC, fun x ↦ (isIso_homMk_iff_nonempty_invStruct _).2 ?_⟩
  obtain ⟨τ⟩ := nonempty_compStruct_iff.2 (hC' x)
  exact nonempty_invStruct_of_isCocartesianEdge (p := p) _
    ((isCocartesianEdge_iff_of_compStruct τ (hH' x)).2 (hK' x))
    ⟨(Edge.InvStruct.invStructId _).ofEq (app_homEdge_edge_of_comp_eq C hC x).symm⟩

/-- Parallel pointwise coCartesian lifts of a common base cylinder have homotopic targets over
    the base. The predicate on maps need only hold on the two endpoint families. -/
public theorem areHomotopic_of_cocartesian_lifts
    {P X S T : SSet.{u}} [X.Quasicategory] [S.Quasicategory]
    {a : P ⟶ S} {p : X ⟶ S} (hp : IsCocartesianFibration p) {Q : (P ⟶ X) → Prop}
    {f g : T ⟶ (mapsOverSubcomplex a p Q : SSet.{u})}
    {b : P ⊗ T ⟶ X}
    (H : SSet.Homotopy b (uncurry (f ≫ mapsOverInclusion a p Q)))
    (K : SSet.Homotopy b (uncurry (g ≫ mapsOverInclusion a p Q)))
    (w : H.h ≫ p = K.h ≫ p)
    (hH : ∀ x : (P ⊗ T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H.h))
    (hK : ∀ x : (P ⊗ T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ K.h)) :
    AreHomotopic f g := by
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have := quasicategory_mapsOverSubcomplex a p Q
  obtain ⟨C, hC, hC'⟩ := exists_homotopy_isIso_homMk hp H K w hH hK
  let E := curry ((α_ P T Δ[1]).inv ≫ C.h)
  have h₀ : ι₀ ≫ E = f ≫ mapsOverInclusion a p Q :=
    (ι_comp_curry_associator 0 C.h).trans ((congrArg curry C.h₀).trans (curry_uncurry _))
  have h₁ : ι₁ ≫ E = g ≫ mapsOverInclusion a p Q :=
    (ι_comp_curry_associator 1 C.h).trans ((congrArg curry C.h₁).trans (curry_uncurry _))
  have hG := ((exists_comp_mapsOverInclusion_iff (a := a) (p := p) (Q := Q) _).1
    ⟨g, (curry_uncurry _).symm⟩).1
  obtain ⟨L, hL⟩ := exists_comp_mapsOverInclusion (Q := Q) E
    ((curry_comp_ihom_map_eq_iff (a := a) _).2 (by rw [Category.assoc, hC, hG]; simp)) fun t ↦
      (eq_ι_app t).elim (prop_app h₀) (prop_app h₁)
  refine SliceClassification.areHomotopic_of_homotopy (homotopyOfCylinder L
    (by rw [← cancel_mono (mapsOverInclusion a p Q), Category.assoc, hL, h₀])
    (by rw [← cancel_mono (mapsOverInclusion a p Q), Category.assoc, hL, h₁])) fun t ↦
      isIso_homMk_mapsOverSubcomplex _ fun v ↦ isIso_homMk_of_edge_eq ?_ (hC' (v, t))
  refine SSet.yonedaEquiv.symm.injective ((homEdge_yoneda C (v, t)).trans ?_)
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda, Category.assoc]
  change _ = _ ≫ L ≫ mapsOverInclusion a p Q ≫ evalAtVertex v X
  rw [← Category.assoc L, hL]
  exact (lift_curry_associator_evalAtVertex C.h v t).symm

end HigherAlgebra.Quasicategory
