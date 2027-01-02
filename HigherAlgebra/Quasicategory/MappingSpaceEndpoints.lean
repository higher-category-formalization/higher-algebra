module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import LeanFormalizations.Quasicategories.CylinderMappingFiber
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Mapping spaces between equivalent objects

Mapping spaces of an ∞-category are homotopy equivalent if their endpoints are equivalent
(`exists_hasSimplicialHomotopyInverse_cylinderMappingFiber_of_iso`). In an ∞-category of functors
this applies to functors that are homotopic
(`exists_hasSimplicialHomotopyInverse_cylinderMappingFiber_of_areHomotopic`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- The fiber of an isofibration over a vertex of a coherent isomorphism is equivalent to the base
change along the whole isomorphism. -/
private theorem exists_categoricalEquivalences_fiber {X S : SSet.{u}} [X.Quasicategory]
    [S.Quasicategory] {f : X ⟶ S} (hf : quasicategoryIsofibrations f) (γ : coherentIso.{u} ⟶ S)
    (x : coherentIso.{u} _⦋0⦌) {s : S _⦋0⦌} (hs : γ.app (op ⦋0⦌) x = s) :
    ∃ a : pullback f (SSet.const s : Δ[0] ⟶ S) ⟶ pullback f γ, categoricalEquivalences a := by
  have hx : (SSet.const x : Δ[0] ⟶ _) ≫ γ = SSet.const s := by rw [SSet.const_comp, hs]
  have h : categoricalEquivalences (SSet.const x : (Δ[0] : SSet.{u}) ⟶ coherentIso) := by
    have h := categoricalEquivalences.of_precomp _ (stdSimplex.isTerminalObj₀.from _)
      coherentIso.categoricalEquivalence_sourceInclusion.{u} (by
        rw [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _)]
        exact categoricalEquivalences.id_mem _)
    refine categoricalEquivalences.of_postcomp _ _ h ?_
    rw [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _)]
    exact categoricalEquivalences.id_mem _
  have : coherentIso.{u}.KanComplex := coherentIso_kanComplex
  refine ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.const x)
    (by rw [pullback.condition, Category.assoc, hx]), ?_⟩
  exact categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback f (SSet.const s : Δ[0] ⟶ S)).flip
    (IsPullback.of_hasPullback f γ).flip hf hf (by rw [Category.comp_id, hx])
    (by rw [Category.comp_id, Category.id_comp]) h (categoricalEquivalences.id_mem _)
    (categoricalEquivalences.id_mem _) (pullback.lift_snd _ _ _)
    (by rw [pullback.lift_fst, Category.comp_id])

/-- The mapping spaces between equivalent objects of an ∞-category are homotopy equivalent. -/
theorem exists_hasSimplicialHomotopyInverse_cylinderMappingFiber_of_iso {Z : SSet.{u}}
    [Z.Quasicategory] {x x' y y' : Z _⦋0⦌} (ex : HomotopyCategory.mk x ≅ HomotopyCategory.mk x')
    (ey : HomotopyCategory.mk y ≅ HomotopyCategory.mk y') :
    ∃ e : cylinderMappingFiber x y ⟶ cylinderMappingFiber x' y',
      HasSimplicialHomotopyInverse e := by
  obtain ⟨α, hx, hx'⟩ := exists_coherentIso_of_isomorphic_vertices ex
  obtain ⟨β, hy, hy'⟩ := exists_coherentIso_of_isomorphic_vertices ey
  have : ((ihom (Δ[1] : SSet.{u})).obj Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (Z ⊗ Z).Quasicategory := quasicategory_of_innerFibration (snd Z Z)
  have hf := quasicategoryIsofibrations_arrowEndpoints Z
  obtain ⟨(a : cylinderMappingFiber x y ⟶ _), ha⟩ :=
    exists_categoricalEquivalences_fiber hf (lift α β) coherentIso.x₀ (s := (x, y)) (Prod.ext hx hy)
  obtain ⟨(a' : cylinderMappingFiber x' y' ⟶ _), ha'⟩ :=
    exists_categoricalEquivalences_fiber hf (lift α β) coherentIso.x₁ (s := (x', y'))
      (Prod.ext hx' hy')
  have hK : (pullback (arrowEndpoints Z) (SSet.const (Y := Z ⊗ Z) (x, y))).KanComplex :=
    cylinderMappingFiber_kanComplex x y
  have : (cylinderMappingFiber x y).KanComplex := hK
  have : (cylinderMappingFiber x' y').KanComplex := cylinderMappingFiber_kanComplex x' y'
  have : InnerFibration (pullback.snd (arrowEndpoints Z) (lift α β)) :=
    have := innerFibration_arrowEndpoints Z
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (mem_innerFibrations (arrowEndpoints Z)))
  have : coherentIso.{u}.KanComplex := coherentIso_kanComplex
  have : (pullback (arrowEndpoints Z) (lift α β)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (arrowEndpoints Z) (lift α β))
  have : (pullback (arrowEndpoints Z) (lift α β)).KanComplex :=
    (kanComplex_iff_of_categoricalEquivalences ha).1 hK
  obtain ⟨b, hb, hb'⟩ :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan a').1 ha'
  exact ⟨a ≫ b, (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (categoricalEquivalences.comp_mem _ _ ha
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan b).2 ⟨a', hb', hb⟩))⟩

/-- The mapping spaces between homotopic functors are homotopy equivalent. -/
theorem exists_hasSimplicialHomotopyInverse_cylinderMappingFiber_of_areHomotopic {P Q : SSet.{u}}
    [Q.Quasicategory] {f f' g g' : P ⟶ Q} (hf : AreHomotopic f f') (hg : AreHomotopic g g') :
    ∃ e : cylinderMappingFiber (functionSpaceVertexEquiv P Q f) (functionSpaceVertexEquiv P Q g) ⟶
        cylinderMappingFiber (functionSpaceVertexEquiv P Q f') (functionSpaceVertexEquiv P Q g'),
      HasSimplicialHomotopyInverse e := by
  have := functorSimplicialSet_quasicategory P Q
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hf hg
  exact exists_hasSimplicialHomotopyInverse_cylinderMappingFiber_of_iso hf.some hg.some

end HigherAlgebra.Quasicategory
