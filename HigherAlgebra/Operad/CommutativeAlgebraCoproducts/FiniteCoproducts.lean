module

public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Operad.InfinityOperad
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.Operad.CommutativeAlgebraCoproducts.MappingSpaceComparison
import HigherAlgebra.Quasicategory.DiscreteColimitCones
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.OppositeMappingSpaceReversal
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.MappingSpacesKan

/-!
# Finite coproducts of commutative algebras

For a symmetric monoidal ∞-category `p : C ⟶ N(Fin∗)`, every finite discrete diagram in the
∞-category `CAlg(C)` of commutative algebras extends to a colimit diagram
(`exists_finiteCoproduct_commutativeAlgebras`).

Given `S : D.CoproductSetup n a` for a finite family `a : ULift (Fin n) → E₀`, we compare
precomposition with the cocone legs against the coCartesian edge `S.h : S.Y ⟶ j₁ S.P` in the
geometric homotopy category of Kan complexes, deduce that opposite postcomposition with the legs
is a homotopy equivalence on mapping spaces, and apply the discrete-colimit mapping-space
criterion in `E` and hence in `CAlg(C)`.
-/

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.FinitePointed HigherAlgebra.Operad
open HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianFibration IsColimitDiagram homotopyEnrichmentEdge
  homotopyHomMap homotopyHomPrecompose nerveVertex opEdge rightMappingSpaceHomotopyIso
  rightMappingSpaceHomotopyIso_naturality simplicialRightCone simplicialRightConeDiagram
  toSimplicialGeometricHomotopyCategory)
open HigherToposTheory.SimplicialMap (homotopyEnrichmentVertex)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  hasSimplicialHomotopyInverse_of_iso_square hasSimplicialHomotopyInverse_piMap kanComplex_pi
  rightMappingSpace rightMappingSpaceMap rightMappingSpacePostcompose rightMappingSpace_kanComplex)
open HigherAlgebra.Quasicategory.OppositeMappingSpaceReversal (exists_reversal reversalIso
  reversal_postcompose)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CommutativeAlgebraCoproducts

namespace CommutativeAlgebraOperad

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "V" => homotopyEnrichmentVertex

private theorem map_piLift_π {J : Type u} {A : SSet.{u}} {B : J → SSet.{u}}
    (f : ∀ j, A ⟶ B j) (j : J) :
    (Q).map (Pi.lift f) ≫ (Q).map (Pi.π B j) = (Q).map (f j) := by
  rw [← Functor.map_comp, Limits.Pi.lift_comp_π]

private theorem map_piMap_π {J : Type u} {A B : J → SSet.{u}}
    (f : ∀ j, A j ⟶ B j) (j : J) :
    (Q).map (Limits.Pi.map f) ≫ (Q).map (Pi.π B j) = (Q).map (Pi.π A j) ≫ (Q).map (f j) := by
  rw [← Functor.map_comp, Limits.Pi.map_π, Functor.map_comp]

variable {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}} (D : CommutativeAlgebraOperad p)

/-- The Segal product postcomposition map out of `M(S.Y, L(x, ⟨n⟩); 𝟙 ⟨n⟩)` is an isomorphism in
the geometric homotopy category. -/
private theorem isIso_segalPostcompose_from_coherent [C.Quasicategory]
    (hp : IsInfinityOperad p) {n : ℕ}
    {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌} (S : D.CoproductSetup n a) (x : D.fiber _⦋0⦌) :
    let N := FinitePointed.obj.{u} n
    IsIso ((Q).map (Pi.lift fun i : ULift.{u} (Fin n) ↦
      mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 N) S.Y
        (D.coherentEdgeToFiber x (ρ N i)) (D.coherentEdgeToFiber_over x (ρ N i))
        (Category.id_comp (ρ N i)))) := by
  let N := FinitePointed.obj.{u} n
  let jx := D.fiberι.app (op ⦋0⦌) x
  let LxN := D.coherentVertex x N
  let θY_raw : (mappingSpaceOver D.proj S.Y LxN (𝟙 N) : SSet.{u}) ⟶
      ∏ᶜ fun i ↦ (mappingSpaceOver D.proj S.Y jx (𝟙 N ≫ ρ N i) : SSet.{u}) :=
    Pi.lift fun i ↦ mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 N) S.Y
      (D.coherentEdgeToFiber x (ρ N i)) (D.coherentEdgeToFiber_over x (ρ N i)) rfl
  let θY : (mappingSpaceOver D.proj S.Y LxN (𝟙 N) : SSet.{u}) ⟶
      ∏ᶜ fun i ↦ (mappingSpaceOver D.proj S.Y jx (ρ N i) : SSet.{u}) :=
    Pi.lift fun i ↦ mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 N) S.Y
      (D.coherentEdgeToFiber x (ρ N i)) (D.coherentEdgeToFiber_over x (ρ N i))
      (Category.id_comp (ρ N i))
  have hθY_eq : θY = θY_raw ≫ Limits.Pi.map fun i ↦
      (mappingSpaceOverEqToIso D.proj S.Y jx (Category.id_comp (ρ N i))).hom := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    rw [← cancel_mono (mappingSpaceOver D.proj S.Y jx (ρ N i)).ι]
    simp only [θY, θY_raw, Category.assoc, Limits.Pi.map_π_assoc, mappingSpaceOverEqToIso_hom_ι,
      Limits.Pi.lift_comp_π_assoc, mappingSpaceOverPostcompose_ι]
  have hθY_raw_inv : HasSimplicialHomotopyInverse θY_raw :=
    (isMappingSpaceProduct_iff (fun i ↦ D.coherentEdgeToFiber_over x (ρ N i))).1
      (D.isInfinityOperad.2.1 N N (𝟙 N) S.Y LxN S.Y_proj (D.coherentVertex_proj x N) (fun _ ↦ jx)
        (fun i ↦ D.coherentEdgeToFiber x (ρ N i))
        fun i ↦ D.coherentEdgeToFiber_isCocartesianLift hp x (ρ N i) (isInert_ρ N i))
  change IsIso ((Q).map θY)
  rw [hθY_eq, Functor.map_comp]
  have : (∏ᶜ fun i ↦ (mappingSpaceOver D.proj S.Y jx (𝟙 N ≫ ρ N i) : SSet.{u})).KanComplex :=
    kanComplex_pi _ fun _ ↦ inferInstance
  have : IsIso ((Q).map θY_raw) :=
    (isIso_toSimplicialGeometricHomotopyCategory_map_iff _).2 hθY_raw_inv
  have : IsIso (Limits.Pi.map fun i ↦
      (mappingSpaceOverEqToIso D.proj S.Y jx (Category.id_comp (ρ N i))).hom) :=
    Limits.Pi.map_isIso _
  infer_instance

/-- Exchange square comparing postcomposition by `allToOne ⟨n⟩` followed by `Pi.lift uMMap` with
the Segal product postcomposition followed by `Pi.map uρMap`. -/
private theorem postcompose_allToOne_comp_lift_eq_segal_comp_map [C.Quasicategory]
    (hp : IsInfinityOperad p) (hp' : IsCocartesianFibration p) {n : ℕ}
    {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌} (S : D.CoproductSetup n a) (x : D.fiber _⦋0⦌)
    (uMMap : ∀ i : ULift.{u} (Fin n),
      (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x)
        (allToOne (FinitePointed.obj n)) : SSet.{u}) ⟶
      (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}))
    (huMMap : ∀ i,
      (Q).map (uMMap i) ≫
        (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
          (𝟙 (FinitePointed.obj 1))).ι ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) (a i))
          (D.fiberι.app (op ⦋0⦌) x)).hom =
      (Q).map (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x)
        (allToOne (FinitePointed.obj n))).ι ≫
        (rightMappingSpaceHomotopyIso S.Y (D.fiberι.app (op ⦋0⦌) x)).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (S.uTilde i))
          (V D.total (D.fiberι.app (op ⦋0⦌) x)))
    (uρMap : ∀ i : ULift.{u} (Fin n),
      (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x)
        (ρ (FinitePointed.obj n) i) : SSet.{u}) ⟶
      (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}))
    (huρMap : ∀ i,
      (Q).map (uρMap i) ≫
        (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
          (𝟙 (FinitePointed.obj 1))).ι ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) (a i))
          (D.fiberι.app (op ⦋0⦌) x)).hom =
      (Q).map (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x)
        (ρ (FinitePointed.obj n) i)).ι ≫
        (rightMappingSpaceHomotopyIso S.Y (D.fiberι.app (op ⦋0⦌) x)).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (S.uTilde i))
          (V D.total (D.fiberι.app (op ⦋0⦌) x))) :
    let N := FinitePointed.obj.{u} n
    let m := allToOne N
    (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 N) S.Y
      (D.coherentEdgeToFiber x m) (D.coherentEdgeToFiber_over x m) (Category.id_comp m)) ≫
      (Q).map (Pi.lift uMMap) =
    (Q).map (Pi.lift fun i : ULift.{u} (Fin n) ↦
      mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 N) S.Y
        (D.coherentEdgeToFiber x (ρ N i)) (D.coherentEdgeToFiber_over x (ρ N i))
        (Category.id_comp (ρ N i))) ≫
      (Q).map (Limits.Pi.map uρMap) := by
  let N := FinitePointed.obj.{u} n
  let m := allToOne N
  let LxN := D.coherentVertex x N
  choose uIdMap huIdMap using fun i ↦ exists_ordinary_comparison_eq (S.uTilde_over i) (𝟙 N)
    (Category.comp_id (inclusion N i)) (z := LxN)
  apply toSimplicialGeometricHomotopyCategory_eq_of_pi_comp
  intro i
  rw [Category.assoc, map_piLift_π uMMap i, Category.assoc, map_piMap_π uρMap i, ← Category.assoc,
    map_piLift_π _ i]
  have hm_ex := D.postcompose_precompose_exchange
    (D.coherentEdgeToFiber_over x m) (Category.id_comp m)
    (inclusion_comp_allToOne N i) (uMMap i) (huMMap i) (uIdMap i) (huIdMap i)
  have hρ_ex := D.postcompose_precompose_exchange
    (D.coherentEdgeToFiber_over x (ρ N i))
    (Category.id_comp (ρ N i)) (inclusion_comp_ρ_self N i) (uρMap i) (huρMap i)
    (uIdMap i) (huIdMap i)
  have hmid := D.postcompose_allToOne_eq_ρ hp hp' n (a i) x i
  exact hm_ex.trans ((congrArg ((Q).map (uIdMap i) ≫ ·) hmid).trans hρ_ex.symm)

/-- Precomposing by `S.q` and then by `S.uTilde` equals precomposing by the coproduct legs
`S.leg` in the geometric homotopy category. -/
private theorem precompose_q_comp_uTilde_eq_leg {n : ℕ}
    {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌} (S : D.CoproductSetup n a) (x : D.fiber _⦋0⦌)
    (qMap : (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}) ⟶
      (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x)
        (allToOne (FinitePointed.obj n)) : SSet.{u}))
    (hqMap : (Q).map qMap ≫
        (Q).map (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x)
          (allToOne (FinitePointed.obj n))).ι ≫
        (rightMappingSpaceHomotopyIso S.Y (D.fiberι.app (op ⦋0⦌) x)).hom =
      (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1))).ι ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) S.P)
          (D.fiberι.app (op ⦋0⦌) x)).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge S.q)
          (V D.total (D.fiberι.app (op ⦋0⦌) x)))
    (uMMap : ∀ i : ULift.{u} (Fin n),
      (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x)
        (allToOne (FinitePointed.obj n)) : SSet.{u}) ⟶
      (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}))
    (huMMap : ∀ i,
      (Q).map (uMMap i) ≫
        (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
          (𝟙 (FinitePointed.obj 1))).ι ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) (a i))
          (D.fiberι.app (op ⦋0⦌) x)).hom =
      (Q).map (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x)
        (allToOne (FinitePointed.obj n))).ι ≫
        (rightMappingSpaceHomotopyIso S.Y (D.fiberι.app (op ⦋0⦌) x)).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (S.uTilde i))
          (V D.total (D.fiberι.app (op ⦋0⦌) x)))
    (legMap : ∀ i : ULift.{u} (Fin n),
      (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}) ⟶
      (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}))
    (hlegMap : ∀ i : ULift.{u} (Fin n),
      (Q).map (legMap i) ≫
        (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
          (𝟙 (FinitePointed.obj 1))).ι ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) (a i))
          (D.fiberι.app (op ⦋0⦌) x)).hom =
      (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1))).ι ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) S.P)
          (D.fiberι.app (op ⦋0⦌) x)).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (S.leg i))
          (V D.total (D.fiberι.app (op ⦋0⦌) x))) :
    (Q).map qMap ≫ (Q).map (Pi.lift uMMap) = (Q).map (Pi.lift legMap) := by
  apply toSimplicialGeometricHomotopyCategory_eq_of_pi_comp
  intro i
  apply cancel_mono_mappingSpaceOver_ι
  have hL : ((Q).map qMap ≫ (Q).map (Pi.lift uMMap)) ≫ (Q).map (Pi.π _ i) =
      (Q).map qMap ≫ (Q).map (uMMap i) := by
    rw [Category.assoc, map_piLift_π uMMap i]
  have hR : (Q).map (Pi.lift legMap) ≫ (Q).map (Pi.π _ i) = (Q).map (legMap i) :=
    map_piLift_π legMap i
  rw [hL, hR, D.precompose_comp_over hqMap (huMMap i),
    homotopyHomPrecompose_comp (S.leg_comp i).some (D.fiberι.app (op ⦋0⦌) x), hlegMap i]

/-- Precomposing by `S.r` and then by `S.uTilde` is the identity in the geometric homotopy
category. -/
private theorem precompose_r_comp_uTilde_eq_id {n : ℕ}
    {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌} (S : D.CoproductSetup n a) (x : D.fiber _⦋0⦌)
    (rMap : ∀ i : ULift.{u} (Fin n),
      (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}) ⟶
      (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x)
        (ρ (FinitePointed.obj n) i) : SSet.{u}))
    (hrMap : ∀ i,
      (Q).map (rMap i) ≫
        (Q).map (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x)
          (ρ (FinitePointed.obj n) i)).ι ≫
        (rightMappingSpaceHomotopyIso S.Y (D.fiberι.app (op ⦋0⦌) x)).hom =
      (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1))).ι ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) (a i))
          (D.fiberι.app (op ⦋0⦌) x)).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (S.r i))
          (V D.total (D.fiberι.app (op ⦋0⦌) x)))
    (uρMap : ∀ i : ULift.{u} (Fin n),
      (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x)
        (ρ (FinitePointed.obj n) i) : SSet.{u}) ⟶
      (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}))
    (huρMap : ∀ i,
      (Q).map (uρMap i) ≫
        (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
          (𝟙 (FinitePointed.obj 1))).ι ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) (a i))
          (D.fiberι.app (op ⦋0⦌) x)).hom =
      (Q).map (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x)
        (ρ (FinitePointed.obj n) i)).ι ≫
        (rightMappingSpaceHomotopyIso S.Y (D.fiberι.app (op ⦋0⦌) x)).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (S.uTilde i))
          (V D.total (D.fiberι.app (op ⦋0⦌) x))) :
    (Q).map (Limits.Pi.map rMap) ≫ (Q).map (Limits.Pi.map uρMap) = 𝟙 _ := by
  let F5 : ULift.{u} (Fin n) → SSet.{u} :=
    fun k ↦ (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a k))
      (D.fiberι.app (op ⦋0⦌) x) (𝟙 (FinitePointed.obj 1)) : SSet.{u})
  have : (∏ᶜ F5).KanComplex := kanComplex_pi F5 fun _ ↦ inferInstance
  apply toSimplicialGeometricHomotopyCategory_eq_of_pi_comp
  intro i
  apply cancel_mono_mappingSpaceOver_ι
  have hL : ((Q).map (Limits.Pi.map rMap) ≫ (Q).map (Limits.Pi.map uρMap)) ≫ (Q).map (Pi.π F5 i) =
      (Q).map (Pi.π F5 i) ≫ ((Q).map (rMap i) ≫ (Q).map (uρMap i)) := by
    rw [Category.assoc, map_piMap_π uρMap i, ← Category.assoc, map_piMap_π rMap i, Category.assoc]
  rw [hL, Category.id_comp, Category.assoc, D.precompose_comp_over (hrMap i) (huρMap i),
    homotopyHomPrecompose_comp (S.uTilde_r_self i).some (D.fiberι.app (op ⦋0⦌) x),
    homotopyHomPrecompose_id (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x),
    Category.comp_id]

/-- Purely categorical two-composite criterion: if `q`, `h`, `r`, `Θ` are isomorphisms and satisfy
the five compatibility relations below, then `Φ` is an isomorphism. -/
private theorem isIso_of_two_composite_diagram {𝒞 : Type*} [Category 𝒞]
    {F₁ F₂ F₃ F₄ F₅ : 𝒞} {q : F₁ ⟶ F₂} {h : F₁ ⟶ F₂} {r : F₅ ⟶ F₄}
    {Um : F₂ ⟶ F₅} {Uρ : F₄ ⟶ F₅} {Φ : F₁ ⟶ F₅} {Ψ : F₃ ⟶ F₂} {Θ : F₃ ⟶ F₄} {γ : F₁ ⟶ F₃}
    [IsIso q] [IsIso h] [IsIso r] [IsIso Θ]
    (hγΨ : γ ≫ Ψ = h) (hγΘ : γ ≫ Θ = Φ ≫ r) (hqUm : q ≫ Um = Φ) (hrUρ : r ≫ Uρ = 𝟙 F₅)
    (hΨΘ : Ψ ≫ Um = Θ ≫ Uρ) : IsIso Φ := by
  have hUρ_iso : IsIso Uρ := by
    rw [show Uρ = inv r from (cancel_epi r).1 (by rw [hrUρ, IsIso.hom_inv_id])]
    infer_instance
  let W := Θ ≫ Uρ
  let V' := Ψ ≫ inv q
  have hW_iso : IsIso W := inferInstance
  have hγV'_iso : IsIso (γ ≫ V') := by
    rw [show γ ≫ V' = h ≫ inv q by dsimp only [V']; rw [← Category.assoc, hγΨ]]
    infer_instance
  have hγW : γ ≫ W = Φ := by
    dsimp only [W]; rw [← Category.assoc, hγΘ, Category.assoc, hrUρ, Category.comp_id]
  have hV'γ : V' ≫ γ = 𝟙 _ := (cancel_mono W).1 (by
    rw [Category.id_comp, Category.assoc, hγW, ← hqUm]
    dsimp only [V', W]; rw [Category.assoc, IsIso.inv_hom_id_assoc, hΨΘ])
  have hγV' : γ ≫ V' = 𝟙 _ := (cancel_epi (γ ≫ V')).1 (by
    rw [Category.assoc, ← Category.assoc V', hV'γ, Category.id_comp, Category.comp_id])
  have : IsIso γ := ⟨⟨V', hγV', hV'γ⟩⟩
  rw [← hγW]
  infer_instance

/-- Comparing `γ` followed by the Segal product postcomposition with leg precomposition followed
by `Pi.map rMap` in the geometric homotopy category. -/
private theorem gamma_comp_segalPostcompose_eq_leg_comp_r {n : ℕ}
    {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌} (S : D.CoproductSetup n a) (x : D.fiber _⦋0⦌)
    {γ : (Q).obj (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}) ⟶
      (Q).obj (mappingSpaceOver D.proj S.Y (D.coherentVertex x (FinitePointed.obj n))
        (𝟙 (FinitePointed.obj n)) : SSet.{u})}
    (hCylPost : ∀ g : FinitePointed.obj.{u} n ⟶ FinitePointed.obj 1,
      γ ≫ (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 (FinitePointed.obj n)) S.Y
        (D.coherentEdgeToFiber x g) (D.coherentEdgeToFiber_over x g) (Category.id_comp g)) ≫
      (Q).map (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x) g).ι ≫
      (rightMappingSpaceHomotopyIso S.Y (D.fiberι.app (op ⦋0⦌) x)).hom =
      (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1))).ι ≫
      (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) S.P) (D.fiberι.app (op ⦋0⦌) x)).hom ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge (D.coherentEdgeToFiber S.P g))
        (V D.total (D.fiberι.app (op ⦋0⦌) x)) ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge S.alpha)
        (V D.total (D.fiberι.app (op ⦋0⦌) x)))
    (legMap : ∀ i : ULift.{u} (Fin n),
      (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}) ⟶
      (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}))
    (hlegMap : ∀ i : ULift.{u} (Fin n),
      (Q).map (legMap i) ≫
        (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
          (𝟙 (FinitePointed.obj 1))).ι ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) (a i))
          (D.fiberι.app (op ⦋0⦌) x)).hom =
      (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1))).ι ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) S.P)
          (D.fiberι.app (op ⦋0⦌) x)).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (S.leg i))
          (V D.total (D.fiberι.app (op ⦋0⦌) x)))
    (rMap : ∀ i : ULift.{u} (Fin n),
      (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}) ⟶
      (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x)
        (ρ (FinitePointed.obj n) i) : SSet.{u}))
    (hrMap : ∀ i,
      (Q).map (rMap i) ≫
        (Q).map (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x)
          (ρ (FinitePointed.obj n) i)).ι ≫
        (rightMappingSpaceHomotopyIso S.Y (D.fiberι.app (op ⦋0⦌) x)).hom =
      (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1))).ι ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) (a i))
          (D.fiberι.app (op ⦋0⦌) x)).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (S.r i))
          (V D.total (D.fiberι.app (op ⦋0⦌) x))) :
    let N := FinitePointed.obj.{u} n
    γ ≫ (Q).map (Pi.lift fun i : ULift.{u} (Fin n) ↦
      mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 N) S.Y
        (D.coherentEdgeToFiber x (ρ N i)) (D.coherentEdgeToFiber_over x (ρ N i))
        (Category.id_comp (ρ N i))) =
    (Q).map (Pi.lift legMap) ≫ (Q).map (Limits.Pi.map rMap) := by
  let N := FinitePointed.obj.{u} n
  apply toSimplicialGeometricHomotopyCategory_eq_of_pi_comp
  intro i
  apply cancel_mono_mappingSpaceOver_ι
  have hL : (γ ≫ (Q).map (Pi.lift fun i : ULift.{u} (Fin n) ↦
      mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 N) S.Y
        (D.coherentEdgeToFiber x (ρ N i)) (D.coherentEdgeToFiber_over x (ρ N i))
        (Category.id_comp (ρ N i)))) ≫ (Q).map (Pi.π _ i) =
      γ ≫ (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 N) S.Y
        (D.coherentEdgeToFiber x (ρ N i)) (D.coherentEdgeToFiber_over x (ρ N i))
        (Category.id_comp (ρ N i))) := by
    rw [Category.assoc, map_piLift_π _ i]
  rw [hL, Category.assoc]
  refine (hCylPost (ρ N i)).trans ?_
  obtain ⟨w, ⟨τ₁⟩⟩ := exists_compStruct S.alpha (D.coherentEdgeToFiber S.P (ρ N i))
  have hτ₂ : Nonempty (Edge.CompStruct (S.r i) (S.leg i) w) :=
    nonempty_compStruct_iff.2 ((S.alpha_ρ i).symm.trans (HomotopyCategory.homMk_comp_homMk τ₁))
  rw [homotopyHomPrecompose_comp τ₁ (D.fiberι.app (op ⦋0⦌) x),
    ← homotopyHomPrecompose_comp hτ₂.some (D.fiberι.app (op ⦋0⦌) x)]
  have hR : ((Q).map (Pi.lift legMap) ≫ (Q).map (Limits.Pi.map rMap)) ≫ (Q).map (Pi.π _ i) =
      (Q).map (legMap i) ≫ (Q).map (rMap i) := by
    rw [Category.assoc, map_piMap_π rMap i, ← Category.assoc, map_piLift_π legMap i]
  rw [hR]
  exact (D.precompose_comp_over (hlegMap i) (hrMap i)).symm

/-- Two-composite comparison on the identity-morphism summands in `D.total`: precomposition with
the cocone legs `S.leg i : j₁ (a i) ⟶ j₁ S.P` induces an isomorphism in the geometric homotopy
category. -/
private theorem isIso_precompose_legMap [C.Quasicategory]
    (hp : IsInfinityOperad p) (hp' : IsCocartesianFibration p) {n : ℕ}
    {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌} (S : D.CoproductSetup n a) (x : D.fiber _⦋0⦌)
    (legMap : ∀ i : ULift.{u} (Fin n),
      (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}) ⟶
      (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}))
    (hlegMap : ∀ i : ULift.{u} (Fin n),
      (Q).map (legMap i) ≫
        (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a i)) (D.fiberι.app (op ⦋0⦌) x)
          (𝟙 (FinitePointed.obj 1))).ι ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) (a i))
          (D.fiberι.app (op ⦋0⦌) x)).hom =
      (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1))).ι ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) S.P)
          (D.fiberι.app (op ⦋0⦌) x)).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (S.leg i))
          (V D.total (D.fiberι.app (op ⦋0⦌) x))) :
    IsIso ((Q).map (Pi.lift legMap)) := by
  let : D.fiber.Quasicategory := D.fiber_quasicategory
  let N := FinitePointed.obj.{u} n
  let m := allToOne N
  have hjx := D.fiberι_proj x
  have : (∏ᶜ fun k ↦ (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x)
      (ρ N k) : SSet.{u})).KanComplex := kanComplex_pi _ fun _ ↦ inferInstance
  have : (∏ᶜ fun k ↦ (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) (a k))
      (D.fiberι.app (op ⦋0⦌) x) (𝟙 (FinitePointed.obj 1)) : SSet.{u})).KanComplex :=
    kanComplex_pi _ fun _ ↦ inferInstance
  obtain ⟨qMap, hqMap, hqInv⟩ := exists_cocartesianPrecomposition_eq S.q_cocart
    (𝟙 (FinitePointed.obj 1)) (Category.comp_id m) hjx
  obtain ⟨hMap, hhMap, hhInv⟩ := exists_cocartesianPrecomposition_eq S.h_cocart
    (𝟙 (FinitePointed.obj 1)) (Category.comp_id m) hjx
  choose rMap hrMap hrInv using fun i ↦ exists_cocartesianPrecomposition_eq (S.r_cocart i)
    (𝟙 (FinitePointed.obj 1)) (Category.comp_id (ρ N i)) hjx
  choose uMMap huMMap using fun i ↦ exists_ordinary_comparison_eq (S.uTilde_over i) m
    (inclusion_comp_allToOne N i) (z := D.fiberι.app (op ⦋0⦌) x)
  choose uρMap huρMap using fun i ↦ exists_ordinary_comparison_eq (S.uTilde_over i) (ρ N i)
    (inclusion_comp_ρ_self N i) (z := D.fiberι.app (op ⦋0⦌) x)
  obtain ⟨alphaMap, halphaMap⟩ := exists_ordinary_comparison_eq S.alpha_over (𝟙 N)
    (Category.comp_id (𝟙 N)) (z := D.coherentVertex x N)
  let ψ₃₂ := mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 N) S.Y
    (D.coherentEdgeToFiber x m) (D.coherentEdgeToFiber_over x m) (Category.id_comp m)
  let θY := Pi.lift fun i : ULift.{u} (Fin n) ↦
    mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 N) S.Y
      (D.coherentEdgeToFiber x (ρ N i)) (D.coherentEdgeToFiber_over x (ρ N i))
      (Category.id_comp (ρ N i))
  have hθY_iso : IsIso ((Q).map θY) := D.isIso_segalPostcompose_from_coherent hp S x
  have hLN_app (u : D.fiber _⦋0⦌) :
      (lift (𝟙 D.fiber) (SSet.const (nerveVertex N)) ≫ D.coherent).app (op ⦋0⦌) u =
        D.coherentVertex u N := by
    rw [← SSet.yonedaEquiv_const ((lift (𝟙 D.fiber) (SSet.const (nerveVertex N)) ≫
      D.coherent).app (op ⦋0⦌) u), ← SSet.const_comp]
    dsimp only [CommutativeAlgebraOperad.coherentVertex]
    rw [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
  obtain ⟨liftLN, hCyl⟩ :=
    D.exists_coherentLift_cylinder_naturality n S.P x (hLN_app S.P) (hLN_app x)
  obtain ⟨lP, hlP_ι, hlP_iso⟩ := D.exists_fiber_mappingSpace_iso S.P x
  have : IsIso ((Q).map qMap) := (isIso_toSimplicialGeometricHomotopyCategory_map_iff _).2 hqInv
  have : IsIso ((Q).map hMap) := (isIso_toSimplicialGeometricHomotopyCategory_map_iff _).2 hhInv
  have : IsIso ((Q).map (Limits.Pi.map rMap)) :=
    (isIso_toSimplicialGeometricHomotopyCategory_map_iff _).2
      (hasSimplicialHomotopyInverse_piMap _ hrInv)
  have hCylPost (g : N ⟶ FinitePointed.obj 1) :=
    D.gamma_postcompose_coherent_eq S x lP hlP_ι liftLN hCyl alphaMap halphaMap g
  have hγΨ : (Q).map (inv lP ≫ liftLN ≫ alphaMap) ≫ (Q).map ψ₃₂ = (Q).map hMap := by
    apply cancel_mono_mappingSpaceOver_ι
    rw [Category.assoc]
    refine (hCylPost m).trans ?_
    rw [homotopyHomPrecompose_comp S.h_comp.some (D.fiberι.app (op ⦋0⦌) x)]
    exact hhMap.symm
  exact isIso_of_two_composite_diagram hγΨ
    (D.gamma_comp_segalPostcompose_eq_leg_comp_r S x hCylPost legMap hlegMap rMap hrMap)
    (D.precompose_q_comp_uTilde_eq_leg S x qMap hqMap uMMap huMMap legMap hlegMap)
    (D.precompose_r_comp_uTilde_eq_id S x rMap hrMap uρMap huρMap)
    (D.postcompose_allToOne_comp_lift_eq_segal_comp_map hp hp' S x uMMap huMMap uρMap huρMap)

/-- For any `S : D.CoproductSetup n a` and any object `x` of `D.fiber`, postcomposition in
`D.fiber.op` with the opposite cocone legs `opEdge (S.fiberLeg i)` has a simplicial homotopy
inverse. -/
private theorem hasSimplicialHomotopyInverse_op_postcompose [C.Quasicategory]
    (hp : IsInfinityOperad p) (hp' : IsCocartesianFibration p) {n : ℕ}
    {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌} (S : D.CoproductSetup n a) (x : D.fiber _⦋0⦌) :
    letI : D.fiber.Quasicategory := D.fiber_quasicategory
    letI : D.fiber.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    HasSimplicialHomotopyInverse (Pi.lift fun i : ULift.{u} (Fin n) ↦
      rightMappingSpacePostcompose (opObjEquiv.symm x) (opEdge (S.fiberLeg i))) := by
  let : D.fiber.Quasicategory := D.fiber_quasicategory
  let : D.fiber.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let jP := D.fiberι.app (op ⦋0⦌) S.P
  let jx := D.fiberι.app (op ⦋0⦌) x
  let ja (i : ULift.{u} (Fin n)) := D.fiberι.app (op ⦋0⦌) (a i)
  have : (∏ᶜ fun i : ULift.{u} (Fin n) ↦
      (mappingSpaceOver D.proj (ja i) jx (𝟙 (FinitePointed.obj 1)) : SSet.{u})).KanComplex :=
    kanComplex_pi _ fun _ ↦ inferInstance
  have : (∏ᶜ fun i : ULift.{u} (Fin n) ↦
      rightMappingSpace (opObjEquiv.symm x) (opObjEquiv.symm (a i))).KanComplex :=
    kanComplex_pi _ fun i ↦ rightMappingSpace_kanComplex _ _
  have := rightMappingSpace_kanComplex (opObjEquiv.symm x) (opObjEquiv.symm S.P)
  have (i : ULift.{u} (Fin n)) := rightMappingSpace_kanComplex (opObjEquiv.symm x)
    (opObjEquiv.symm (a i))
  have := rightMappingSpace_kanComplex S.P x
  have (i : ULift.{u} (Fin n)) := rightMappingSpace_kanComplex (a i) x
  choose legMap hlegMap using fun i ↦ exists_ordinary_comparison_eq (S.leg_over i)
    (𝟙 (FinitePointed.obj 1)) (Category.comp_id (𝟙 (FinitePointed.obj 1))) (z := jx)
  have hΦ_iso : IsIso ((Q).map (Pi.lift legMap)) :=
    D.isIso_precompose_legMap hp hp' S x legMap hlegMap
  obtain ⟨lP, hlP_ι, hlP_iso⟩ := D.exists_fiber_mappingSpace_iso S.P x
  choose la hla_ι hla_iso using fun i ↦ D.exists_fiber_mappingSpace_iso (a i) x
  rw [← isIso_toSimplicialGeometricHomotopyCategory_map_iff]
  choose Ri hRi hRi_inv using fun i ↦ exists_reversal (a i) x
  let T := Limits.Pi.map fun i ↦ Ri i ≫ la i
  have hT_iso : IsIso ((Q).map T) :=
    (isIso_toSimplicialGeometricHomotopyCategory_map_iff T).2
      (hasSimplicialHomotopyInverse_piMap _ fun i ↦
        hasSimplicialHomotopyInverse_of_iso_square (Ri i) (Ri i ≫ la i) (𝟙 _) (la i)
          (by simp) (hRi_inv i))
  have hSquare : (Q).map (Pi.lift fun i : ULift.{u} (Fin n) ↦
        rightMappingSpacePostcompose (opObjEquiv.symm x) (opEdge (S.fiberLeg i))) ≫
      (Q).map T = (reversalIso S.P x).hom ≫ (Q).map lP ≫ (Q).map (Pi.lift legMap) := by
    apply toSimplicialGeometricHomotopyCategory_eq_of_pi_comp
    intro i
    apply cancel_mono_mappingSpaceOver_ι
    have hL : ((Q).map (Pi.lift fun i : ULift.{u} (Fin n) ↦
            rightMappingSpacePostcompose (opObjEquiv.symm x) (opEdge (S.fiberLeg i))) ≫
          (Q).map T) ≫ (Q).map (Pi.π _ i) =
        (Q).map (rightMappingSpacePostcompose (opObjEquiv.symm x) (opEdge (S.fiberLeg i))) ≫
          (reversalIso (a i) x).hom ≫ (Q).map (la i) := by
      dsimp only [T]
      rw [Category.assoc, ← Functor.map_comp, Limits.Pi.map_π, Functor.map_comp,
        ← Functor.map_comp_assoc, Limits.Pi.lift_comp_π, Functor.map_comp, hRi i]
    have hR : ((reversalIso S.P x).hom ≫ (Q).map lP ≫ (Q).map (Pi.lift legMap)) ≫
        (Q).map (Pi.π _ i) = (reversalIso S.P x).hom ≫ (Q).map lP ≫ (Q).map (legMap i) := by
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, Limits.Pi.lift_comp_π]
    rw [hL, hR]; simp only [Category.assoc]
    calc
      (Q).map (rightMappingSpacePostcompose (opObjEquiv.symm x) (opEdge (S.fiberLeg i))) ≫
          (reversalIso (a i) x).hom ≫ (Q).map (la i) ≫
          (Q).map (mappingSpaceOver D.proj (ja i) jx (𝟙 (FinitePointed.obj 1))).ι ≫
            (rightMappingSpaceHomotopyIso (ja i) jx).hom
        = ((Q).map (rightMappingSpacePostcompose (opObjEquiv.symm x) (opEdge (S.fiberLeg i))) ≫
            (reversalIso (a i) x).hom ≫ (rightMappingSpaceHomotopyIso (a i) x).hom) ≫
            homotopyHomMap D.fiberι (x := a i) (y := x) rfl rfl := by
              rw [← Functor.map_comp_assoc, hla_ι, rightMappingSpaceHomotopyIso_naturality]
              simp only [Category.assoc]
      _ = (reversalIso S.P x).hom ≫ ((rightMappingSpaceHomotopyIso S.P x).hom ≫
            homotopyHomMap D.fiberι (x := S.P) (y := x) rfl rfl) ≫
            homotopyHomPrecompose (homotopyEnrichmentEdge (S.leg i)) (V D.total jx) := by
              rw [reversal_postcompose (S.fiberLeg i) x, Category.assoc, Category.assoc,
                homotopyHomPrecompose_map D.fiberι (S.fiberLeg i) x, S.fiberLeg_map i]
              simp only [Category.assoc]; rfl
      _ = (reversalIso S.P x).hom ≫ (Q).map lP ≫ (Q).map (legMap i) ≫
            (Q).map (mappingSpaceOver D.proj (ja i) jx (𝟙 (FinitePointed.obj 1))).ι ≫
            (rightMappingSpaceHomotopyIso (ja i) jx).hom := by
              rw [← rightMappingSpaceHomotopyIso_naturality D.fiberι S.P x, ← hlP_ι,
                Functor.map_comp, Category.assoc, Category.assoc, ← hlegMap i]
  have hRHS_iso : IsIso ((reversalIso S.P x).hom ≫ (Q).map lP ≫ (Q).map (Pi.lift legMap)) :=
    inferInstance
  have : IsIso ((Q).map (Pi.lift fun i : ULift.{u} (Fin n) ↦
        rightMappingSpacePostcompose (opObjEquiv.symm x) (opEdge (S.fiberLeg i))) ≫
      (Q).map T) := hSquare.symm ▸ hRHS_iso
  exact IsIso.of_isIso_comp_right _ ((Q).map T)

/-- Every finite discrete diagram in the fiber `E = CAlg(C)^⊗_{⟨1⟩}` extends to a colimit
diagram. -/
private theorem exists_finiteCoproduct_fiber [C.Quasicategory]
    (hp : IsInfinityOperad p) (hp' : IsCocartesianFibration p) (I : Type u) [Finite I]
    (d : nerve (Discrete I) ⟶ D.fiber) :
    letI : D.fiber.Quasicategory := D.fiber_quasicategory
    ∃ c : simplicialRightCone (nerve (Discrete I)) ⟶ D.fiber,
      simplicialRightConeDiagram.app (nerve (Discrete I)) ≫ c = d ∧ IsColimitDiagram c := by
  let : D.fiber.Quasicategory := D.fiber_quasicategory
  obtain ⟨n, ⟨eFin⟩⟩ := Finite.exists_equiv_fin I
  let e : I ≃ ULift.{u} (Fin n) := eFin.trans Equiv.ulift.symm
  let a : ULift.{u} (Fin n) → D.fiber _⦋0⦌ :=
    fun j ↦ SSet.yonedaEquiv (discreteVertex (e.symm j) ≫ d)
  obtain ⟨S⟩ := D.exists_coproductSetup hp hp' n a
  exact exists_colimitDiagram_discrete_of_op_postcompose e d S.P S.fiberLeg
    fun x ↦ D.hasSimplicialHomotopyInverse_op_postcompose hp hp' S x

end CommutativeAlgebraOperad

public section

/-- For any symmetric monoidal ∞-category `p : C ⟶ N(Fin∗)`, every finite discrete diagram in
the ∞-category `CAlg(C)` of commutative algebras extends to a colimit diagram. -/
theorem exists_finiteCoproduct_commutativeAlgebras {C : SSet.{u}} [C.Quasicategory]
    (p : C ⟶ FinitePointed.nerve.{u}) (hp : IsInfinityOperad p) (hp' : IsCocartesianFibration p)
    (I : Type u) [Finite I]
    (d : nerve (Discrete I) ⟶ (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u})) :
    ∃ c : simplicialRightCone (nerve (Discrete I)) ⟶
        (algebraSubcomplex (𝟙 FinitePointed.nerve.{u}) p : SSet.{u}),
      simplicialRightConeDiagram.app (nerve (Discrete I)) ≫ c = d ∧ IsColimitDiagram c := by
  let D := commutativeAlgebraOperad hp hp'
  let : D.fiber.Quasicategory := D.fiber_quasicategory
  obtain ⟨c, hc, hcol⟩ := D.exists_finiteCoproduct_fiber hp hp' I (d ≫ D.fiberOneIso.inv)
  refine ⟨c ≫ D.fiberOneIso.hom, ?_, isColimitDiagram_comp_iso D.fiberOneIso c hcol⟩
  rw [reassoc_of% hc, Iso.inv_hom_id, Category.comp_id]

end

end HigherAlgebra.Operad.CommutativeAlgebraCoproducts
