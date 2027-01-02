module

public import HigherAlgebra.Operad.CommutativeAlgebraCoproducts.ShuffleCalculation
public import HigherAlgebra.Quasicategory.GeometricHomotopyMappingSpaces
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.SimplicialSet.FullSubcomplexHomotopy
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.StrictRightMappingComposition
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import LeanFormalizations.Quasicategories.MappingSpacesKan

/-!
# Mapping-space comparisons on `CAlg(C)^⊗`

For a commutative algebra ∞-operad `D : CommutativeAlgebraOperad p`, this module proves the
mapping-space identities in the geometric homotopy category needed for the finite-coproduct
comparison:

* equality of postcomposition by `allToOne ⟨n⟩` and `ρ ⟨n⟩ i` on `inclusion ⟨n⟩ i`
  (`postcompose_allToOne_eq_ρ`), using `IsInfinityOperad.exists_inclusion_edge`;
* cylinder naturality for the coherent functor `D.coherent`
  (`exists_coherentLift_cylinder_naturality`, `gamma_postcompose_coherent_eq`) and
  pre/postcomposition exchange on summands.
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra.FinitePointed HigherAlgebra.Operad
open HigherAlgebra.Quasicategory HigherAlgebra.SimplicialSet Limits MonoidalCategory Opposite SSet
open HigherToposTheory (IsCocartesianFibration homotopyEnrichmentEdge homotopyHomMap
  homotopyHomPostcompose homotopyHomPrecompose nerveEdge nerveVertex rightMappingSpaceHomotopyIso
  rightMappingSpaceHomotopyIso_naturality_assoc rightMappingSpaceHomotopyIso_postcompose
  rightMappingSpaceHomotopyIso_postcompose_assoc toSimplicialGeometricHomotopyCategory
  map_into_kan_eq_iff_homotopy_of_geometric_localization)
open HigherToposTheory.SimplicialMap (homotopyEnrichmentVertex)
open HomotopyCategory (homMk homMk_comp_homMk)
open LeanFormalizations.Quasicategories (rightMappingSpace rightMappingSpaceMap
  rightMappingSpaceVertexEquiv rightMappingSpace_kanComplex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CommutativeAlgebraCoproducts

namespace CommutativeAlgebraOperad

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "V" => homotopyEnrichmentVertex

variable {C : SSet.{u}} {p : C ⟶ FinitePointed.nerve.{u}} (D : CommutativeAlgebraOperad p)

/-- Given a composable pair in `N(Fin∗)` with composite `𝟙 ⟨1⟩`, the coherent functor at `x`
produces a triangle in `D.total` whose long edge is `Edge.id (j₁ x)`. -/
private theorem coherent_compStruct_id (x : D.fiber _⦋0⦌) {K : FinitePointed.{u}}
    (g₁ : FinitePointed.obj 1 ⟶ K) (g₂ : K ⟶ FinitePointed.obj 1)
    (h : g₁ ≫ g₂ = 𝟙 (FinitePointed.obj 1)) :
    Nonempty (Edge.CompStruct
      (Edge.mk (D.coherentEdge x g₁).edge
        ((D.coherentEdge x g₁).src_eq.trans (D.coherentVertex_one x))
        (D.coherentEdge x g₁).tgt_eq)
      (D.coherentEdgeToFiber x g₂)
      (Edge.id (D.fiberι.app (op ⦋0⦌) x))) := by
  let Lx : FinitePointed.nerve.{u} ⟶ D.total := lift (SSet.const x) (𝟙 _) ≫ D.coherent
  have hLx_one : Lx.app (op ⦋0⦌) (nerveVertex (FinitePointed.obj.{u} 1)) =
      D.fiberι.app (op ⦋0⦌) x := by
    refine Eq.trans ?_ (D.coherentVertex_one x)
    rw [← SSet.yonedaEquiv_const (Lx.app (op ⦋0⦌) _), ← SSet.const_comp]
    dsimp only [Lx, CommutativeAlgebraOperad.coherentVertex]
    rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  obtain ⟨hcomp_nerve⟩ := (nerve.nonempty_compStruct_iff g₁ g₂ (𝟙 (FinitePointed.obj 1))).2 h
  let τ := hcomp_nerve.map Lx
  have hmap_edge {M₁ M₂ : FinitePointed.{u}} (f : M₁ ⟶ M₂) :
      ((nerve.edgeMk f).map Lx).edge = (D.coherentEdge x f).edge := by
    change Lx.app (op ⦋1⦌) (ComposableArrows.mk₁ f) = _
    have hs : SSet.yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f := by
      let s : FinitePointed.nerve.{u} _⦋1⦌ := ComposableArrows.mk₁ f
      exact Equiv.apply_symm_apply SSet.yonedaEquiv s
    rw [← hs, ← SSet.yonedaEquiv_comp]
    dsimp only [Lx, CommutativeAlgebraOperad.coherentEdge]
    rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
    rfl
  have hmap_id : ((nerve.edgeMk (𝟙 (FinitePointed.obj 1))).map Lx).edge =
      (Edge.id (D.fiberι.app (op ⦋0⦌) x)).edge := by
    have h1 : (nerve.edgeMk (𝟙 (FinitePointed.obj 1))).edge =
        (Edge.id (nerveVertex (FinitePointed.obj.{u} 1))).edge :=
      (nerve.σ₀_mk₀_eq (FinitePointed.obj 1)).symm
    have h2 : ((nerve.edgeMk (𝟙 (FinitePointed.obj 1))).map Lx).edge =
        ((Edge.id (nerveVertex (FinitePointed.obj.{u} 1))).map Lx).edge :=
      congrArg (Lx.app (op ⦋1⦌)) h1
    rw [h2, Edge.map_id, hLx_one]
  exact ⟨Edge.CompStruct.mk τ.simplex
    (τ.d₂.trans (hmap_edge g₁)) (τ.d₀.trans (hmap_edge g₂)) (τ.d₁.trans hmap_id)⟩

/-- On `mappingSpaceOver D.proj (j₁ u) (L(x, ⟨n⟩)) (inclusion ⟨n⟩ i)`, postcomposition with
`L(x, allToOne ⟨n⟩)` equals postcomposition with `L(x, ρ ⟨n⟩ i)` in the geometric homotopy
category. -/
theorem postcompose_allToOne_eq_ρ [C.Quasicategory]
    (hp : IsInfinityOperad p) (hp' : IsCocartesianFibration p) (n : ℕ)
    (u x : D.fiber _⦋0⦌) (i : ULift.{u} (Fin n)) :
    (Q).map (mappingSpaceOverPostcompose (p := D.proj)
        (f := inclusion (FinitePointed.obj n) i) (D.fiberι.app (op ⦋0⦌) u)
        (D.coherentEdgeToFiber x (allToOne (FinitePointed.obj n)))
        (D.coherentEdgeToFiber_over x (allToOne (FinitePointed.obj n)))
        (inclusion_comp_allToOne (FinitePointed.obj n) i)) =
      (Q).map (mappingSpaceOverPostcompose (p := D.proj)
        (f := inclusion (FinitePointed.obj n) i) (D.fiberι.app (op ⦋0⦌) u)
        (D.coherentEdgeToFiber x (ρ (FinitePointed.obj n) i))
        (D.coherentEdgeToFiber_over x (ρ (FinitePointed.obj n) i))
        (inclusion_comp_ρ_self (FinitePointed.obj n) i)) := by
  let N := FinitePointed.obj.{u} n
  let ju := D.fiberι.app (op ⦋0⦌) u
  let jx := D.fiberι.app (op ⦋0⦌) x
  let LxN := D.coherentVertex x N
  let cM := D.coherentEdgeToFiber x (allToOne N)
  let cρ (k : ULift.{u} (Fin n)) := D.coherentEdgeToFiber x (ρ N k)
  obtain ⟨s, hs, hs_sec, hs_inv⟩ := D.isInfinityOperad.exists_inclusion_edge
    (D.isInitial_of_proj_zero hp hp')
    (D.coherentEdgeToFiber_isCocartesianLift hp x (ρ N i) (isInert_ρ N i))
  let cU : Edge jx LxN :=
    Edge.mk (D.coherentEdge x (inclusion N i)).edge
      ((D.coherentEdge x (inclusion N i)).src_eq.trans (D.coherentVertex_one x))
      (D.coherentEdge x (inclusion N i)).tgt_eq
  have hcU_over : EdgeOver D.proj cU (inclusion N i) := D.coherentEdge_over x (inclusion N i)
  have hs_eq_cU : homMk s = homMk cU := by
    have hprod := D.isInfinityOperad.2.1 (FinitePointed.obj 1) N (inclusion N i) jx LxN
      (D.fiberι_proj x) (D.coherentVertex_proj x N) (fun _ ↦ jx) cρ
      fun k ↦ D.coherentEdgeToFiber_isCocartesianLift hp x (ρ N k) (isInert_ρ N k)
    refine hprod.homMk_eq hs hcU_over fun k ↦ ?_
    by_cases hk : k = i
    · subst hk
      rw [hs_sec, homMk_comp_homMk
        (D.coherent_compStruct_id x (inclusion N k) (ρ N k) (inclusion_comp_ρ_self N k)).some,
        HomotopyCategory.homMk_id]
    · obtain ⟨w₁, ⟨τ₁⟩⟩ := exists_compStruct s (cρ k)
      obtain ⟨w₂, ⟨τ₂⟩⟩ := exists_compStruct cU (cρ k)
      have hw₁ : EdgeOver D.proj w₁ (collapse (FinitePointed.obj 1)) := by
        have h := hs.comp τ₁ (D.coherentEdgeToFiber_over x (ρ N k))
        rwa [inclusion_comp_ρ_of_ne (Ne.symm hk), ← collapse_eq_zero_comp] at h
      have hw₂ : EdgeOver D.proj w₂ (collapse (FinitePointed.obj 1)) := by
        have h := hcU_over.comp τ₂ (D.coherentEdgeToFiber_over x (ρ N k))
        rwa [inclusion_comp_ρ_of_ne (Ne.symm hk), ← collapse_eq_zero_comp] at h
      rw [homMk_comp_homMk τ₁, homMk_comp_homMk τ₂]
      exact D.homMk_eq_of_edgeOver_collapse hp hp' hw₁ hw₂
  let pS := mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 (FinitePointed.obj 1))
    ju s hs (Category.id_comp (inclusion N i))
  let pM := mappingSpaceOverPostcompose (p := D.proj) (f := inclusion N i)
    ju cM (D.coherentEdgeToFiber_over x (allToOne N)) (inclusion_comp_allToOne N i)
  let pρ := mappingSpaceOverPostcompose (p := D.proj) (f := inclusion N i)
    ju (cρ i) (D.coherentEdgeToFiber_over x (ρ N i)) (inclusion_comp_ρ_self N i)
  have hcomp_id {g : N ⟶ FinitePointed.obj 1} (hg : inclusion N i ≫ g = 𝟙 (FinitePointed.obj 1))
      (τ : Edge.CompStruct s (D.coherentEdgeToFiber x g) (Edge.id jx)) :
      (Q).map pS ≫ (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := inclusion N i)
        ju (D.coherentEdgeToFiber x g) (D.coherentEdgeToFiber_over x g) hg) = 𝟙 _ := by
    have h1 := nonempty_homotopy_mappingSpaceOverPostcompose_comp (p := D.proj) ju τ hs
      (D.coherentEdgeToFiber_over x g) (EdgeOver.id (D.fiberι_proj x))
      (Category.id_comp (inclusion N i)) hg (Category.comp_id _)
    have h2 : Nonempty (SSet.Homotopy
        (mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 (FinitePointed.obj 1))
          ju (Edge.id jx) (EdgeOver.id (D.fiberι_proj x)) (Category.comp_id _)) (𝟙 _)) := by
      apply nonempty_homotopy_of_comp_ι
      rw [mappingSpaceOverPostcompose_ι, Category.id_comp]
      have := rightMappingSpace_kanComplex ju jx
      rw [← HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy, Functor.map_comp,
        HigherToposTheory.rightMappingSpacePostcompose_id_in_homotopyCategory ju jx,
        Category.comp_id]
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact ((map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2 h1).trans
      ((map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2 h2)
  have hτM : Nonempty (Edge.CompStruct s cM (Edge.id jx)) := nonempty_compStruct_iff.2 (by
    rw [hs_eq_cU, homMk_comp_homMk
      (D.coherent_compStruct_id x (inclusion N i) (allToOne N) (inclusion_comp_allToOne N i)).some])
  have hτρ : Nonempty (Edge.CompStruct s (cρ i) (Edge.id jx)) :=
    nonempty_compStruct_iff.2 (hs_sec.trans (HomotopyCategory.homMk_id (x := jx)).symm)
  have hpS_iso : IsIso ((Q).map pS) :=
    (isIso_toSimplicialGeometricHomotopyCategory_map_iff pS).2 (hs_inv ju (D.fiberι_proj u))
  exact (cancel_epi ((Q).map pS)).1
    ((hcomp_id (inclusion_comp_allToOne N i) hτM.some).trans
      (hcomp_id (inclusion_comp_ρ_self N i) hτρ.some).symm)

/-- Lift `rightMappingSpaceMap LN u v` into `mappingSpaceOver D.proj u' v' (𝟙 ⟨n⟩)` and record
cylinder naturality for `D.coherent` along any morphism `g : ⟨n⟩ ⟶ ⟨1⟩`. -/
theorem exists_coherentLift_cylinder_naturality (n : ℕ) (u v : D.fiber _⦋0⦌)
    {u' v' : D.total _⦋0⦌}
    (hu' : (lift (𝟙 D.fiber) (SSet.const (nerveVertex (FinitePointed.obj n))) ≫
      D.coherent).app (op ⦋0⦌) u = u')
    (hv' : (lift (𝟙 D.fiber) (SSet.const (nerveVertex (FinitePointed.obj n))) ≫
      D.coherent).app (op ⦋0⦌) v = v') :
    let : D.fiber.Quasicategory := D.fiber_quasicategory
    ∃ liftLN : rightMappingSpace u v ⟶
        (mappingSpaceOver D.proj u' v' (𝟙 (FinitePointed.obj n)) : SSet.{u}),
      ∀ (g : FinitePointed.obj n ⟶ FinitePointed.obj 1)
        (eu : Edge u' (D.fiberι.app (op ⦋0⦌) u)) (ev : Edge v' (D.fiberι.app (op ⦋0⦌) v)),
        SSet.yonedaEquiv.symm eu.edge = lift (SSet.const u) (nerveEdge g) ≫ D.coherent →
        SSet.yonedaEquiv.symm ev.edge = lift (SSet.const v) (nerveEdge g) ≫ D.coherent →
        (Q).map liftLN ≫ (Q).map (mappingSpaceOver D.proj u' v' (𝟙 (FinitePointed.obj n))).ι ≫
            (rightMappingSpaceHomotopyIso u' v').hom ≫
            homotopyHomPostcompose (V D.total u') (homotopyEnrichmentEdge ev) =
          (Q).map (rightMappingSpaceMap D.fiberι u v) ≫
            (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) u)
              (D.fiberι.app (op ⦋0⦌) v)).hom ≫
            homotopyHomPrecompose (homotopyEnrichmentEdge eu)
              (V D.total (D.fiberι.app (op ⦋0⦌) v)) := by
  let : D.fiber.Quasicategory := D.fiber_quasicategory
  let N := FinitePointed.obj.{u} n
  let LN : D.fiber ⟶ D.total := lift (𝟙 D.fiber) (SSet.const (nerveVertex N)) ≫ D.coherent
  change LN.app (op ⦋0⦌) u = u' at hu'
  change LN.app (op ⦋0⦌) v = v' at hv'
  subst hu' hv'
  have hLN_proj : LN ≫ D.proj = SSet.const (nerveVertex N) := by
    dsimp only [LN]; rw [Category.assoc, D.coherent_proj, lift_snd]
  let liftLN : rightMappingSpace u v ⟶
      (mappingSpaceOver D.proj (LN.app (op ⦋0⦌) u) (LN.app (op ⦋0⦌) v) (𝟙 N) : SSet.{u}) :=
    Subcomplex.lift (rightMappingSpaceMap LN u v)
      (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun s ↦ by
        change EdgeOver D.proj (rightMappingSpaceVertexEquiv _ _
          ((rightMappingSpaceMap LN u v).app (op ⦋0⦌) s)) (𝟙 N)
        rw [HigherToposTheory.StrictCompositeObstruction.vertexEquiv_map]
        change D.proj.app (op ⦋1⦌) (LN.app (op ⦋1⦌) (rightMappingSpaceVertexEquiv u v s).edge) =
          ComposableArrows.mk₁ (𝟙 N)
        refine (ConcreteCategory.congr_hom (congr_app hLN_proj (op ⦋1⦌)) _).trans ?_
        change FinitePointed.nerve.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            (nerveVertex N) = ComposableArrows.mk₁ (𝟙 N)
        rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 by
          ext k; fin_cases k <;> decide]
        exact nerve.σ₀_mk₀_eq N)
  refine ⟨liftLN, fun g eu ev heu hev ↦ ?_⟩
  let Hg : D.fiber ⊗ Δ[1] ⟶ D.total := (𝟙 D.fiber ⊗ₘ nerveEdge g) ≫ D.coherent
  have hHg₀ : ι₀ ≫ Hg = LN := by
    dsimp only [Hg, LN]
    rw [← Category.assoc]
    refine congrArg (· ≫ D.coherent) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, tensorHom_snd, ι₀_snd_assoc, lift_snd]
      rw [show SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
          stdSimplex.isTerminalObj₀.from D.fiber ≫ stdSimplex.δ (1 : Fin 2) by
        rw [stdSimplex.δ_one_eq_const, SSet.comp_const], Category.assoc, δ_one_nerveEdge,
        SSet.comp_const]
  have hHg₁ : ι₁ ≫ Hg = D.fiberι := by
    rw [← D.coherent_one]; dsimp only [Hg]; rw [← Category.assoc]
    refine congrArg (· ≫ D.coherent) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, tensorHom_snd, ι₁_snd_assoc, lift_snd]
      rw [show SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
          stdSimplex.isTerminalObj₀.from D.fiber ≫ stdSimplex.δ (0 : Fin 2) by
        rw [stdSimplex.δ_zero_eq_const, SSet.comp_const], Category.assoc, δ_zero_nerveEdge,
        SSet.comp_const]
  have hHg_vert (w : D.fiber _⦋0⦌) :
      lift (SSet.const w) (𝟙 Δ[1]) ≫ Hg = lift (SSet.const w) (nerveEdge g) ≫ D.coherent := by
    dsimp only [Hg]; rw [← Category.assoc]
    refine congrArg (· ≫ D.coherent) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hnat := homotopyHomMap_cylinder_naturality Hg LN D.fiberι u v
    hHg₀ hHg₁ eu ev ((hHg_vert u).trans heu.symm) ((hHg_vert v).trans hev.symm)
  rw [← Functor.map_comp_assoc, Subcomplex.lift_ι, rightMappingSpaceHomotopyIso_naturality_assoc,
    hnat, ← rightMappingSpaceHomotopyIso_naturality_assoc D.fiberι u v]

/-- Exchange between postcomposition by `d : z₀ ⟶ z₁` and precomposition by `e : x₀ ⟶ y₀` on
mapping-space summands in `D.total`. -/
theorem postcompose_precompose_exchange {K₀ K₁ K₂ K₃ : FinitePointed.{u}}
    {x₀ y₀ z₀ z₁ : D.total _⦋0⦌} {e : Edge x₀ y₀} {f : K₁ ⟶ K₂} {g : K₂ ⟶ K₃}
    {af : K₀ ⟶ K₂} {fg : K₁ ⟶ K₃} {afg : K₀ ⟶ K₃} {d : Edge z₀ z₁}
    (hd : EdgeOver D.proj d g) (hw₂ : f ≫ g = fg) (hw₃ : af ≫ g = afg)
    (uG : (mappingSpaceOver D.proj y₀ z₁ fg : SSet.{u}) ⟶
      (mappingSpaceOver D.proj x₀ z₁ afg : SSet.{u}))
    (huG : (Q).map uG ≫ (Q).map (mappingSpaceOver D.proj x₀ z₁ afg).ι ≫
        (rightMappingSpaceHomotopyIso x₀ z₁).hom =
      (Q).map (mappingSpaceOver D.proj y₀ z₁ fg).ι ≫
        (rightMappingSpaceHomotopyIso y₀ z₁).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e) (V D.total z₁))
    (uF : (mappingSpaceOver D.proj y₀ z₀ f : SSet.{u}) ⟶
      (mappingSpaceOver D.proj x₀ z₀ af : SSet.{u}))
    (huF : (Q).map uF ≫ (Q).map (mappingSpaceOver D.proj x₀ z₀ af).ι ≫
        (rightMappingSpaceHomotopyIso x₀ z₀).hom =
      (Q).map (mappingSpaceOver D.proj y₀ z₀ f).ι ≫
        (rightMappingSpaceHomotopyIso y₀ z₀).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e) (V D.total z₀)) :
    (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := f) y₀ d hd hw₂) ≫ (Q).map uG =
      (Q).map uF ≫ (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := af) x₀ d hd hw₃) := by
  apply cancel_mono_mappingSpaceOver_ι
  have hexch :
      homotopyHomPostcompose (V D.total y₀) (homotopyEnrichmentEdge d) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e) (V D.total z₁) =
        homotopyHomPrecompose (homotopyEnrichmentEdge e) (V D.total z₀) ≫
          homotopyHomPostcompose (V D.total x₀) (homotopyEnrichmentEdge d) :=
    homotopyHomPostcompose_precompose_exchange e d
  calc
    ((Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := f) y₀ d hd hw₂) ≫ (Q).map uG) ≫
        (Q).map (mappingSpaceOver D.proj x₀ z₁ afg).ι ≫
        (rightMappingSpaceHomotopyIso x₀ z₁).hom
      = ((Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := f) y₀ d hd hw₂) ≫
          (Q).map (mappingSpaceOver D.proj y₀ z₁ fg).ι) ≫
          (rightMappingSpaceHomotopyIso y₀ z₁).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e) (V D.total z₁) := by
            rw [Category.assoc, Category.assoc, huG]
    _ = (Q).map (mappingSpaceOver D.proj y₀ z₀ f).ι ≫
          (rightMappingSpaceHomotopyIso y₀ z₀).hom ≫
          homotopyHomPostcompose (V D.total y₀) (homotopyEnrichmentEdge d) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e) (V D.total z₁) := by
            rw [← Functor.map_comp, mappingSpaceOverPostcompose_ι, Functor.map_comp,
              Category.assoc, rightMappingSpaceHomotopyIso_postcompose_assoc]
    _ = ((Q).map (mappingSpaceOver D.proj y₀ z₀ f).ι ≫
          (rightMappingSpaceHomotopyIso y₀ z₀).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e) (V D.total z₀)) ≫
          homotopyHomPostcompose (V D.total x₀) (homotopyEnrichmentEdge d) := by
            rw [hexch]; simp only [Category.assoc]
    _ = (Q).map uF ≫ (Q).map (mappingSpaceOver D.proj x₀ z₀ af).ι ≫
          ((rightMappingSpaceHomotopyIso x₀ z₀).hom ≫
            homotopyHomPostcompose (V D.total x₀) (homotopyEnrichmentEdge d)) := by
            rw [← huF]; simp only [Category.assoc]
    _ = ((Q).map uF ≫
          (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := af) x₀ d hd hw₃)) ≫
          (Q).map (mappingSpaceOver D.proj x₀ z₁ afg).ι ≫
          (rightMappingSpaceHomotopyIso x₀ z₁).hom := by
            have hι := congrArg (Q).map
              (mappingSpaceOverPostcompose_ι (p := D.proj) (f := af) x₀ d hd hw₃)
            rw [Functor.map_comp, Functor.map_comp] at hι
            rw [← rightMappingSpaceHomotopyIso_postcompose,
              ← Category.assoc ((Q).map (mappingSpaceOver D.proj x₀ z₀ af).ι), ← hι]
            simp only [Category.assoc]

/-- Composing two precomposition equations on mapping-space summands in `D.total`. -/
theorem precompose_comp_over {K₀ K₁ K₂ : FinitePointed.{u}}
    {x₀ x₁ x₂ y : D.total _⦋0⦌} {e₁ : Edge x₁ x₂} {e₂ : Edge x₀ x₁}
    {f₂ : K₂ ⟶ FinitePointed.obj 1} {f₁ : K₁ ⟶ FinitePointed.obj 1}
    {f₀ : K₀ ⟶ FinitePointed.obj 1}
    {m₁ : (mappingSpaceOver D.proj x₂ y f₂ : SSet.{u}) ⟶
      (mappingSpaceOver D.proj x₁ y f₁ : SSet.{u})}
    {m₂ : (mappingSpaceOver D.proj x₁ y f₁ : SSet.{u}) ⟶
      (mappingSpaceOver D.proj x₀ y f₀ : SSet.{u})}
    (hm₁ : (Q).map m₁ ≫ (Q).map (mappingSpaceOver D.proj x₁ y f₁).ι ≫
        (rightMappingSpaceHomotopyIso x₁ y).hom =
      (Q).map (mappingSpaceOver D.proj x₂ y f₂).ι ≫
        (rightMappingSpaceHomotopyIso x₂ y).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e₁) (V D.total y))
    (hm₂ : (Q).map m₂ ≫ (Q).map (mappingSpaceOver D.proj x₀ y f₀).ι ≫
        (rightMappingSpaceHomotopyIso x₀ y).hom =
      (Q).map (mappingSpaceOver D.proj x₁ y f₁).ι ≫
        (rightMappingSpaceHomotopyIso x₁ y).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e₂) (V D.total y)) :
    ((Q).map m₁ ≫ (Q).map m₂) ≫ (Q).map (mappingSpaceOver D.proj x₀ y f₀).ι ≫
        (rightMappingSpaceHomotopyIso x₀ y).hom =
      (Q).map (mappingSpaceOver D.proj x₂ y f₂).ι ≫
        (rightMappingSpaceHomotopyIso x₂ y).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e₁) (V D.total y) ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge e₂) (V D.total y) := by
  calc
    ((Q).map m₁ ≫ (Q).map m₂) ≫ (Q).map (mappingSpaceOver D.proj x₀ y f₀).ι ≫
        (rightMappingSpaceHomotopyIso x₀ y).hom
      = (Q).map m₁ ≫ ((Q).map m₂ ≫ (Q).map (mappingSpaceOver D.proj x₀ y f₀).ι ≫
          (rightMappingSpaceHomotopyIso x₀ y).hom) := by simp only [Category.assoc]
    _ = ((Q).map m₁ ≫ (Q).map (mappingSpaceOver D.proj x₁ y f₁).ι ≫
          (rightMappingSpaceHomotopyIso x₁ y).hom) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e₂) (V D.total y) := by
            rw [hm₂]; simp only [Category.assoc]
    _ = (Q).map (mappingSpaceOver D.proj x₂ y f₂).ι ≫
          (rightMappingSpaceHomotopyIso x₂ y).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e₁) (V D.total y) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge e₂) (V D.total y) := by
            rw [hm₁]; simp only [Category.assoc]

/-- Cylinder-naturality identity for `γ = Q.map (inv lP ≫ liftLN ≫ alphaMap)` followed by
postcomposition with `D.coherentEdgeToFiber x g` for any `g : ⟨n⟩ ⟶ ⟨1⟩`. -/
theorem gamma_postcompose_coherent_eq {n : ℕ} {a : ULift.{u} (Fin n) → D.fiber _⦋0⦌}
    (S : D.CoproductSetup n a) (x : D.fiber _⦋0⦌)
    (lP : rightMappingSpace S.P x ⟶
      (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1)) : SSet.{u}))
    [IsIso lP]
    (hlP_ι : lP ≫ (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P)
        (D.fiberι.app (op ⦋0⦌) x) (𝟙 (FinitePointed.obj 1))).ι =
      rightMappingSpaceMap D.fiberι S.P x)
    (liftLN : rightMappingSpace S.P x ⟶
      (mappingSpaceOver D.proj (D.coherentVertex S.P (FinitePointed.obj n))
        (D.coherentVertex x (FinitePointed.obj n)) (𝟙 (FinitePointed.obj n)) : SSet.{u}))
    (hCyl : ∀ (g : FinitePointed.obj n ⟶ FinitePointed.obj 1)
      (eu : Edge (D.coherentVertex S.P (FinitePointed.obj n)) (D.fiberι.app (op ⦋0⦌) S.P))
      (ev : Edge (D.coherentVertex x (FinitePointed.obj n)) (D.fiberι.app (op ⦋0⦌) x)),
      SSet.yonedaEquiv.symm eu.edge = lift (SSet.const S.P) (nerveEdge g) ≫ D.coherent →
      SSet.yonedaEquiv.symm ev.edge = lift (SSet.const x) (nerveEdge g) ≫ D.coherent →
      (Q).map liftLN ≫
        (Q).map (mappingSpaceOver D.proj (D.coherentVertex S.P (FinitePointed.obj n))
          (D.coherentVertex x (FinitePointed.obj n)) (𝟙 (FinitePointed.obj n))).ι ≫
        (rightMappingSpaceHomotopyIso (D.coherentVertex S.P (FinitePointed.obj n))
          (D.coherentVertex x (FinitePointed.obj n))).hom ≫
        homotopyHomPostcompose (V D.total (D.coherentVertex S.P (FinitePointed.obj n)))
          (homotopyEnrichmentEdge ev) =
      (Q).map (rightMappingSpaceMap D.fiberι S.P x) ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) S.P)
          (D.fiberι.app (op ⦋0⦌) x)).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge eu)
          (V D.total (D.fiberι.app (op ⦋0⦌) x)))
    (alphaMap : (mappingSpaceOver D.proj (D.coherentVertex S.P (FinitePointed.obj n))
        (D.coherentVertex x (FinitePointed.obj n)) (𝟙 (FinitePointed.obj n)) : SSet.{u}) ⟶
      (mappingSpaceOver D.proj S.Y (D.coherentVertex x (FinitePointed.obj n))
        (𝟙 (FinitePointed.obj n)) : SSet.{u}))
    (halphaMap : (Q).map alphaMap ≫
        (Q).map (mappingSpaceOver D.proj S.Y (D.coherentVertex x (FinitePointed.obj n))
          (𝟙 (FinitePointed.obj n))).ι ≫
        (rightMappingSpaceHomotopyIso S.Y (D.coherentVertex x (FinitePointed.obj n))).hom =
      (Q).map (mappingSpaceOver D.proj (D.coherentVertex S.P (FinitePointed.obj n))
          (D.coherentVertex x (FinitePointed.obj n)) (𝟙 (FinitePointed.obj n))).ι ≫
        (rightMappingSpaceHomotopyIso (D.coherentVertex S.P (FinitePointed.obj n))
          (D.coherentVertex x (FinitePointed.obj n))).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge S.alpha)
          (V D.total (D.coherentVertex x (FinitePointed.obj n))))
    (g : FinitePointed.obj n ⟶ FinitePointed.obj 1) :
    (Q).map (inv lP ≫ liftLN ≫ alphaMap) ≫
        (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 (FinitePointed.obj n)) S.Y
          (D.coherentEdgeToFiber x g) (D.coherentEdgeToFiber_over x g) (Category.id_comp g)) ≫
        (Q).map (mappingSpaceOver D.proj S.Y (D.fiberι.app (op ⦋0⦌) x) g).ι ≫
        (rightMappingSpaceHomotopyIso S.Y (D.fiberι.app (op ⦋0⦌) x)).hom =
      (Q).map (mappingSpaceOver D.proj (D.fiberι.app (op ⦋0⦌) S.P) (D.fiberι.app (op ⦋0⦌) x)
        (𝟙 (FinitePointed.obj 1))).ι ≫
        (rightMappingSpaceHomotopyIso (D.fiberι.app (op ⦋0⦌) S.P)
          (D.fiberι.app (op ⦋0⦌) x)).hom ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge (D.coherentEdgeToFiber S.P g))
          (V D.total (D.fiberι.app (op ⦋0⦌) x)) ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge S.alpha)
          (V D.total (D.fiberι.app (op ⦋0⦌) x)) := by
  let N := FinitePointed.obj.{u} n
  let jP := D.fiberι.app (op ⦋0⦌) S.P
  let jx := D.fiberι.app (op ⦋0⦌) x
  let LPN := D.coherentVertex S.P N
  let LxN := D.coherentVertex x N
  have hcoh_symm (u : D.fiber _⦋0⦌) :
      SSet.yonedaEquiv.symm (D.coherentEdgeToFiber u g).edge =
        lift (SSet.const u) (nerveEdge g) ≫ D.coherent :=
    Equiv.symm_apply_apply SSet.yonedaEquiv _
  have hnat := hCyl g (D.coherentEdgeToFiber S.P g) (D.coherentEdgeToFiber x g)
    (hcoh_symm S.P) (hcoh_symm x)
  apply (cancel_epi ((Q).map lP)).1
  have hγ_lP : (Q).map lP ≫ (Q).map (inv lP ≫ liftLN ≫ alphaMap) =
      (Q).map liftLN ≫ (Q).map alphaMap := by
    rw [← Functor.map_comp, IsIso.hom_inv_id_assoc, Functor.map_comp]
  have hexch :
      homotopyHomPrecompose (homotopyEnrichmentEdge S.alpha) (V D.total LxN) ≫
          homotopyHomPostcompose (V D.total S.Y)
            (homotopyEnrichmentEdge (D.coherentEdgeToFiber x g)) =
        homotopyHomPostcompose (V D.total LPN)
            (homotopyEnrichmentEdge (D.coherentEdgeToFiber x g)) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge S.alpha) (V D.total jx) :=
    (homotopyHomPostcompose_precompose_exchange S.alpha (D.coherentEdgeToFiber x g)).symm
  have hι := congrArg (Q).map (mappingSpaceOverPostcompose_ι (p := D.proj) (f := 𝟙 N) S.Y
    (D.coherentEdgeToFiber x g) (D.coherentEdgeToFiber_over x g) (Category.id_comp g))
  rw [Functor.map_comp, Functor.map_comp] at hι
  calc
    (Q).map lP ≫ (Q).map (inv lP ≫ liftLN ≫ alphaMap) ≫
        (Q).map (mappingSpaceOverPostcompose (p := D.proj) (f := 𝟙 N) S.Y
          (D.coherentEdgeToFiber x g) (D.coherentEdgeToFiber_over x g) (Category.id_comp g)) ≫
        (Q).map (mappingSpaceOver D.proj S.Y jx g).ι ≫
        (rightMappingSpaceHomotopyIso S.Y jx).hom
      = (Q).map liftLN ≫ ((Q).map alphaMap ≫ (Q).map (mappingSpaceOver D.proj S.Y LxN (𝟙 N)).ι ≫
          (rightMappingSpaceHomotopyIso S.Y LxN).hom) ≫
          homotopyHomPostcompose (V D.total S.Y)
            (homotopyEnrichmentEdge (D.coherentEdgeToFiber x g)) := by
            rw [← Category.assoc ((Q).map lP), hγ_lP, Category.assoc, Category.assoc,
              ← Category.assoc ((Q).map (mappingSpaceOverPostcompose ..)), hι, Category.assoc,
              rightMappingSpaceHomotopyIso_postcompose]
            simp only [Category.assoc]; rfl
    _ = ((Q).map liftLN ≫ (Q).map (mappingSpaceOver D.proj LPN LxN (𝟙 N)).ι ≫
          (rightMappingSpaceHomotopyIso LPN LxN).hom ≫
          homotopyHomPostcompose (V D.total LPN)
            (homotopyEnrichmentEdge (D.coherentEdgeToFiber x g))) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge S.alpha) (V D.total jx) := by
            dsimp only [LPN, LxN, N, jx] at hexch ⊢
            rw [halphaMap]; simp only [Category.assoc]; rw [hexch]
    _ = (Q).map lP ≫ (Q).map (mappingSpaceOver D.proj jP jx (𝟙 (FinitePointed.obj 1))).ι ≫
          (rightMappingSpaceHomotopyIso jP jx).hom ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge (D.coherentEdgeToFiber S.P g))
            (V D.total jx) ≫
          homotopyHomPrecompose (homotopyEnrichmentEdge S.alpha) (V D.total jx) := by
            rw [hnat, ← hlP_ι, Functor.map_comp]; simp only [Category.assoc]; rfl

end CommutativeAlgebraOperad

end HigherAlgebra.Operad.CommutativeAlgebraCoproducts
