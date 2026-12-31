module

public import HigherAlgebra.Limits.ProductCones
public import HigherAlgebra.Operad.Cartesian.FinalUnit
public import HigherAlgebra.Operad.TensorChoices
import HigherAlgebra.Operad.Cartesian.TotalTensorProduct
import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategories.AdjointableSquares
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherAlgebra.Quasicategories.TransformationComponents
import HigherAlgebra.Quasicategory.ColocalizingTransformation
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.TransportFamilies
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter7.ConnectedPointedObjects
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Cartesian symmetric monoidal ∞-categories

A symmetric monoidal ∞-category is Cartesian if its unit is final and the tensor product of two
objects is their product (`IsCartesianMonoidal`). The projections are given by the maps to the unit.
The definition uses all choices of a unit and a tensor product, and such choices exist
(`exists_isTensorChoice`).

We translate this property to homotopy categories. The unit is final in the sense of `HasFinalUnit`
(`IsCartesianMonoidal.hasFinalUnit`). Each pair of objects has two maps in the homotopy category
that replace one of the objects by a unit, and the tensor products of these maps exhibit the tensor
product of the pair as a product (`IsCartesianMonoidal.exists_exhibitsProduct`).
-/

public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategories
  HigherAlgebra.Quasicategory Limits
  MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk homMk_id)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}

variable (p) in
/-- A symmetric monoidal ∞-category `p` with fiber `C` over `⟨1⟩` is Cartesian if, for each choice
of a unit `e` and a tensor product `T`, the object `e` is final and the maps `T(c, d) ⟶ T(c, e)` and
`T(c, d) ⟶ T(e, d)` given by maps `c ⟶ e` and `d ⟶ e` are the projections of a product. -/
@[expose] def IsCartesianMonoidal : Prop :=
  ∀ (e : (Δ[0] : SSet.{u}) ⟶ nerveFiber p (.obj 1))
    (T : nerveFiber p (.obj 1) ⊗ nerveFiber p (.obj 1) ⟶ nerveFiber p (.obj 1)) (K₀ H₀ K H),
    IsTensorChoice p (.obj 0) (fun i ↦ i.down.elim0) K₀ H₀ → ι₁ ≫ H₀ = e ≫ nerveFiberι p _ →
    IsTensorChoice p (.obj 2) (fun i ↦ ![fst _ _, snd _ _] i.down) K H →
    ι₁ ≫ H = T ≫ nerveFiberι p _ →
      IsFinal _ (SSet.yonedaEquiv e) ∧
      ∀ (c d : (nerveFiber p (.obj 1)) _⦋0⦌) (t_c t_d : (Δ[1] : SSet.{u}) ⟶ nerveFiber p (.obj 1)),
        stdSimplex.δ 1 ≫ t_c = SSet.const c → stdSimplex.δ 0 ≫ t_c = e →
        stdSimplex.δ 1 ≫ t_d = SSet.const d → stdSimplex.δ 0 ≫ t_d = e →
          IsProductCone (T.app (op ⦋0⦌) (c, d)) fun i : ULift.{u} (Fin 2) ↦
            if i.down = 0 then lift (SSet.const c) t_d ≫ T else lift t_c (SSet.const d) ≫ T

variable [X.Quasicategory]

/-- A symmetric monoidal ∞-category has a tensor product. -/
theorem exists_isTensorChoice (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p)
    {N : FinitePointed.{u}} {B : SSet.{u}}
    (x : ULift.{u} (Fin N.arity) → (B ⟶ nerveFiber p (.obj 1))) :
    ∃ (K : ULift.{u} (Fin N.arity) → (B ⊗ Δ[1] ⟶ X)) (H : B ⊗ Δ[1] ⟶ X)
      (T : B ⟶ nerveFiber p (.obj 1)),
      IsTensorChoice p N x K H ∧ ι₁ ≫ H = T ≫ nerveFiberι p _ := by
  let j : ((⊥ : B.Subcomplex) : SSet.{u}) ⟶ B := (⊥ : B.Subcomplex).ι
  let G : ((⊥ : B.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ X := fst _ _ ≫ Subcomplex.isInitialBot.to X
  have hG {Y : SSet.{u}} {f g : ((⊥ : B.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ Y} : f = g := by
    ext _ ⟨x, _⟩
    exact x.property.elim
  have hG' {Y : SSet.{u}} {f g : ((⊥ : B.Subcomplex) : SSet.{u}) ⟶ Y} : f = g :=
    Subcomplex.isInitialBot.hom_ext _ _
  obtain ⟨K, H, h, -, -⟩ := IsTensorChoice.exists_extension hp hop j x (K := fun _ ↦ G) (H := G)
    ⟨fun i ↦ ⟨hG, fun a ↦ a.property.elim⟩, fun _ ↦ rfl, fun _ ↦ hG',
      ⟨hG, fun a ↦ a.property.elim⟩⟩
  have hH : (ι₁ ≫ H) ≫ p = SSet.const (ComposableArrows.mk₀ (.obj 1)) := by
    rw [Category.assoc, h.isCocartesianFamily.comp_eq, ← Category.assoc, ι₁_snd]
    exact const_one_comp_edge (nerve.edgeMk (toOne N)) B
  exact ⟨K, H, pullback.lift (ι₁ ≫ H) (stdSimplex.isTerminalObj₀.from _)
    (hH.trans (SSet.comp_const _ _).symm), h, (pullback.lift_fst _ _ _).symm⟩

/-- The natural transformation on homotopy categories given by a family of coCartesian edges. -/
private theorem exists_natTrans_of_isCocartesianFamily {B : SSet.{u}}
    [B.Quasicategory] {M N : FinitePointed.{u}} {f : M ⟶ N} {G : B ⊗ Δ[1] ⟶ X} {F F' : B ⟶ X}
    (hG : IsCocartesianFamily p (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)) G)
    (h₀ : ι₀ ≫ G = F) (h₁ : ι₁ ≫ G = F') {Q : B.HomotopyCategory ⥤ X.HomotopyCategory}
    (hQ : mapHomotopyCategory F' = Q) :
    ∃ α : mapHomotopyCategory F ⟶ Q,
      ∀ b, (homotopyCategoryToBase p).IsStronglyCocartesian f (α.app b) := by
  subst hQ
  obtain ⟨D, hD⟩ : ∃ D : SSet.Homotopy F F', D.h = G :=
    ⟨homotopyOfCylinder G h₀ h₁, rfl⟩
  refine ⟨homotopyNatTrans (HigherToposTheory.natTransHom D), fun b ↦ ?_⟩
  induction b using HomotopyCategory.rec with | mk b => ?_
  have hb : (homotopyNatTrans (HigherToposTheory.natTransHom D)).app (.mk b) =
    homMk (homEdge D b) := natTransComponent_natTransHom D b
  rw [hb]
  refine IsCocartesianLift.isStronglyCocartesian_homMk
    ⟨(symm_edge_comp_eq_nerveEdge_iff (homEdge D b) f).1 ?_, ?_⟩
  · rw [homEdge_yoneda, hD, Category.assoc, hG.comp_eq, ← Category.assoc,
      CartesianMonoidalCategory.lift_snd, Category.id_comp]
    rfl
  · rw [homEdge_yoneda, hD]
    exact hG.isCocartesianEdge b

/-- The tensor product of maps `x i` in terms of homotopy categories. There is a functor `W` with
values over `N` with natural coCartesian maps over `ρ N i` to the functors `x i` and over
`N ⟶ ⟨1⟩` to the tensor product `T`. -/
theorem IsTensorChoice.exists_natTrans {N : FinitePointed.{u}} {B : SSet.{u}} [B.Quasicategory]
    {x : ULift.{u} (Fin N.arity) → (B ⟶ nerveFiber p (.obj 1))}
    {K : ULift.{u} (Fin N.arity) → (B ⊗ Δ[1] ⟶ X)} {H : B ⊗ Δ[1] ⟶ X}
    {T : B ⟶ nerveFiber p (.obj 1)} (h : IsTensorChoice p N x K H)
    (hT : ι₁ ≫ H = T ≫ nerveFiberι p _) :
    ∃ (W : B ⟶ X) (k : ∀ i, mapHomotopyCategory W ⟶
        mapHomotopyCategory (x i) ⋙ mapHomotopyCategory (nerveFiberι p _))
      (m : mapHomotopyCategory W ⟶ mapHomotopyCategory T ⋙ mapHomotopyCategory (nerveFiberι p _)),
      (∀ i b, (homotopyCategoryToBase p).IsStronglyCocartesian (ρ N i) ((k i).app b)) ∧
      ∀ b, (homotopyCategoryToBase p).IsStronglyCocartesian (toOne N) (m.app b) := by
  choose k hk using fun i ↦
    exists_natTrans_of_isCocartesianFamily (h.isCocartesianFamily_ρ i) (h.ι₀_comp i) (h.ι₁_comp i)
      (mapHomotopyCategory_comp_eq_comp _ _)
  obtain ⟨m, hm⟩ := exists_natTrans_of_isCocartesianFamily h.isCocartesianFamily rfl hT
    (mapHomotopyCategory_comp_eq_comp _ _)
  exact ⟨_, k, m, hk, hm⟩

/-- Every unit is the unit of some choice. -/
private theorem exists_isTensorChoice_zero (hp : IsCocartesianFibration p)
    {z : (nerveFiber p (.obj 1)) _⦋0⦌} (hz : IsUnitObject (homotopyCategoryToBase p)
      (HomotopyCategory.mk ((nerveFiberι p _).app (op ⦋0⦌) z))) :
    ∃ (K₀ : ULift.{u} (Fin 0) → ((Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X)) (H₀ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X),
      IsTensorChoice p (.obj 0) (fun i ↦ i.down.elim0) K₀ H₀ ∧
      ι₁ ≫ H₀ = SSet.yonedaEquiv.symm z ≫ nerveFiberι p _ := by
  obtain ⟨s, k, hk⟩ := hz
  induction s using HomotopyCategory.rec with | mk x => ?_
  obtain ⟨e, rfl⟩ : ∃ e, homMk e = k :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom k
  have he := (isStronglyCocartesian_homMk_iff hp).1 hk
  refine ⟨fun i ↦ i.down.elim0, snd _ _ ≫ SSet.yonedaEquiv.symm e.edge,
    ⟨fun i ↦ i.down.elim0, fun i ↦ i.down.elim0, fun i ↦ i.down.elim0, ?_, fun a ↦ ?_⟩, ?_⟩
  · rw [Category.assoc, (symm_edge_comp_eq_nerveEdge_iff e _).2 he.1]
    rfl
  · rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
    exact he.2
  · rw [← Category.assoc, ι₁_snd, const_one_comp_edge, SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_zero]

/-- The unit of a Cartesian symmetric monoidal ∞-category is final. -/
theorem IsCartesianMonoidal.hasFinalUnit (h : IsCartesianMonoidal p)
    (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p) : HasFinalUnit p := by
  intro z hz
  obtain ⟨K, H, T, hK, hT⟩ := exists_isTensorChoice hp hop (N := .obj 2)
    fun i ↦ ![fst (nerveFiber p (.obj 1)) (nerveFiber p (.obj 1)), snd _ _] i.down
  obtain ⟨K₀, H₀, hK₀, hH₀⟩ := exists_isTensorChoice_zero hp hz
  exact Equiv.apply_symm_apply SSet.yonedaEquiv z ▸ (h _ T K₀ H₀ K H hK₀ hH₀ hK hT).1

/-- Let `p` be a Cartesian symmetric monoidal ∞-category with fiber `C` over `⟨1⟩`. For a suitable
tensor product `T`, each pair `b` of objects of `C` has maps `a 0` and `a 1` such that `a i` is an
isomorphism in the entry `i` and goes to a unit in the other entry, and such that the maps
`T(a i)` exhibit `T(b)` as a product. -/
theorem IsCartesianMonoidal.exists_exhibitsProduct (h : IsCartesianMonoidal p)
    (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p) :
    ∃ (K : ULift.{u} (Fin 2) → ((nerveFiber p (.obj 1) ⊗ nerveFiber p (.obj 1)) ⊗ Δ[1] ⟶ X))
      (H : (nerveFiber p (.obj 1) ⊗ nerveFiber p (.obj 1)) ⊗ Δ[1] ⟶ X)
      (T : nerveFiber p (.obj 1) ⊗ nerveFiber p (.obj 1) ⟶ nerveFiber p (.obj 1)),
      IsTensorChoice p (.obj 2) (fun i ↦ ![fst _ _, snd _ _] i.down) K H ∧
      ι₁ ≫ H = T ≫ nerveFiberι p _ ∧
      ∀ b : (nerveFiber p (.obj 1) ⊗ nerveFiber p (.obj 1)).HomotopyCategory,
        ∃ (w : ULift.{u} (Fin 2) →
            (nerveFiber p (.obj 1) ⊗ nerveFiber p (.obj 1)).HomotopyCategory) (a : ∀ i, b ⟶ w i),
          ExhibitsProduct (fun i ↦ (mapHomotopyCategory T).map (a i)) ∧
          (∀ i, IsIso ((mapHomotopyCategory (![fst _ _, snd _ _] i.down)).map (a i))) ∧
          ∀ i j, j ≠ i → IsUnitObject (homotopyCategoryToBase p)
            ((mapHomotopyCategory (nerveFiberι p _)).obj
              ((mapHomotopyCategory (![fst _ _, snd _ _] j.down)).obj (w i))) := by
  obtain ⟨K, H, T, hK, hT⟩ := exists_isTensorChoice hp hop (N := .obj 2)
    fun i ↦ ![fst (nerveFiber p (.obj 1)) (nerveFiber p (.obj 1)), snd _ _] i.down
  obtain ⟨K₀, H₀, e, hK₀, hH₀⟩ := exists_isTensorChoice hp hop (N := .obj 0) (B := Δ[0])
    fun i ↦ i.down.elim0
  refine ⟨K, H, T, hK, hT, fun b ↦ ?_⟩
  obtain ⟨he, h⟩ := h e T K₀ H₀ K H hK₀ hH₀ hK hT
  induction b using HomotopyCategory.rec with | mk b => ?_
  obtain ⟨c, d⟩ := b
  let z := SSet.yonedaEquiv e
  have hz : IsUnitObject (homotopyCategoryToBase p)
      (HomotopyCategory.mk ((nerveFiberι p _).app (op ⦋0⦌) z)) := by
    obtain ⟨W, -, m, -, hm⟩ := hK₀.exists_natTrans hH₀
    exact ⟨_, _, hm (.mk (stdSimplex.objEquiv.symm (𝟙 _)))⟩
  obtain ⟨tc⟩ : Nonempty (Edge c z) := HigherToposTheory.exists_edge_to_isFinal he c
  obtain ⟨td⟩ : Nonempty (Edge d z) := HigherToposTheory.exists_edge_to_isFinal he d
  let ac : Edge (X := nerveFiber p (.obj 1) ⊗ nerveFiber p (.obj 1)) (c, d) (c, z) :=
    Edge.mk ((Edge.id c).edge, td.edge) (Prod.ext (Edge.id c).src_eq td.src_eq)
      (Prod.ext (Edge.id c).tgt_eq td.tgt_eq)
  let ad : Edge (X := nerveFiber p (.obj 1) ⊗ nerveFiber p (.obj 1)) (c, d) (z, d) :=
    Edge.mk (tc.edge, (Edge.id d).edge) (Prod.ext tc.src_eq (Edge.id d).src_eq)
      (Prod.ext tc.tgt_eq (Edge.id d).tgt_eq)
  let w : Fin 2 → (nerveFiber p (.obj 1) ⊗ nerveFiber p (.obj 1) : SSet.{u}) _⦋0⦌ :=
    ![(c, z), (z, d)]
  let a : ∀ i, Edge (X := nerveFiber p (.obj 1) ⊗ nerveFiber p (.obj 1)) (c, d) (w i) :=
    Fin.cons ac (Fin.cons ad fun i ↦ i.elim0)
  refine ⟨fun i ↦ .mk (w i.down), fun i ↦ homMk (a i.down), ?_, ?_, ?_⟩
  · refine (isProductCone_iff_exhibitsProduct fun i : ULift.{u} (Fin 2) ↦ (a i.down).map T).1 ?_
    have := h c d (SSet.yonedaEquiv.symm tc.edge) (SSet.yonedaEquiv.symm td.edge)
      (tc.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
      (tc.δ_zero_yonedaEquiv_symm.trans (Equiv.symm_apply_apply _ _))
      (td.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _))
      (td.δ_zero_yonedaEquiv_symm.trans (Equiv.symm_apply_apply _ _))
    refine (congrArg (IsProductCone _) (funext fun i ↦ ?_)).mpr this
    obtain ⟨i⟩ := i
    refine (yonedaEquiv_symm_edge_map _ _).trans ?_
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · exact (SSet.yonedaEquiv_symm_comp _ _).trans
          (HigherToposTheory.yonedaEquiv_symm_id_edge c)
      · exact SSet.yonedaEquiv_symm_comp _ _
    · refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · exact SSet.yonedaEquiv_symm_comp _ _
      · exact (SSet.yonedaEquiv_symm_comp _ _).trans
          (HigherToposTheory.yonedaEquiv_symm_id_edge d)
  · rintro ⟨i⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have : homMk ((a 0).map (fst (nerveFiber p (.obj 1)) (nerveFiber p (.obj 1)))) = 𝟙 _ :=
        (congrArg homMk (Edge.ext rfl)).trans (homMk_id c)
      exact (congrArg (fun k ↦ IsIso k) this).mpr (IsIso.id (HomotopyCategory.mk c))
    · have : homMk ((a 1).map (snd (nerveFiber p (.obj 1)) (nerveFiber p (.obj 1)))) = 𝟙 _ :=
        (congrArg homMk (Edge.ext rfl)).trans (homMk_id d)
      exact (congrArg (fun k ↦ IsIso k) this).mpr (IsIso.id (HomotopyCategory.mk d))
  · rintro ⟨i⟩ ⟨j⟩ hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hz
    · exact hz
    · exact (hij rfl).elim

end HigherAlgebra.Operad
