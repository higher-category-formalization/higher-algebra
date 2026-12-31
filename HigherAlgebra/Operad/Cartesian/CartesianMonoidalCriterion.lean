module

public import HigherAlgebra.Operad.Cartesian.CartesianMonoidal
public import HigherAlgebra.Operad.Cartesian.WeakCartesianStructures
import HigherAlgebra.Operad.Cartesian.WeakCartesianHomotopyCategory
import HigherAlgebra.Quasicategories.LocalizationMorphisms
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# A criterion for Cartesian symmetric monoidal ∞-categories

Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category and let `π : X ⟶ D` be a weak Cartesian
structure. Suppose that the restriction of `π` to the fiber over `⟨1⟩` is an equivalence. We show
that `p` is Cartesian (`IsWeakCartesianStructure.isCartesianMonoidal`).

The map `π` carries an object of `X` to the product of its components, and it does not see the
difference between an object and its tensor product. So the tensor product becomes the product in
`D`, and equivalences reflect products.
-/

public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory Limits
  MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (IsCocartesianFibration)
open HigherToposTheory.ZeroToposDisjointCoproducts (isFinal_iff_of_categoricalEquivalences)
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk homMk_id objEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory] {F : D ⟶ E} {J : Type u}

/-- An equivalence of quasicategories preserves and reflects products. -/
theorem exhibitsProduct_map_iff (hF : categoricalEquivalences F) {X : D.HomotopyCategory}
    {Z : J → D.HomotopyCategory} {φ : ∀ j, X ⟶ Z j} :
    (ExhibitsProduct fun j ↦ (mapHomotopyCategory F).map (φ j)) ↔ ExhibitsProduct φ := by
  have h (j : J) : ∃ e : Edge (objEquiv X) (objEquiv (Z j)), homMk e = φ j :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (φ j)
  choose e he using h
  obtain rfl : (fun j ↦ homMk (e j)) = φ := funext he
  obtain ⟨g, ⟨hg, hg'⟩, -⟩ := existsUnique_discreteCone (objEquiv X)
    (fun j ↦ SSet.yonedaEquiv.symm (e j).edge)
    fun j ↦ (e j).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  refine Iff.trans ?_ ((HigherToposTheory.isLimitDiagram_comp_iff_of_categoricalEquivalences
    hF g).trans (isProductDiagram_iff_exhibitsProduct hg hg'))
  refine (isProductDiagram_iff_exhibitsProduct (g := g ≫ F) (x := F.app _ (objEquiv X))
    (e := fun j ↦ (e j).map F) ?_ fun j ↦ ?_).symm
  · rw [← Category.assoc, hg, SSet.const_comp]
  · rw [← Category.assoc, hg', HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map]

/-- If all factors of a product except one are final, then the projection to this factor is an
isomorphism. -/
theorem ExhibitsProduct.isIso_of_isFinal {X : D.HomotopyCategory} {Z : J → D.HomotopyCategory}
    {φ : ∀ j, X ⟶ Z j} (h : ExhibitsProduct φ) (i : J)
    (hi : ∀ j, j ≠ i → IsFinal D (objEquiv (Z j))) : IsIso (φ i) :=
  (ExhibitsProduct.unique_iff (φ := fun _ : PUnit.{u + 1} ↦ φ i)).1
    ((ExhibitsProduct.comp_iff_of_isFinal (ε := fun _ : PUnit.{u + 1} ↦ i)
      (fun _ _ _ ↦ rfl) fun j hj ↦ hi j fun h ↦ hj ⟨⟨⟩, h.symm⟩).2 h)

end HigherAlgebra.Quasicategory

namespace HigherAlgebra.Operad

variable {X D : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}} {π : X ⟶ D}
  [X.Quasicategory] [D.Quasicategory]

/-- Let `π` be a weak Cartesian structure on a symmetric monoidal ∞-category whose restriction to
the fiber over `⟨1⟩` is an equivalence. Then the symmetric monoidal ∞-category is Cartesian. -/
theorem IsWeakCartesianStructure.isCartesianMonoidal (hπ : IsWeakCartesianStructure p π)
    (hp : IsCocartesianFibration p) (hop : IsInfinityOperad p)
    (hV : categoricalEquivalences (nerveFiberι p (.obj 1) ≫ π)) : IsCartesianMonoidal p := by
  obtain ⟨hπ, hπ'⟩ := (isWeakCartesianStructure_iff_homotopyCategory hp hop).1 hπ
  rw [isOperadMonoid_iff_homotopyCategory hp] at hπ
  intro e T K₀ H₀ K H hK₀ hH₀ hK hH
  let V := mapHomotopyCategory (nerveFiberι p (.obj 1) ≫ π)
  -- a unit is final
  have he : IsFinal D ((nerveFiberι p (.obj 1) ≫ π).app (op ⦋0⦌) (SSet.yonedaEquiv e)) := by
    obtain ⟨W, k, m, hk, hm⟩ := hK₀.exists_natTrans hH₀
    let b : (Δ[0] : SSet.{u}).HomotopyCategory := .mk (stdSimplex.objEquiv.symm (𝟙 _))
    have hWb : (homotopyCategoryToBase p).obj ((mapHomotopyCategory W).obj b) = .obj 0 :=
      have := hm b
      IsHomLift.domain_eq _ (toOne (.obj 0)) (m.app b)
    have h₁ := hπ _ _ _ (fun i ↦ (k i).app b) hWb fun i ↦ hk i b
    have := hπ' _ (hm b)
    have h₂ := h₁.of_iso (asIso ((mapHomotopyCategory π).map (m.app b))).symm
      (Z' := fun i ↦ i.down.elim0) (φ' := fun i ↦ i.down.elim0) (fun i ↦ i.down.elim0)
      fun i ↦ i.down.elim0
    exact ExhibitsProduct.empty_iff.1 h₂
  refine ⟨(isFinal_iff_of_categoricalEquivalences hV _).2 he, ?_⟩
  intro c d t_c t_d hc hc' hd hd'
  have : (nerveFiber p (.obj 1) ⊗ nerveFiber p (.obj 1) : SSet.{u}).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  obtain ⟨W, k, m, hk, hm⟩ := hK.exists_natTrans hH
  let z := SSet.yonedaEquiv e
  let tc : Edge c z := Edge.mk (SSet.yonedaEquiv t_c)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hc, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hc'])
  let td : Edge d z := Edge.mk (SSet.yonedaEquiv t_d)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd'])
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
  suffices ExhibitsProduct fun i : ULift.{u} (Fin 2) ↦ homMk ((a i.down).map T) by
    refine (congrArg (IsProductCone _) (funext fun i ↦ ?_)).mpr
      ((isProductCone_iff_exhibitsProduct fun i : ULift.{u} (Fin 2) ↦ (a i.down).map T).2 this)
    obtain ⟨i⟩ := i
    refine Eq.trans ?_ (HigherAlgebra.Quasicategories.yonedaEquiv_symm_edge_map _ _).symm
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · exact ((SSet.yonedaEquiv_symm_comp _ _).trans
          (HigherToposTheory.yonedaEquiv_symm_id_edge c)).symm
      · exact (Equiv.symm_apply_apply SSet.yonedaEquiv t_d).symm.trans
          (SSet.yonedaEquiv_symm_comp ac.edge (snd _ _)).symm
    · refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · exact (Equiv.symm_apply_apply SSet.yonedaEquiv t_c).symm.trans
          (SSet.yonedaEquiv_symm_comp ad.edge (fst _ _)).symm
      · exact ((SSet.yonedaEquiv_symm_comp _ _).trans
          (HigherToposTheory.yonedaEquiv_symm_id_edge d)).symm
  refine (exhibitsProduct_map_iff hV).1 ?_
  let P := mapHomotopyCategory π
  let x (i : ULift.{u} (Fin 2)) :
      nerveFiber p (.obj 1) ⊗ nerveFiber p (.obj 1) ⟶ nerveFiber p (.obj 1) :=
    ![fst _ _, snd _ _] i.down
  have hobj (b) : (homotopyCategoryToBase p).obj ((mapHomotopyCategory W).obj b) = .obj 2 :=
    have := hm b
    IsHomLift.domain_eq _ (toOne (.obj 2)) (m.app b)
  have hprod (b) : ExhibitsProduct fun i ↦ P.map ((k i).app b) :=
    hπ _ _ _ _ (hobj b) fun i ↦ hk i b
  have hm' (b) : IsIso (P.map (m.app b)) := hπ' _ (hm b)
  have hk' (i : ULift.{u} (Fin 2)) : IsIso (P.map ((k i).app (.mk (w i.down)))) := by
    refine (hprod _).isIso_of_isFinal i fun j hj ↦ ?_
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    fin_cases i <;> fin_cases j
    · exact (hj rfl).elim
    · exact he
    · exact he
    · exact (hj rfl).elim
  have hx (i : ULift.{u} (Fin 2)) : IsIso ((mapHomotopyCategory (x i)).map (homMk (a i.down))) := by
    obtain ⟨i⟩ := i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have : homMk ((a 0).map (fst (nerveFiber p (.obj 1)) (nerveFiber p (.obj 1)))) = 𝟙 _ :=
        (congrArg homMk (Edge.ext rfl)).trans (homMk_id c)
      exact (congrArg (fun k ↦ IsIso k) this).mpr (IsIso.id (HomotopyCategory.mk c))
    · have : homMk ((a 1).map (snd (nerveFiber p (.obj 1)) (nerveFiber p (.obj 1)))) = 𝟙 _ :=
        (congrArg homMk (Edge.ext rfl)).trans (homMk_id d)
      exact (congrArg (fun k ↦ IsIso k) this).mpr (IsIso.id (HomotopyCategory.mk d))
  let j := mapHomotopyCategory (nerveFiberι p (.obj 1))
  let M (b) := asIso (P.map (m.app b))
  refine (hprod (.mk (c, d))).of_iso (M (.mk (c, d))).symm
    (fun i ↦ (asIso (P.map (j.map ((mapHomotopyCategory (x i)).map (homMk (a i.down))))) ≪≫
      (asIso (P.map ((k i).app (.mk (w i.down))))).symm ≪≫
        M (.mk (w i.down)))) fun i ↦ ?_
  have h₁ := (k i).naturality (homMk (a i.down))
  have h₂ := m.naturality (homMk (a i.down))
  have h₁' := (P.map_comp _ _).symm.trans ((congrArg P.map h₁).trans (P.map_comp _ _))
  have h₂' := (P.map_comp _ _).symm.trans ((congrArg P.map h₂).trans (P.map_comp _ _))
  simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom]
  refine (Iso.eq_inv_comp (M _)).2 (h₂'.symm.trans ?_)
  refine ((IsIso.eq_comp_inv _).2 h₁' =≫ _).trans ?_
  simp only [Category.assoc]
  rfl

end HigherAlgebra.Operad
