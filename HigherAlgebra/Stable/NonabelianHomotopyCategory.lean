module

public import HigherAlgebra.Stable.StableQuasicategory
public import Mathlib.CategoryTheory.Abelian.Basic
import HigherAlgebra.DGCategory.Nerve.ChainComplexesStable
import HigherAlgebra.Stable.AdditiveHomotopyCategory
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import Mathlib.Algebra.Category.Grp.Biproducts

/-!
# A stable quasicategory whose homotopy category is not abelian

Let `A` be the category of finite free abelian groups. The differential graded nerve of the chain
complexes in `A` is a stable quasicategory. We prove that its homotopy category is not abelian
(`exists_isStable_isEmpty_abelian`).

Suppose that it is abelian. Then for every map `f` there is a map `g` with `f ≫ g ≫ f = f` in the
homotopy category. We take the multiplication by `2` on the complex with the group `ℤ` in degree
zero. All differentials of this complex are zero, so the equation holds in `A` itself, and there is
an integer `x` with `4 * x = 2`. This is a contradiction.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open HigherAlgebra.DGCategory HigherAlgebra.DGCategory.NerveModel
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.Stable

section Regular

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- Composition in the homotopy category of the differential graded nerve is composition of chain
maps up to homotopy. -/
private theorem homMk_comp_eq_iff {M : (chainComplexDGCategory A).NerveModel}
    [M.toSSet.Quasicategory] {x y z : M.toSSet _⦋0⦌}
    (E : M.toSSet.Edge x y) (E' : M.toSSet.Edge y z) (E'' : M.toSSet.Edge x z) :
    homMk E ≫ homMk E' = homMk E'' ↔
      Nonempty (Homotopy (M.edgeEquivChainMap x y E ≫ M.edgeEquivChainMap y z E')
        (M.edgeEquivChainMap x z E'')) := by
  rw [← exists_d_eq_chainMapEquivZeroCycles_sub_iff, chainMapEquivZeroCycles_comp,
    chainMapEquivZeroCycles_edgeEquivChainMap, chainMapEquivZeroCycles_edgeEquivChainMap,
    chainMapEquivZeroCycles_edgeEquivChainMap, ← nonempty_compStruct_iff]
  exact ⟨compStruct_of_homMk_comp_eq, fun ⟨h⟩ ↦ SSet.HomotopyCategory.homMk_comp_homMk h⟩

/-- If the homotopy category of the differential graded nerve of the chain complexes in `A` is
abelian, then every endomorphism `f` in `A` has a map `g` with `f ≫ g ≫ f = f`. -/
private theorem exists_comp_comp_eq_self_of_chainComplexes [HasFiniteBiproducts A]
    {M : (chainComplexDGCategory A).NerveModel} [M.toSSet.Quasicategory] (hM : IsStable M.toSSet)
    [Abelian M.toSSet.HomotopyCategory] {X : A} (f : X ⟶ X) : ∃ g : X ⟶ X, f ≫ g ≫ f = f := by
  have := hasZeroObject_of_hasFiniteBiproducts A
  let F := HomologicalComplex.single A (ComplexShape.down ℤ) 0
  obtain ⟨x, hx⟩ : ∃ x, M.vertex x = F.obj X := ⟨M.ofObject _, M.vertex_ofObject _⟩
  let i : (M.vertex x).X 0 ≅ X := (HomologicalComplex.eval A _ 0).mapIso (eqToIso hx) ≪≫
    HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 X
  have hd (m n) : (M.vertex x).d m n = 0 := by
    rw [hx]
    exact HomologicalComplex.single_obj_d _ _ _ _ _
  let φ : M.vertex x ⟶ M.vertex x := eqToHom hx ≫ F.map f ≫ eqToHom hx.symm
  have hφ : φ.f 0 = i.hom ≫ f ≫ i.inv := by
    simp [φ, i, F, HomologicalComplex.single_map_f_self]
  let E := (M.edgeEquivChainMap x x).symm φ
  obtain ⟨g, hg⟩ := hM.exists_comp_comp_eq_self (homMk E)
  obtain ⟨E', rfl⟩ : ∃ E' : M.toSSet.Edge x x, homMk E' = g :=
    exists_edge_of_homotopyCategory_hom g
  let E'' := (M.edgeEquivChainMap x x).symm (φ ≫ M.edgeEquivChainMap x x E')
  have h₁ : homMk E ≫ homMk E' = homMk E'' := (homMk_comp_eq_iff _ _ _).2 (by
    simp only [E, E'', Equiv.apply_symm_apply]
    exact ⟨.refl _⟩)
  rw [← Category.assoc, h₁, homMk_comp_eq_iff, nonempty_homotopy_iff_exists_family] at hg
  obtain ⟨h, hh⟩ := hg
  replace hh := hh 0
  simp only [hd, comp_zero, zero_comp, add_zero, E, E'', Equiv.apply_symm_apply] at hh
  replace hh := sub_eq_zero.1 hh.symm
  refine ⟨i.inv ≫ (M.edgeEquivChainMap x x E').f 0 ≫ i.hom, ?_⟩
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hφ] at hh
  rw [← cancel_mono i.inv, ← cancel_epi i.hom]
  simpa using hh

end Regular

/-! ### Finite free abelian groups -/

/-- The free abelian group with `n` generators. -/
private abbrev free (n : ULift.{u} ℕ) : AddCommGrpCat.{u} := .of (ULift.{u} (Fin n.down → ℤ))

/-- The category of finite free abelian groups, with one object for every rank. -/
private abbrev FreeGrp : Type u := InducedCategory AddCommGrpCat.{u} free

private noncomputable def freeAdd (m n : ULift.{u} ℕ) :
    free ⟨m.down + n.down⟩ ≅ free m ⊞ free n :=
  AddEquiv.toAddCommGrpIso (AddEquiv.ulift.trans (AddEquiv.trans
    { __ := (Fin.appendEquiv m.down n.down).symm, map_add' _ _ := rfl }
    (AddEquiv.prodCongr AddEquiv.ulift.symm AddEquiv.ulift.symm))) ≪≫
      (AddCommGrpCat.biprodIsoProd _ _).symm

private instance : HasFiniteBiproducts FreeGrp.{u} := by
  have (m n : FreeGrp.{u}) : HasBinaryBiproduct m n := by
    let i := freeAdd m n
    let b : BinaryBicone m n :=
      { pt := (⟨m.down + n.down⟩ : ULift.{u} ℕ)
        fst := InducedCategory.homMk (i.hom ≫ biprod.fst)
        snd := InducedCategory.homMk (i.hom ≫ biprod.snd)
        inl := InducedCategory.homMk (biprod.inl ≫ i.inv)
        inr := InducedCategory.homMk (biprod.inr ≫ i.inv)
        inl_fst := by ext1; simp
        inl_snd := by ext1; simp; rfl
        inr_fst := by ext1; simp; rfl
        inr_snd := by ext1; simp }
    refine .mk ⟨b, isBinaryBilimitOfTotal b (InducedCategory.hom_ext ?_)⟩
    have h : (i.hom ≫ biprod.fst) ≫ biprod.inl ≫ i.inv + (i.hom ≫ biprod.snd) ≫ biprod.inr ≫ i.inv =
        i.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ i.inv := by
      simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp]
    exact h.trans (by rw [biprod.total, Category.id_comp, i.hom_inv_id]; rfl)
  have : HasZeroObject FreeGrp.{u} := by
    refine ⟨(⟨0⟩ : ULift.{u} ℕ), (IsZero.iff_id_eq_zero _).2 (InducedCategory.hom_ext ?_)⟩
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ULift.ext (funext fun i ↦ i.elim0))
  have : HasBinaryBiproducts FreeGrp.{u} := ⟨inferInstance⟩
  have : HasTerminal FreeGrp.{u} := HasZeroObject.hasTerminal
  have := hasFiniteProducts_of_has_binary_and_terminal (C := FreeGrp.{u})
  exact .of_hasFiniteProducts

/-- In every universe there is a stable quasicategory whose homotopy category is not abelian. -/
theorem exists_isStable_isEmpty_abelian : ∃ (C : SSet.{u}) (_ : C.Quasicategory),
    IsStable C ∧ IsEmpty (Abelian C.HomotopyCategory) := by
  let M := (chainComplexDGCategory FreeGrp.{u}).nerveModel
  obtain ⟨hq, hM⟩ := quasicategory_and_isStable_of_chainComplexes M
  refine ⟨M.toSSet, hq, hM, ⟨fun _ ↦ ?_⟩⟩
  let X : FreeGrp.{u} := (⟨1⟩ : ULift.{u} ℕ)
  obtain ⟨g, hg⟩ := exists_comp_comp_eq_self_of_chainComplexes hM (𝟙 X + 𝟙 X)
  have h : (g + g) + (g + g) = 𝟙 X + 𝟙 X := by
    rw [← hg]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id]
  have h' := congrArg (fun a : X ⟶ X ↦ (a.hom.hom ⟨fun _ ↦ 1⟩).down 0) h
  change ((g.hom.hom ⟨fun _ ↦ 1⟩).down 0 + (g.hom.hom ⟨fun _ ↦ 1⟩).down 0) +
    ((g.hom.hom ⟨fun _ ↦ 1⟩).down 0 + (g.hom.hom ⟨fun _ ↦ 1⟩).down 0) = (1 : ℤ) + 1 at h'
  omega

end HigherAlgebra.Stable
