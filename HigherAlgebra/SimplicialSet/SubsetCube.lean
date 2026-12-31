module

public import HigherAlgebra.SimplicialSet.Cube
public import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# The cube of subsets

The nerve of the partially ordered set of subsets of `S` is a cube with one coordinate for each
element of `S`. The coordinate of `s` is `1` on the subsets that contain `s` and `0` on the others
(`subsetCoordinate`). A map to this nerve is the same as a family of maps to the interval
(`subsetMap`, `hom_ext_subsetCoordinate`). For a set with `n` elements the nerve is therefore
isomorphic to the product of `n` intervals (`nerveSetIso`). The empty set becomes the first vertex
and the whole set the last vertex, so they are a left and a right cone point.
-/

public section

open CategoryTheory Limits Opposite HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet

noncomputable section

variable {S : Type u} {K : SSet.{u}}

/-- The map to the nerve of the subsets of `S` with given coordinates. -/
@[expose] def subsetMap (f : S → (K ⟶ (Δ[1] : SSet.{u}))) : K ⟶ nerve (Set S) where
  app d := TypeCat.ofHom fun x ↦ Monotone.functor
    (f := fun i ↦ {s | SSet.stdSimplex.objEquiv ((f s).app d x) i = 1}) fun i j h s hs ↦
      le_antisymm (Fin.le_last _)
        (hs.symm.le.trans ((SSet.stdSimplex.objEquiv ((f s).app d x)).toOrderHom.monotone h))
  naturality d d' g := by
    apply ConcreteCategory.hom_ext
    intro x
    refine CategoryTheory.Functor.ext (C := Fin (d'.unop.len + 1)) (D := Set S) (fun i ↦ ?_)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
    refine Set.ext fun s ↦ ?_
    change SSet.stdSimplex.objEquiv ((f s).app d' (K.map g x)) i = 1 ↔ _
    rw [NatTrans.naturality_apply]
    rfl

open Classical in
/-- The coordinate of `s`, which is `1` on the subsets that contain `s` and `0` on the others. This
generalizes `HigherToposTheory.RealizedBooleanCube.projection`, which is the case
`S = ULift (Fin d)`. -/
def subsetCoordinate (s : S) : nerve (Set S) ⟶ (Δ[1] : SSet.{u}) :=
  nerveMap (Monotone.functor (f := fun T : Set S ↦ (⟨if s ∈ T then 1 else 0⟩ : ULift.{u} (Fin 2)))
    fun T T' h ↦ by
      by_cases hs : s ∈ T
      · simp [hs, h hs]
      · simp [hs]) ≫ (SSet.stdSimplex.isoNerve 1).inv

open Classical in
private theorem subsetCoordinate_app (s : S) (T : Set S) :
    (subsetCoordinate s).app (op ⦋0⦌) (nerveVertex T) =
      SSet.stdSimplex.obj₀Equiv.symm (if s ∈ T then 1 else 0) := by
  apply ((SSet.stdSimplex.isoNerve 1).app (op ⦋0⦌)).toEquiv.injective
  exact (ConcreteCategory.congr_hom
    (((SSet.stdSimplex.isoNerve.{u} 1).app (op ⦋0⦌)).inv_hom_id) _).trans
      (ComposableArrows.ext₀ rfl)

/-- The coordinate of `s` is `1` on the subsets that contain `s`. -/
theorem subsetCoordinate_app_of_mem {s : S} {T : Set S} (h : s ∈ T) :
    (subsetCoordinate s).app (op ⦋0⦌) (nerveVertex T) = SSet.stdSimplex.obj₀Equiv.symm 1 := by
  rw [subsetCoordinate_app, ite_eq_left h]

/-- The coordinate of `s` is `0` on the subsets that do not contain `s`. -/
theorem subsetCoordinate_app_of_notMem {s : S} {T : Set S} (h : s ∉ T) :
    (subsetCoordinate s).app (op ⦋0⦌) (nerveVertex T) = SSet.stdSimplex.obj₀Equiv.symm 0 := by
  rw [subsetCoordinate_app, ite_eq_right h]

/-- The coordinates of `subsetMap f` are the given maps. -/
theorem subsetMap_comp_subsetCoordinate (f : S → (K ⟶ (Δ[1] : SSet.{u}))) (s : S) :
    subsetMap f ≫ subsetCoordinate s = f s := by
  classical
  apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
  intro x
  obtain ⟨T, hT⟩ := nerveVertex_surjective ((subsetMap f).app (op ⦋0⦌) x)
  have hm : s ∈ T ↔ SSet.stdSimplex.objEquiv ((f s).app (op ⦋0⦌) x) 0 = 1 := by
    have : _ = T := congrArg (fun z : ComposableArrows (Set S) 0 ↦ z.obj 0) hT.symm
    rw [← this]
    rfl
  refine (congrArg ((subsetCoordinate s).app (op ⦋0⦌)) hT.symm).trans ?_
  obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective ((f s).app (op ⦋0⦌) x)
  rw [subsetCoordinate_app, ← hi]
  rw [← hi] at hm
  refine congrArg _ ?_
  have hm' : s ∈ T ↔ i = 1 := hm
  fin_cases i <;> simp [hm']

/-- Two maps to the nerve of the subsets of `S` are equal if they have the same coordinates. -/
theorem hom_ext_subsetCoordinate {f g : K ⟶ nerve (Set S)}
    (h : ∀ s, f ≫ subsetCoordinate s = g ≫ subsetCoordinate s) : f = g := by
  classical
  apply nerve_poset_hom_ext
  intro x
  obtain ⟨T, hT⟩ := nerveVertex_surjective (f.app (op ⦋0⦌) x)
  obtain ⟨T', hT'⟩ := nerveVertex_surjective (g.app (op ⦋0⦌) x)
  rw [← hT, ← hT']
  refine congrArg _ (Set.ext fun s ↦ ?_)
  have k := ConcreteCategory.congr_hom (NatTrans.congr_app (h s) (op ⦋0⦌)) x
  replace k : (subsetCoordinate s).app (op ⦋0⦌) (f.app (op ⦋0⦌) x) =
    (subsetCoordinate s).app (op ⦋0⦌) (g.app (op ⦋0⦌) x) := k
  rw [← hT, ← hT', subsetCoordinate_app, subsetCoordinate_app] at k
  have := SSet.stdSimplex.obj₀Equiv.symm.injective k
  by_cases h₁ : s ∈ T <;> by_cases h₂ : s ∈ T' <;> simp_all

/-- The nerve of the subsets of a set with `n` elements is the cube of dimension `n`. -/
def nerveSetIso {n : ℕ} (e : Fin n ≃ S) : nerve (Set S) ≅ cube.{u} n where
  hom := Pi.lift fun i ↦ subsetCoordinate (e i)
  inv := subsetMap fun s ↦ Pi.π _ (e.symm s)
  hom_inv_id := hom_ext_subsetCoordinate fun s ↦ by
    rw [Category.assoc, subsetMap_comp_subsetCoordinate, Pi.lift_comp_π, Equiv.apply_symm_apply,
      Category.id_comp]
  inv_hom_id := Pi.hom_ext _ _ fun i ↦ by
    rw [Category.assoc, Pi.lift_comp_π, subsetMap_comp_subsetCoordinate, Equiv.symm_apply_apply,
      Category.id_comp]

/-- The empty subset is the first vertex of the cube. -/
theorem const_empty_comp_nerveSetIso_hom {n : ℕ} (e : Fin n ≃ S) :
    SSet.const (nerveVertex (∅ : Set S)) ≫ (nerveSetIso e).hom = cubeVertex n 0 :=
  Pi.hom_ext _ _ fun i ↦ by
    rw [nerveSetIso, cubeVertex, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, SSet.const_comp,
      subsetCoordinate_app_of_notMem (Set.notMem_empty _)]

/-- The whole set is the last vertex of the cube. -/
theorem const_univ_comp_nerveSetIso_hom {n : ℕ} (e : Fin n ≃ S) :
    SSet.const (nerveVertex (Set.univ : Set S)) ≫ (nerveSetIso e).hom = cubeVertex n 1 :=
  Pi.hom_ext _ _ fun i ↦ by
    rw [nerveSetIso, cubeVertex, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, SSet.const_comp,
      subsetCoordinate_app_of_mem (Set.mem_univ _)]

/-- The empty subset is a left cone point of the nerve of the subsets of a finite set. -/
theorem isLeftConePoint_empty (S : Type u) [Finite S] :
    IsLeftConePoint (SSet.const (nerveVertex (∅ : Set S)) : (Δ[0] : SSet.{u}) ⟶ _) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  have h := (isLeftConePoint_cubeVertex.{u} n).comp_iso (nerveSetIso e.symm).symm
  rwa [← const_empty_comp_nerveSetIso_hom e.symm, Iso.symm_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id] at h

/-- The whole set is a right cone point of the nerve of the subsets of a finite set. -/
theorem isRightConePoint_univ (S : Type u) [Finite S] :
    IsRightConePoint (SSet.const (nerveVertex (Set.univ : Set S)) : (Δ[0] : SSet.{u}) ⟶ _) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  have h := (isRightConePoint_cubeVertex.{u} n).comp_iso (nerveSetIso e.symm).symm
  rwa [← const_univ_comp_nerveSetIso_hom e.symm, Iso.symm_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id] at h

end

end HigherAlgebra.SimplicialSet
