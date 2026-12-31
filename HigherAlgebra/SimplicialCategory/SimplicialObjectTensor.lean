module

public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
# Tensors of simplicial objects with simplicial sets

Let `P` be a simplicial object of a category `B` and let `K` be a simplicial set. A tensor of `P`
with `K` is a simplicial object whose object of `n`-simplices is the coproduct of copies of
`P _⦋n⦌`, one for each `n`-simplex of `K`. The operators act on `K` and on `P`. We prove that maps
from a tensor to `P'` correspond to maps from `K` to the simplicial set of maps from `P` to `P'`.
If `B` has finite coproducts, then a tensor exists for each simplicial set `K` with finitely many
simplices in each dimension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe w v u

namespace HigherAlgebra

variable {B : Type u} [Category.{v} B] {K : SSet.{w}} {P X : SimplicialObject B}

/-- The simplicial object `X` with the maps `ι` is a tensor of `P` with the simplicial set `K`. -/
structure IsSimplicialTensor (ι : ∀ n : ℕ, K _⦋n⦌ → (P _⦋n⦌ ⟶ X _⦋n⦌)) : Prop where
  /-- In each dimension, `X` is the coproduct of copies of `P`. -/
  isColimit (n : ℕ) : Nonempty (IsColimit (Cofan.mk (X _⦋n⦌) (ι n)))
  /-- The inclusions are compatible with the operators. -/
  naturality (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (x : K _⦋n⦌) :
    P.map α.op ≫ ι m (K.map α.op x) = ι n x ≫ X.map α.op

namespace IsSimplicialTensor

variable {ι : ∀ n : ℕ, K _⦋n⦌ → (P _⦋n⦌ ⟶ X _⦋n⦌)} (h : IsSimplicialTensor ι)
include h

/-- Maps from a tensor are determined on the summands. -/
theorem hom_ext {n : ℕ} {Z : B} {f g : X _⦋n⦌ ⟶ Z} (H : ∀ x, ι n x ≫ f = ι n x ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (h.isColimit n).some _ _ H

/-- The map from a tensor with given values on the summands. -/
noncomputable def desc {n : ℕ} {Z : B} (f : K _⦋n⦌ → (P _⦋n⦌ ⟶ Z)) : X _⦋n⦌ ⟶ Z :=
  Cofan.IsColimit.desc (h.isColimit n).some f

/-- The map `desc f` has the values `f` on the summands. -/
@[reassoc]
theorem ι_desc {n : ℕ} {Z : B} (f : K _⦋n⦌ → (P _⦋n⦌ ⟶ Z)) (x : K _⦋n⦌) :
    ι n x ≫ h.desc f = f x :=
  Cofan.IsColimit.fac (h.isColimit n).some f x

/-- Natural families of maps `P ⟶ P'` indexed by the simplices of `K` correspond to maps from the
tensor of `P` with `K` to `P'`. -/
noncomputable def homObjEquiv (P' : SimplicialObject B) : Functor.HomObj P P' K ≃ (X ⟶ P') where
  toFun φ :=
    { app := fun Δ => h.desc (n := Δ.unop.len) fun x => φ.app Δ x
      naturality := by
        rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ ⟨α⟩
        refine h.hom_ext fun x => ?_
        refine (reassoc_of% (h.naturality m n α x).symm) _ |>.trans ?_
        refine (congrArg (_ ≫ ·) (h.ι_desc _ _)).trans ?_
        refine (φ.naturality (c := op ⦋n⦌) α.op x).trans ?_
        exact (h.ι_desc_assoc (fun x => φ.app (op ⦋n⦌) x) x _).symm }
  invFun g :=
    { app := fun Δ x => ι Δ.unop.len x ≫ g.app Δ
      naturality := by
        rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ ⟨α⟩ x
        refine (reassoc_of% (h.naturality m n α x)) _ |>.trans ?_
        exact (congrArg (_ ≫ ·) (g.naturality α.op)).trans (Category.assoc _ _ _).symm }
  left_inv φ := Functor.HomObj.ext (funext₂ fun _ _ => h.ι_desc _ _)
  right_inv g := NatTrans.ext (funext fun _ => h.hom_ext fun _ => h.ι_desc _ _)

/-- The map of a natural family on the summand of a simplex. -/
theorem ι_homObjEquiv (P' : SimplicialObject B) (φ : Functor.HomObj P P' K) (n : ℕ)
    (x : K _⦋n⦌) : ι n x ≫ (h.homObjEquiv P' φ).app (op ⦋n⦌) = φ.app (op ⦋n⦌) x :=
  h.ι_desc _ _

end IsSimplicialTensor

/-- Tensors with simplicial sets that have finitely many simplices in each dimension exist. -/
theorem exists_isSimplicialTensor [HasFiniteCoproducts B] [∀ n, Finite (K _⦋n⦌)]
    (P : SimplicialObject B) :
    ∃ (X : SimplicialObject B) (ι : ∀ n : ℕ, K _⦋n⦌ → (P _⦋n⦌ ⟶ X _⦋n⦌)), IsSimplicialTensor ι := by
  have (Δ : SimplexCategoryᵒᵖ) : Finite (K.obj Δ) := inferInstanceAs (Finite (K _⦋Δ.unop.len⦌))
  have (Δ : SimplexCategoryᵒᵖ) : HasCoproductsOfShape (K.obj Δ) B :=
    hasColimitsOfShape_discrete B _
  let X : SimplicialObject B :=
    { obj := fun Δ => ∐ fun _ : K.obj Δ => P.obj Δ
      map := fun {_ Δ'} α =>
        Sigma.desc fun x => P.map α ≫ Sigma.ι (fun _ : K.obj Δ' => P.obj Δ') (K.map α x)
      map_id := fun Δ => Sigma.hom_ext _ _ fun x => by simp
      map_comp := fun f g => Sigma.hom_ext _ _ fun x => by simp }
  exact ⟨X, fun n => Sigma.ι fun _ : K _⦋n⦌ => P _⦋n⦌, fun n => ⟨coproductIsCoproduct _⟩,
    fun m n α x => (Sigma.ι_comp_desc
      (fun x => P.map α.op ≫ Sigma.ι (fun _ : K _⦋m⦌ => P _⦋m⦌) (K.map α.op x)) x).symm⟩

end HigherAlgebra
