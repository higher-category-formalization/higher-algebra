module

public import Mathlib.Algebra.Category.MonCat.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.SingleObj

@[expose] public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Construction 4.1.2.4 (The Milnor Construction), p. 461.

To each monoid `M` we associate the one-object category `SingleObj M` (Remark 4.1.2.3) and its
nerve `B(M) := nerve (SingleObj M)`. Because `SingleObj` uses function-composition order
(`f ≫ g = g * f`), a `2`-simplex `t` of `B(M)` with consecutive edges `(a, b)` has middle face
`d₁(t) = b * a`.

The Milnor construction satisfies:
* `B : MonCat ⥤ SSet` is a fully faithful embedding (`B.Full ∧ B.Faithful`).
* For every monoid `M` and `n : ℕ`, sending an `n`-simplex of `B(M)` to its `n`-tuple of
  consecutive edges `(0 ⟶ 1, …, n - 1 ⟶ n)` is a bijection `(B.obj M) _⦋n⦌ ≃ (Fin n → M)`.
* A simplicial set `X` is isomorphic to `B(M)` for some monoid `M` if and only if for every
  `n : ℕ`, the Segal map `X([n]) → X({0, 1}) × ⋯ × X({n - 1, n}) = (Fin n → X([1]))` is a
  bijection.
* Whenever all Segal maps of `X` are bijective, `X([1])` carries a monoid structure whose unit is
  the image of the degeneracy `s₀ : X([0]) → X([1])`, whose multiplication satisfies
  `d₁(t) = segal(t)(1) * segal(t)(0)` on every `2`-simplex `t : X([2])` (matching `SingleObj`
  composition), and for which `X ≅ B(X([1]))`. -/
def milnorConstruction : Prop :=
  let B : MonCat.{u} ⥤ SSet.{u} :=
    { obj := fun M ↦ nerve (SingleObj M)
      map := fun f ↦ nerveMap (SingleObj.mapHom _ _ f.hom)
      map_id := fun M ↦ by
        change nerveMap (SingleObj.mapHom M M (MonoidHom.id M)) = 𝟙 _
        rw [SingleObj.mapHom_id]
        exact nerveFunctor.map_id (Cat.of (SingleObj M))
      map_comp := fun f g ↦ by
        change nerveMap (SingleObj.mapHom _ _ (g.hom.comp f.hom)) = _
        rw [SingleObj.mapHom_comp]
        rfl }
  let edgeIncl (n : ℕ) (i : Fin n) : ⦋1⦌ ⟶ ⦋n⦌ :=
    SimplexCategory.Hom.mk ⟨fun j ↦ if j = 0 then i.castSucc else i.succ, by
      intro a b h
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact Fin.castSucc_le_succ i
      · exact (Nat.not_succ_le_zero 0 h).elim
      · exact le_rfl⟩
  let segal (X : SSet.{u}) (n : ℕ) : X _⦋n⦌ → (Fin n → X _⦋1⦌) :=
    fun x i ↦ X.map (edgeIncl n i).op x
  let nerveTuple (M : MonCat.{u}) (n : ℕ) : (B.obj M) _⦋n⦌ → (Fin n → M) :=
    fun x i ↦ x.map (homOfLE (Fin.castSucc_le_succ i))
  B.Full ∧ B.Faithful ∧
  (∀ (M : MonCat.{u}) (n : ℕ), Function.Bijective (nerveTuple M n)) ∧
  (∀ X : SSet.{u},
    (∃ M : MonCat.{u}, Nonempty (X ≅ B.obj M)) ↔ ∀ n : ℕ, Function.Bijective (segal X n)) ∧
  (∀ X : SSet.{u}, (∀ n : ℕ, Function.Bijective (segal X n)) →
    ∃ inst : Monoid (X _⦋1⦌),
      (∀ x₀ : X _⦋0⦌, X.map (SimplexCategory.σ (0 : Fin 1)).op x₀ = inst.one) ∧
      (∀ t : X _⦋2⦌, X.map (SimplexCategory.δ (1 : Fin 3)).op t =
        inst.mul (segal X 2 t 1) (segal X 2 t 0)) ∧
      letI := inst
      Nonempty (X ≅ B.obj (MonCat.of (X _⦋1⦌))))

end HASpec
