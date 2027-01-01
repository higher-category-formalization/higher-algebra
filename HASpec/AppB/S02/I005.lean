module

public import HASpec.AppB.S00.I020
public import HASpec.AppB.S01.I008
public import HigherToposTheory.Chapter1.LeftQuillenBifunctors
public import HigherToposTheory.Chapter3.CartesianPushoutProducts

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open HigherToposTheory (IsLeftQuillenProductBifunctor MarkedSSet MarkedSSetOver simplicialLeftCone)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark B.2.5 (p. 1487). For two categorical patterns, the Cartesian
product of marked simplicial sets over the two bases is a left Quillen bifunctor to the
marked slice for the product pattern of B.1.8. In particular, for cofibrations
`f : X ⟶ X'` and `g : Y ⟶ Y'`, the map from the pushout of `X' × Y` and `X × Y'`
under `X × Y` to `X' × Y'` is a cofibration and is trivial if either input is trivial.

The three model structures are selected from B.0.20, with its small indexing convention.
B.1.8 supplies the pattern conditions for the componentwise edges, componentwise triangles
and the two families of cones with one coordinate fixed. The bifunctor restricts the
marked exterior product along these markings, using the canonical comparison from the
chosen Cartesian tensor of the bases to their binary product. -/
def categoricalPatternProductLeftQuillen : Prop :=
  let isPattern {S : SSet.{u}} (M : Set ((Δ[1] : SSet.{u}) ⟶ S))
      (T : Set ((Δ[2] : SSet.{u}) ⟶ S)) {A : Type u}
      (K : A → SSet.{u}) (p : ∀ a, simplicialLeftCone (K a) ⟶ S) : Prop :=
    (∀ e, SSet.yonedaEquiv e ∈ S.degenerate 1 → e ∈ M) ∧
    (∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T) ∧
    ∀ a, (∀ e, e ≫ p a ∈ M) ∧ ∀ σ, σ ≫ p a ∈ T
  let over {S : SSet.{u}} (M : Set ((Δ[1] : SSet.{u}) ⟶ S)) :
      ObjectProperty (MarkedSSetOver S) :=
    fun X ↦ ∀ e ∈ X.left.marked, e ≫ X.hom.hom ∈ M
  ∀ (models : categoricalPatternModelStructure.{u}) (product : categoricalPatternProduct.{u, u, u})
    (S S' : SSet.{u})
    (M : Set ((Δ[1] : SSet.{u}) ⟶ S)) (T : Set ((Δ[2] : SSet.{u}) ⟶ S))
    (A : Type u) (K : A → SSet.{u}) (p : ∀ a, simplicialLeftCone (K a) ⟶ S)
    (M' : Set ((Δ[1] : SSet.{u}) ⟶ S')) (T' : Set ((Δ[2] : SSet.{u}) ⟶ S'))
    (B : Type u) (L : B → SSet.{u}) (q : ∀ b, simplicialLeftCone (L b) ⟶ S')
    (hP : isPattern M T K p) (hP' : isPattern M' T' L q),
    let edges : Set ((Δ[1] : SSet.{u}) ⟶ S ⨯ S') :=
      {e | e ≫ prod.fst ∈ M ∧ e ≫ prod.snd ∈ M'}
    let triangles : Set ((Δ[2] : SSet.{u}) ⟶ S ⨯ S') :=
      {σ | σ ≫ prod.fst ∈ T ∧ σ ≫ prod.snd ∈ T'}
    let I := (A × S' _⦋0⦌) ⊕ (S _⦋0⦌ × B)
    let shape : I → SSet.{u} := Sum.elim (fun a ↦ K a.1) (fun b ↦ L b.2)
    let diagram : ∀ i : I, simplicialLeftCone (shape i) ⟶ S ⨯ S' := fun i ↦ match i with
      | .inl (a, s') => prod.lift (p a) (SSet.const s')
      | .inr (s, b) => prod.lift (SSet.const s) (q b)
    let hProd : isPattern edges triangles shape diagram :=
      product S S' M T A K p M' T' B L q hP hP'
    letI := (models S M T A K p hP).choose
    letI := (models S' M' T' B L q hP').choose
    letI := (models (S ⨯ S') edges triangles I shape diagram hProd).choose
    let comparison : S ⊗ S' ⟶ S ⨯ S' := prod.lift (fst S S') (snd S S')
    let exterior := (over M).ι.prod (over M').ι ⋙
      Functor.uncurry.obj (MarkedSSet.exteriorProductBifunctor S S') ⋙
      Over.map (MarkedSSet.sharp.map comparison)
    let F := (over edges).lift exterior (by
      intro X e he
      change (Δ[1] : SSet.{u}) ⟶ (X.1.obj.left.obj ⊗ X.2.obj.left.obj) at e
      obtain ⟨h₁, h₂⟩ := (MarkedSSet.mem_tensorObj_marked_iff X.1.obj.left X.2.obj.left e).1 he
      let f : X.1.obj.left.obj ⟶ S := X.1.obj.hom.hom
      let g : X.2.obj.left.obj ⟶ S' := X.2.obj.hom.hom
      change (e ≫ ((f ⊗ₘ g) ≫ comparison) ≫ prod.fst ∈ M) ∧
        (e ≫ ((f ⊗ₘ g) ≫ comparison) ≫ prod.snd ∈ M')
      constructor
      · rw [Category.assoc (f ⊗ₘ g), prod.lift_fst, tensorHom_fst, ← Category.assoc]
        exact X.1.property _ h₁
      · rw [Category.assoc (f ⊗ₘ g), prod.lift_snd, tensorHom_snd, ← Category.assoc]
        exact X.2.property _ h₂)
    IsLeftQuillenProductBifunctor.{u} F

end HASpec
