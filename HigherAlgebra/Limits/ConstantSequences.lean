module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# Sequences of isomorphisms

A sequence `X 0 ⟶ X 1 ⟶ X 2 ⟶ ...` of isomorphisms is constant from `0` on
(`isEventuallyConstantFrom_ofSequence`). So it has a colimit, and all maps to a colimit are
isomorphisms. An object `Y` with a compatible family of maps `X n ⟶ Y` is a colimit too if the first
map is an isomorphism (`existsUnique_iso_of_isIso`).
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HigherAlgebra.Limits

variable {A : Type*} [Category* A]

/-- A sequence of isomorphisms is constant from `0` on. -/
theorem isEventuallyConstantFrom_ofSequence {X : ℕ → A} (f : ∀ n, X n ⟶ X (n + 1))
    (hf : ∀ n, IsIso (f n)) : (Functor.ofSequence f).IsEventuallyConstantFrom 0 := by
  intro n φ
  obtain rfl : φ = homOfLE n.zero_le := Subsingleton.elim _ _
  induction n with
  | zero => exact (Functor.ofSequence f).map_id 0 ▸ inferInstance
  | succ n ih =>
    have h : IsIso ((Functor.ofSequence f).map (homOfLE n.le_succ)) :=
      (Functor.ofSequence_map_homOfLE_succ f n).symm ▸ hf n
    rw [← homOfLE_comp n.zero_le n.le_succ, Functor.map_comp]
    exact IsIso.comp_isIso' ih h

/-- Let `c` be a colimit of a sequence of isomorphisms, and let `g` be a compatible family of maps
from the sequence to `Y` whose first map is an isomorphism. Then there is exactly one isomorphism
from `Y` to the point of `c` that is compatible with the maps. -/
theorem existsUnique_iso_of_isIso {X : ℕ → A} {f : ∀ n, X n ⟶ X (n + 1)} (hf : ∀ n, IsIso (f n))
    {c : Cocone (Functor.ofSequence f)} (hc : IsColimit c) {Y : A} (g : ∀ n, X n ⟶ Y)
    (hg : ∀ n, f n ≫ g (n + 1) = g n) (hg₀ : IsIso (g 0)) :
    ∃! i : Y ≅ c.pt, ∀ n, g n ≫ i.hom = c.ι.app n := by
  let d : Cocone (Functor.ofSequence f) :=
    { pt := Y
      ι := NatTrans.ofSequence g fun n ↦
        ((congrArg (· ≫ g (n + 1)) (Functor.ofSequence_map_homOfLE_succ f n)).trans (hg n)).trans
          (Category.comp_id _).symm }
  have : IsIso (d.ι.app 0) := hg₀
  have hd : IsColimit d := (isEventuallyConstantFrom_ofSequence f hf).isColimitOfIsIso d
  exact ⟨hd.coconePointUniqueUpToIso hc, fun n ↦ hd.comp_coconePointUniqueUpToIso_hom hc n,
    fun _ hi ↦ Iso.ext (hd.hom_ext fun n ↦
      (hi n).trans (hd.comp_coconePointUniqueUpToIso_hom hc n).symm)⟩

end HigherAlgebra.Limits
