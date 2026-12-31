module

public import HigherAlgebra.Stable.HomotopyObjectFunctors
import HigherAlgebra.Stable.TriangulatedTStructure

/-!
# The homotopy objects of a fiber sequence

Let `a ⟶ x ⟶ b` be a fiber sequence in a stable quasicategory with a t-structure. It gives a long
exact sequence of homotopy objects. So the map `π n a ⟶ π n x` is an isomorphism if `π n b` and
`π (n + 1) b` are zero.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (mapHomotopyCategory Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe v w

namespace HigherAlgebra.Stable

variable {C : SSet.{max w v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C} {A : Type w} [Category.{v} A]
  {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v})}
  {e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A}
  [HasShift C.HomotopyCategory ℤ] [Abelian A] [Preadditive C.HomotopyCategory]
  [HasZeroObject C.HomotopyCategory]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory]
  {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅ mapHomotopyCategory (suspension σ)}
  [(heartFunctor π₀ e).IsHomological]

/-- The first map of a fiber sequence is an isomorphism on `π n` if `π n` and `π (n + 1)` of the
last term are zero. This generalizes `IsDoubleTruncation.isIso_heartFunctor_map`, where the last
term lies in degrees `≥ m` for some `m > n + 1`. -/
theorem HasFiberSequence.isIso_homotopyObjectFunctor_map_left (hC : IsStable C)
    (hσ : IsSuspensionSection σ)
    (H : IsSuspensionTriangulation σ ι) {a x b : C _⦋0⦌} {f : Edge a x} {g : Edge x b}
    (hfg : HasFiberSequence f g) {n : ℤ} (h₁ : IsZero ((homotopyObjectFunctor π₀ e n).obj (mk b)))
    (h₂ : IsZero ((homotopyObjectFunctor π₀ e (n + 1)).obj (mk b))) :
    IsIso ((homotopyObjectFunctor π₀ e n).map (homMk f)) := by
  obtain ⟨δ, hT⟩ := (H.exists_distinguished_iff hC hσ _ _).2 ⟨f, g, hfg, rfl, rfl⟩
  let : (heartFunctor π₀ e).ShiftSequence ℤ := .tautological _ _
  have e₁ : Epi (((heartFunctor π₀ e).shift (-n)).map (homMk f)) :=
    ((heartFunctor π₀ e).homologySequence_epi_shift_map_mor₁_iff _ hT (-n)).2 (h₁.eq_of_tgt _ _)
  have e₂ : Mono (((heartFunctor π₀ e).shift (-n)).map (homMk f)) :=
    ((heartFunctor π₀ e).homologySequence_mono_shift_map_mor₁_iff _ hT (-(n + 1)) (-n)
      (by omega)).2 (h₂.eq_of_src _ _)
  exact isIso_of_mono_of_epi (((heartFunctor π₀ e).shift (-n)).map (homMk f))

end HigherAlgebra.Stable
