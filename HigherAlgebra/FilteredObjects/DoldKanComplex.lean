module

public import HigherAlgebra.DoldKan.LatchingObjects
public import HigherAlgebra.DoldKan.SuspendedComplexes
public import HigherAlgebra.FilteredObjects.LayerComparison
public import HigherAlgebra.GappedObjects.Families
public import HigherAlgebra.Pointed.DistinguishedTriangles
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
import HigherAlgebra.DoldKan.LastFace
import HigherAlgebra.DoldKan.QuasiInverse
import HigherAlgebra.FilteredObjects.LayerBoundary

/-!
# The layers of the skeletal filtration and the Dold-Kan complex

A simplicial object `X` of a stable quasicategory `C` has two chain complexes in the homotopy
category of `C`. The first one corresponds to `X` under the Dold-Kan correspondence. The second one
consists of the layers of the skeletal filtration of `X`, where the layer in degree `n` is shifted
by `-n`. We show that the two complexes are isomorphic (`exists_iso_of_isLayerComparison`).

The isomorphism in degree `n` comes from the comparison of the layer with the `n`-fold suspension of
the summand of `X_n` that does not come from degeneracies. The boundary map of the layers
corresponds to the last face of `X`. On a section that is killed by all other faces, the last face
is `(-1)^(n + 1)` times the differential of the Dold-Kan complex. So the comparison maps have to be
changed by a sign.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open AlgebraicTopology.DoldKan (Γ₀)
open HigherAlgebra.DoldKan HigherAlgebra.GappedObjects HigherAlgebra.Homology HigherAlgebra.Nerve
open HigherAlgebra.Pointed HigherAlgebra.Stable
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.FilteredObjects

variable {C : SSet.{u}} [C.Quasicategory] {X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C}
  {F : smallNerve.{u} strictPairs.FullSubcategory ⟶ C}
  {G : smallNerve.{u} (OrderedPairs ℕ) ⟶ C}
  {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

/-- Let `X` be a simplicial object of a stable quasicategory, and let `K` be the chain complex with
`Γ₀ K ≅ X` in the homotopy category. Let `F` be strictly associated to `X`, and let `G` be a gapped
object with the first row `n ↦ F(n, [-1])`. Let `K'` be the chain complex of the layers
`G(n, n + 1)`. The layer comparisons `κ n` give isomorphisms from `K'_n` to `K_n`. They are
compatible with the differentials up to the sign `(-1)^(n + 1)`. If we multiply them by
`(-1)^(n (n + 1) / 2)`, then they are an isomorphism of chain complexes. -/
theorem exists_iso_of_isLayerComparison [Preadditive C.HomotopyCategory]
    [HasFiniteBiproducts C.HomotopyCategory] (hC : IsStable C) (hs : IsSuspensionSection s)
    (hF : IsStrictlyAssociated X F) (hG : IsGappedSequence G)
    (h : smallNerveMap firstRow ≫ G = smallNerveMap strictRow ≫ F)
    {K : ChainComplex C.HomotopyCategory ℕ} (φ : Γ₀.obj K ≅ homotopySimplicialObject X)
    {L : C.HomotopyCategory ⥤ C.HomotopyCategory}
    (η : 𝟭 C.HomotopyCategory ≅ mapHomotopyCategory (suspension s) ⋙ L) {y : ℕ → C _⦋0⦌}
    {δ : ∀ n, mk (y (n + 1)) ⟶ (mapHomotopyCategory (suspension s)).obj (mk (y n))}
    (hδ : ∀ n, IsBoundaryMap (y n) (gapSquare G n.le_succ (n + 1).le_succ) (s.app _ (y n))
      (S := (suspension s).app _ (y n)) (δ n))
    {κ : ∀ n, mk (y n) ⟶ (functorPower (mapHomotopyCategory (suspension s)) n).obj (K.X n)}
    (hκ : ∀ n, IsLayerComparison s F n (gapSquare G n.zero_le n.le_succ)
      (φ.inv.app (op ⦋n⦌) ≫ (AlgebraicTopology.DoldKan.Γ₀.splitting K).πSummand
        (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌))) (κ n))
    {K' : ChainComplex C.HomotopyCategory ℕ}
    (e : ∀ n, K'.X n ≅ (endofunctorPow L n).obj (mk (y n)))
    (he : ∀ n, K'.d (n + 1) n ≫ (e n).hom = (e (n + 1)).hom ≫
      (endofunctorPow L (n + 1)).map (δ n) ≫ (endofunctorPow L n).map (η.inv.app (mk (y n)))) :
    (∀ n, IsIso ((e n).hom ≫ desuspend η (κ n))) ∧
      (∀ n, K'.d (n + 1) n ≫ (e n).hom ≫ desuspend η (κ n) = (-1 : ℤ) ^ (n + 1) •
        ((e (n + 1)).hom ≫ desuspend η (κ (n + 1))) ≫ K.d (n + 1) n) ∧
      ∃ ζ : K' ≅ K, ∀ n, ζ.hom.f n =
        (-1 : ℤ) ^ (n * (n + 1) / 2) • (e n).hom ≫ desuspend η (κ n) := by
  let S := (AlgebraicTopology.DoldKan.Γ₀.splitting K).ofIso φ
  have hκ' (n : ℕ) : IsLayerComparison s F n (gapSquare G n.zero_le n.le_succ)
      (S.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌))) (κ n) :=
    πSummand_ofIso (AlgebraicTopology.DoldKan.Γ₀.splitting K) φ
      (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌)) ▸ hκ n
  have hi (n : ℕ) : IsIso (κ n) := isIso_of_isLayerComparison hC hs hF S (hκ' n)
  have hi' (n : ℕ) : IsIso ((e n).hom ≫ desuspend η (κ n)) := inferInstance
  have hd (n : ℕ) : K'.d (n + 1) n ≫ (e n).hom ≫ desuspend η (κ n) = (-1 : ℤ) ^ (n + 1) •
      ((e (n + 1)).hom ≫ desuspend η (κ (n + 1))) ≫ K.d (n + 1) n := by
    refine d_comp_desuspend_eq η e he ?_
    obtain ⟨t, h₁, h₂, h₃⟩ := ((Normalization.gamma K).map φ).exists_lastFace n
    have hr (n : ℕ) : ((Normalization.gamma K).map φ).r.f n =
        S.πSummand (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌)) :=
      (congrArg (φ.inv.app (op ⦋n⦌) ≫ ·) (Normalization.gamma_r_f K n)).trans
        (πSummand_ofIso _ φ _).symm
    rw [hr] at h₁ h₃
    exact comp_map_eq_of_isLayerComparison hC hs hF hG h S (hκ' n) (hκ' (n + 1)) (hδ n) h₁ h₂ h₃
  exact ⟨hi', hd, exists_iso_of_d_comp_eq _ hd⟩

end HigherAlgebra.FilteredObjects
