module

public import HigherAlgebra.Quasicategories.CompositePointedSimplices
public import HigherAlgebra.Stable.ShiftHomotopyGroups
public import HigherAlgebra.Stable.SuspensionObjects
import HigherAlgebra.Quasicategories.TruncatedHomotopyGroups
import HigherAlgebra.Stable.HeartFunctors

/-!
# Mapping spaces from the shifts of an object

Let `s n` be the shifts of an object `s 0` of a stable quasicategory. For `n ≥ 0` the maps from
`s 0` to `y` in the homotopy category are in bijection with the homotopy group of degree `n` of the
mapping space from `s (-n)` to `y`, based at a null map. For `n = 0` the class of an arrow
corresponds to the component of the arrow, and for `n > 0` the bijection is additive.

The bijections are natural in `y`: composition with an edge `g` in the homotopy category corresponds
to composition of pointed simplices with `g`. This follows from the naturality of the isomorphism
`suspensionPowEquiv` for arrows, applied to the identity of the source and to `g`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (IsZero arrowEndpoint cylinderMappingFiber
  cylinderMappingFiberMap cylinderMappingFiberVertexEquiv cylinderMappingFiber_kanComplex
  evaluatedEdge_arrowVertexOfEdge_edge)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

open SimplicialHomotopyGroup (map)

attribute [local instance] cylinderMappingFiber_kanComplex

variable {C : SSet.{u}} [C.Quasicategory] [Preadditive C.HomotopyCategory]
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

/-- The naturality of `suspensionPowEquiv` with prescribed ends of the arrows. -/
private theorem suspensionPowEquiv_symm_comp_of_eq (hC : IsStable C) (hσ : IsSuspensionSection σ)
    (n : ℕ) {F G : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {O : (cylinderMappingFiber F G) _⦋0⦌}
    {x x' y y' : C _⦋0⦌}
    (hx : (arrowEndpoint C 0).app _ F = x) (hx' : (arrowEndpoint C 1).app _ F = x')
    (hy : (arrowEndpoint C 0).app _ G = y) (hy' : (arrowEndpoint C 1).app _ G = y')
    {o : (cylinderMappingFiber x y) _⦋0⦌} {o' : (cylinderMappingFiber x' y') _⦋0⦌}
    (k : (mappingFiberMap (arrowEndpoint C 0) hx hy).app _ O = o)
    (k' : (mappingFiberMap (arrowEndpoint C 1) hx' hy').app _ O = o')
    (h : IsNullMap o) (h' : IsNullMap o') {f : SSet.Edge x x'} {g : SSet.Edge y y'}
    (hf : (evaluatedEdge F).edge = f.edge) (hg : (evaluatedEdge G).edge = g.edge)
    (a : SimplicialHomotopyGroup (cylinderMappingFiber F G) (n + 1) O) :
    ((suspensionPowEquiv hC hσ n h).symm
        (map (mappingFiberMap (arrowEndpoint C 0) hx hy) _ k a)).toAdd ≫ homMk g =
      (SSet.mapHomotopyCategory (functorPow (suspension σ) (n + 1))).map (homMk f) ≫
        ((suspensionPowEquiv hC hσ n h').symm
          (map (mappingFiberMap (arrowEndpoint C 1) hx' hy') _ k' a)).toAdd := by
  subst hx hx' hy hy'
  obtain rfl := SSet.Edge.ext hf
  obtain rfl := SSet.Edge.ext hg
  have e (i : Fin 2) := mappingFiberMap_rfl (arrowEndpoint C i) F G
  generalize hm : mappingFiberMap (arrowEndpoint C 0) (x := F) (y := G) rfl rfl = m at k
  generalize hm' : mappingFiberMap (arrowEndpoint C 1) (x := F) (y := G) rfl rfl = m' at k'
  obtain rfl := hm.symm.trans (e 0)
  obtain rfl := hm'.symm.trans (e 1)
  subst k k'
  exact suspensionPowEquiv_symm_comp hC hσ n h h' a

/-- The isomorphism `suspensionPowEquiv` is natural in the target: composition of pointed simplices
with an edge `g` corresponds to composition with the morphism of `g` in the homotopy category. -/
theorem suspensionPowEquiv_symm_comp_homMk (hC : IsStable C) (hσ : IsSuspensionSection σ) (n : ℕ)
    {x y z : C _⦋0⦌} {o : (cylinderMappingFiber x y) _⦋0⦌} {o' : (cylinderMappingFiber x z) _⦋0⦌}
    (h : IsNullMap o) (h' : IsNullMap o') {β : (cylinderMappingFiber x y).PtSimplex (n + 1) o}
    {g : SSet.Edge y z} {γ : (cylinderMappingFiber x z).PtSimplex (n + 1) o'}
    (hβ : IsPointedComposite β g γ) :
    ((suspensionPowEquiv hC hσ n h').symm (.mk γ)).toAdd =
      ((suspensionPowEquiv hC hσ n h).symm (.mk β)).toAdd ≫ homMk g := by
  obtain ⟨O, p, k, k', rfl, rfl⟩ := hβ.exists_ptSimplex
  have key := suspensionPowEquiv_symm_comp_of_eq hC hσ n _ _ _ _ k k' h h'
    (evaluatedEdge_arrowVertexOfEdge_edge _) (evaluatedEdge_arrowVertexOfEdge_edge _) (.mk p)
  rw [SSet.HomotopyCategory.homMk_id, CategoryTheory.Functor.map_id] at key
  exact (key.trans (Category.id_comp _)).symm

omit [Preadditive C.HomotopyCategory] in
/-- The powers of the suspension functor compute the shifts. -/
private theorem nonempty_iso_functorPow (hC : IsStable C) (hσ : IsSuspensionSection σ)
    {s : ℤ → C _⦋0⦌} (hs : IsSuspensionFamily s) (m : ℤ) (n : ℕ) :
    Nonempty (mk ((functorPow (suspension σ) n).app _ (s m)) ≅ mk (s (m + n))) := by
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 hC.hasFiber
  let P : ObjectProperty C.HomotopyCategory := fun X => Nonempty (X ≅ mk (s m))
  have hP : P.IsClosedUnderIsomorphisms := ⟨fun e ⟨i⟩ => ⟨e.symm ≪≫ i⟩⟩
  have h₀ : shift P 0 (mk (s m)) := by
    rw [shift_zero hC hP]
    exact ⟨Iso.refl _⟩
  obtain ⟨t, ht, h, e⟩ := hC.shift_shiftFunctor_app hP hσ hτ h₀ n
  rw [shiftFunctor_natCast] at e
  rw [← e]
  exact ht.nonempty_iso hC hs h _

/-- Let `s n` be the shifts of an object `s 0` of a stable quasicategory. The maps from `s 0` to `y`
in the homotopy category are in bijection with the homotopy group of degree `n` of the mapping space
from `s (-n)` to `y`, based at a null map. In degree `0` the class of an arrow corresponds to its
component. In positive degrees the bijection is additive. Composition with an edge corresponds to
composition of pointed simplices with the edge. If `s 0` is not a zero object, then the class of the
identity is not trivial. -/
theorem IsSuspensionFamily.exists_homotopyGroupEquiv (hC : IsStable C) {s : ℤ → C _⦋0⦌}
    (hs : IsSuspensionFamily s) :
    ∃ Φ : ∀ (n : ℕ) (y : C _⦋0⦌) (o : (cylinderMappingFiber (s (-n)) y) _⦋0⦌), IsNullMap o →
        ((mk (s 0) ⟶ mk y) ≃ SimplicialHomotopyGroup (cylinderMappingFiber (s (-n)) y) n o),
      (∀ y o h (β : (cylinderMappingFiber (s 0) y).PtSimplex 0 o), (Φ 0 y o h).symm (.mk β) =
        homMk (cylinderMappingFiberVertexEquiv _ _ (SSet.yonedaEquiv β.map))) ∧
      (∀ (n : ℕ) y o h f g, Φ (n + 1) y o h (f + g) = Φ (n + 1) y o h f * Φ (n + 1) y o h g) ∧
      (∀ (n : ℕ) y z o o' h h' β γ (g : SSet.Edge y z), IsPointedComposite β g γ →
        (Φ n z o' h').symm (.mk γ) = (Φ n y o h).symm (.mk β) ≫ homMk g) ∧
      (¬ IsZero C (s 0) → ∀ n o h, Φ n (s 0) o h (𝟙 _) ≠ 1) := by
  obtain ⟨σ, hσ⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  have e (n : ℕ) : mk ((functorPow (suspension σ) (n + 1)).app _ (s (-(n + 1 : ℕ)))) ≅ mk (s 0) :=
    (nonempty_iso_functorPow hC hσ hs _ (n + 1)).some ≪≫ eqToIso (by rw [neg_add_cancel])
  let Φ : ∀ (n : ℕ) (y : C _⦋0⦌) (o : (cylinderMappingFiber (s (-n)) y) _⦋0⦌), IsNullMap o →
      ((mk (s 0) ⟶ mk y) ≃ SimplicialHomotopyGroup (cylinderMappingFiber (s (-n)) y) n o) :=
    fun n y o h => match n with
    | 0 => (homotopyGroupZeroEquiv _ _ o).symm
    | n + 1 => ((e n).symm.homCongr (Iso.refl _)).trans
        (Multiplicative.ofAdd.trans (suspensionPowEquiv hC hσ n h).toEquiv)
  have hΦ (n : ℕ) (y o h) (a) : (Φ (n + 1) y o h).symm a =
      (e n).inv ≫ ((suspensionPowEquiv hC hσ n h).symm a).toAdd := by
    simp [Φ]
  have hΦ' (n : ℕ) (y o h) (f g) :
      Φ (n + 1) y o h (f + g) = Φ (n + 1) y o h f * Φ (n + 1) y o h g := by
    simp [Φ]
  refine ⟨Φ, fun y o h β => homotopyGroupZeroEquiv_mk _ _ o β, hΦ', ?_, fun hx n o h he => hx ?_⟩
  · rintro (_ | n) y z o o' h h' β γ g hβ
    · refine (homotopyGroupZeroEquiv_mk _ _ o' γ).trans (hβ.homMk_comp.symm.trans ?_)
      exact congrArg (· ≫ homMk g) (homotopyGroupZeroEquiv_mk _ _ o β).symm
    · rw [hΦ, hΦ, Category.assoc, suspensionPowEquiv_symm_comp_homMk hC hσ n h h' hβ]
  · have key : 𝟙 (mk (s 0)) = 0 := by
      cases n with
      | zero =>
        have h₀ := homotopyGroupZeroEquiv_mk (s 0) (s 0) o .const
        rw [← SimplicialHomotopyGroup.one_def, ← he] at h₀
        refine ((homotopyGroupZeroEquiv _ _ o).apply_symm_apply _).symm.trans (h₀.trans ?_)
        exact (congrArg (fun v => homMk (cylinderMappingFiberVertexEquiv _ _ v))
          (SSet.yonedaEquiv_const _)).trans ((isNullMap_iff hC).1 h)
      | succ n =>
        have h₀ := hΦ' n _ o h (𝟙 _) 0
        rw [add_zero, he, one_mul] at h₀
        exact (Φ (n + 1) _ o h).injective (he.trans h₀)
    refine hC.isZero_of_subsingleton ⟨fun f g => ?_⟩
    rw [← Category.comp_id f, ← Category.comp_id g, key, Limits.comp_zero, Limits.comp_zero]

end HigherAlgebra.Stable
