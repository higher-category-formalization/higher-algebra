module

public import HigherAlgebra.DGCategory.CoherentNerve
public import HigherAlgebra.DGCategory.Nerve.UnderlyingCategory
public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import HigherAlgebra.DoldKan.NormalizedFamiliesFunctor

/-!
# The simplicial category of a differential graded category with a given underlying category

Let `D` be a differential graded category whose cycles of degree `0` are the morphisms of a category
`C`. Then the points of the mapping spaces of `D.simplicialCategory` are the morphisms of `C`. So
`C` becomes a simplicial category in the sense of Mathlib, where the underlying category is part of
the structure.

We state the result for the simplicial sets that the Dold–Kan construction gives for the
truncations of the complexes of morphisms. In this form the simplicial category exists
(`UnderlyingCategory.exists_simplicialCategory`), and every simplicial category that satisfies the
formulas for vertices and for composites is a `SimplicialModel` of `D`
(`UnderlyingCategory.simplicialModel`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite AlgebraicTopology.DoldKan
open CategoryTheory.SimplicialObject HigherAlgebra.Homology HigherAlgebra.DoldKan
open scoped Simplicial

universe w v u

namespace HigherAlgebra

variable {k : Type u} [CommRing k]

/-- A point of the simplicial set of normalized families is the family of a cycle. -/
theorem DoldKan.normalizedFamilies_point_app {M : ChainComplex (ModuleCat.{v} k) ℤ}
    (f : 𝟙_ SSet.{v} ⟶ normalizedFamilies M) (n : ℕ) (z : (𝟙_ SSet.{v}) _⦋n⦌) :
    (f.app (op ⦋n⦌) z).1 =
      SimplexFamily.unit n ((f.app (op ⦋0⦌) PUnit.unit).1 0 (𝟙 _)) := by
  let c : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  have h := ConcreteCategory.congr_hom (f.naturality c.op) PUnit.unit
  refine (congrArg Subtype.val h).trans (funext₂ fun m α => ?_)
  cases m with
  | zero => exact congrArg ((f.app (op ⦋0⦌) PUnit.unit).1 0) (Subsingleton.elim _ _)
  | succ m =>
    refine (f.app (op ⦋0⦌) PUnit.unit).2.eq_zero _ fun h => ?_
    exact Fin.zero_ne_one (h (Subsingleton.elim (α := Fin 1) _ _))

/-- The points of the simplicial set of normalized families are the cycles of degree `0`. -/
def DoldKan.cyclesEquiv (M : ChainComplex (ModuleCat.{v} k) ℤ) :
    {e : M.X 0 // M.d 0 (-1) e = 0} ≃ (𝟙_ SSet.{v} ⟶ normalizedFamilies M) where
  toFun e := normalizedFamiliesUnit e.1 e.2
  invFun f := ⟨(f.app (op ⦋0⦌) PUnit.unit).1 0 (𝟙 _), (f.app (op ⦋0⦌) PUnit.unit).2.d_zero _⟩
  left_inv _ := rfl
  right_inv f := normalizedFamilies_hom_ext fun n z => (normalizedFamilies_point_app f n z).symm

/-- The chain of a degenerate simplex is zero. -/
theorem DGCategory.SimplicialModel.gammaChain_σ {C : Type w} [EnrichedCategory SSet.{v} C]
    {D : DGCategory.{w, v} k C} {T : C → C → ChainComplex AddCommGrpCat.{v} ℕ}
    (i : ∀ (X Y : C) (n : ℕ), (T X Y).X n →+ (D.Map X Y).X (n : ℤ))
    (θ : ∀ X Y : C, (X ⟶[SSet.{v}] Y) ≅
      ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj (Γ₀.obj (T X Y)))
    {X Y : C} {n : ℕ} (s : (X ⟶[SSet.{v}] Y) _⦋n⦌) (j : Fin (n + 1)) :
    gammaChain i θ ((X ⟶[SSet.{v}] Y).σ j s) = 0 := by
  have h := ConcreteCategory.congr_hom ((θ X Y).hom.naturality (SimplexCategory.σ j).op) s
  have h' := ConcreteCategory.congr_hom ((Normalization.gamma (T X Y)).σ_r_f n j)
    ((θ X Y).hom.app (op ⦋n⦌) s)
  rw [Normalization.gamma_r_f] at h'
  refine (congrArg (i X Y (n + 1)) ?_).trans (map_zero _)
  exact (congrArg ((Γ₀.splitting (T X Y)).πSummand (Splitting.IndexSet.id (op ⦋n + 1⦌))) h).trans h'

namespace DGCategory.UnderlyingCategory

variable {C : Type w} [Category.{v} C] {D : DGCategory.{w, v} k C} (U : D.UnderlyingCategory)

/-- The simplicial category of `D` with the given underlying category. -/
@[implicit_reducible]
noncomputable def simplicialCategory : SimplicialCategory C where
  toEnrichedCategory := D.simplicialCategory
  homEquiv := U.equiv.trans (cyclesEquiv _)
  homEquiv_id X := normalizedFamilies_hom_ext fun n z =>
    congrArg (SimplexFamily.unit n) (U.equiv_id X)
  homEquiv_comp f g := normalizedFamilies_hom_ext fun n z => by
    refine (congrArg (SimplexFamily.unit n) (U.equiv_comp f g)).trans (funext₂ fun m α => ?_)
    refine Eq.symm ((SimplexFamily.unit_prod_apply (D.compPairing _ _ _) (U.equiv g).1
      (SimplexFamily.unit n (U.equiv f).1) m α).trans ?_)
    cases m with
    | zero => rfl
    | succ m => exact map_zero _

variable {T : C → C → ChainComplex AddCommGrpCat.{v} ℕ}
  {i : ∀ (X Y : C) (n : ℕ), (T X Y).X n →+ (D.Map X Y).X (n : ℤ)}
  (hi : ∀ X Y, IsTruncation (D.Map X Y) (T X Y) (i X Y))

include hi in
/-- For every choice of truncations `T X Y` of the complexes `D.Map X Y` there is a simplicial
category with underlying category `C` whose mapping spaces are the simplicial sets underlying the
Dold–Kan constructions of `T X Y`. The vertex of a morphism has the chain of this morphism, and the
composition is given by the Alexander–Whitney formula. -/
theorem exists_simplicialCategory : ∃ (_ : SimplicialCategory C)
    (θ : ∀ X Y : C, (X ⟶[SSet.{v}] Y) ≅
      ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj (Γ₀.obj (T X Y))),
    (∀ (X Y : C) (f : X ⟶ Y) (z : (𝟙_ SSet.{v}) _⦋0⦌),
      SimplicialModel.gammaChain i θ ((eHomEquiv SSet.{v} f).app (op ⦋0⦌) z) = (U.equiv f).1) ∧
    ∀ (X Y Z : C) (n : ℕ) (f : (X ⟶[SSet.{v}] Y) _⦋n⦌) (g : (Y ⟶[SSet.{v}] Z) _⦋n⦌),
      SimplicialModel.gammaChain i θ ((eComp SSet.{v} X Y Z).app (op ⦋n⦌) (f, g)) =
        ∑ p : Fin (n + 1), D.comp (by lia : ((p : ℕ) : ℤ) + (n - p : ℕ) = n)
          (SimplicialModel.gammaChain i θ
            ((Y ⟶[SSet.{v}] Z).map (SimplexCategory.subinterval 0 p (by lia)).op g))
          (SimplicialModel.gammaChain i θ
            ((X ⟶[SSet.{v}] Y).map (SimplexCategory.subinterval p (n - p) (by lia)).op f)) := by
  let _ := U.simplicialCategory
  let θ (X Y : C) := (gammaIso (hi X Y)).symm
  have key {X Y : C} {n : ℕ} (s : (normalizedFamilies (D.Map X Y)) _⦋n⦌) :
      SimplicialModel.gammaChain i θ s = s.1 n (𝟙 _) :=
    (gammaEquiv_apply_id (hi X Y) n _).symm.trans (congrArg (fun c => c.1 n (𝟙 _))
      ((gammaEquiv (hi X Y) n).apply_symm_apply s))
  refine ⟨U.simplicialCategory, θ, fun X Y f z => key _, fun X Y Z n f g => (key _).trans ?_⟩
  change SimplexFamily.prod (D.compPairing X Y Z) g.1 f.1 n (𝟙 _) = _
  refine Finset.sum_congr rfl fun p _ => congrArg₂ (fun a b => D.comp _ a b)
    (Eq.trans ?_ (key _).symm) (Eq.trans ?_ (key _).symm)
  · refine congrArg (g.1 p) ?_
    ext j : 3
    exact Fin.ext (Nat.add_comm _ _)
  · refine congrArg (f.1 _) ?_
    ext j : 3
    exact Fin.ext (Nat.add_comm _ _)

variable [SimplicialCategory C]
  (θ : ∀ X Y : C, (X ⟶[SSet.{v}] Y) ≅
    ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj (Γ₀.obj (T X Y)))

/-- A simplicial category whose mapping spaces are given by the Dold–Kan construction is a model of
`D` if it satisfies the formulas for the chains of vertices and composites. -/
noncomputable def simplicialModel
    (h₁ : ∀ (X Y : C) (f : X ⟶ Y) (z : (𝟙_ SSet.{v}) _⦋0⦌),
      SimplicialModel.gammaChain i θ ((eHomEquiv SSet.{v} f).app (op ⦋0⦌) z) = (U.equiv f).1)
    (h₂ : ∀ (X Y Z : C) (n : ℕ) (f : (X ⟶[SSet.{v}] Y) _⦋n⦌) (g : (Y ⟶[SSet.{v}] Z) _⦋n⦌),
      SimplicialModel.gammaChain i θ ((eComp SSet.{v} X Y Z).app (op ⦋n⦌) (f, g)) =
        ∑ p : Fin (n + 1), D.comp (by lia : ((p : ℕ) : ℤ) + (n - p : ℕ) = n)
          (SimplicialModel.gammaChain i θ
            ((Y ⟶[SSet.{v}] Z).map (SimplexCategory.subinterval 0 p (by lia)).op g))
          (SimplicialModel.gammaChain i θ
            ((X ⟶[SSet.{v}] Y).map (SimplexCategory.subinterval p (n - p) (by lia)).op f))) :
    D.SimplicialModel :=
  .ofGamma hi θ
    (fun X z => by
      rw [← eHomEquiv_id, h₁, U.equiv_id])
    (fun X n z => (congrArg (SimplicialModel.gammaChain i θ) (ConcreteCategory.congr_hom
      ((eId SSet.{v} X).naturality (SimplexCategory.σ (0 : Fin (n + 1))).op) PUnit.unit)).trans
        (SimplicialModel.gammaChain_σ i θ ((eId SSet.{v} X).app (op ⦋n⦌) PUnit.unit) 0)) h₂

/-- The chain of a simplex for `simplicialModel`. -/
theorem chain_simplicialModel
    (h₁ : ∀ (X Y : C) (f : X ⟶ Y) (z : (𝟙_ SSet.{v}) _⦋0⦌),
      SimplicialModel.gammaChain i θ ((eHomEquiv SSet.{v} f).app (op ⦋0⦌) z) = (U.equiv f).1)
    (h₂ : ∀ (X Y Z : C) (n : ℕ) (f : (X ⟶[SSet.{v}] Y) _⦋n⦌) (g : (Y ⟶[SSet.{v}] Z) _⦋n⦌),
      SimplicialModel.gammaChain i θ ((eComp SSet.{v} X Y Z).app (op ⦋n⦌) (f, g)) =
        ∑ p : Fin (n + 1), D.comp (by lia : ((p : ℕ) : ℤ) + (n - p : ℕ) = n)
          (SimplicialModel.gammaChain i θ
            ((Y ⟶[SSet.{v}] Z).map (SimplexCategory.subinterval 0 p (by lia)).op g))
          (SimplicialModel.gammaChain i θ
            ((X ⟶[SSet.{v}] Y).map (SimplexCategory.subinterval p (n - p) (by lia)).op f)))
    {X Y : C} {n : ℕ} (s : (X ⟶[SSet.{v}] Y) _⦋n⦌) :
    (U.simplicialModel hi θ h₁ h₂).chain s = SimplicialModel.gammaChain i θ s := by
  rw [simplicialModel, SimplicialModel.chain_ofGamma]

/-- If the vertex of a morphism `f` has the chain `e` of `f`, then all degenerate simplices of this
vertex have the family `unit n e`. -/
theorem _root_.HigherAlgebra.DGCategory.SimplicialModel.iso_eHomEquiv (S : D.SimplicialModel)
    {X Y : C} {f : X ⟶ Y}
    (h : S.chain ((eHomEquiv SSet.{v} f).app (op ⦋0⦌) PUnit.unit) = (U.equiv f).1) (n : ℕ)
    (z : (𝟙_ SSet.{v}) _⦋n⦌) :
    ((S.iso X Y).hom.app (op ⦋n⦌) ((eHomEquiv SSet.{v} f).app (op ⦋n⦌) z)).1 =
      SimplexFamily.unit n (U.equiv f).1 :=
  (normalizedFamilies_point_app (eHomEquiv SSet.{v} f ≫ (S.iso X Y).hom) n z).trans
    (congrArg (SimplexFamily.unit n) h)

end DGCategory.UnderlyingCategory

end HigherAlgebra
