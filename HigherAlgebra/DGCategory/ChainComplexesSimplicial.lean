module

public import HigherAlgebra.DGCategory.Nerve.ComplexHomotopyCategory
public import HigherAlgebra.DGCategory.UnderlyingSimplicialCategory
public import HigherAlgebra.DoldKan.EnrichedFunctor
import HigherAlgebra.DoldKan.QuasiInverse

/-!
# Simplicial categories of chain complexes

Let `Q` be a property of the chain complexes in a preadditive category `A`. The category of the
complexes with the property `Q` is the underlying category of its differential graded category. So
it becomes a simplicial category whose mapping spaces are the simplicial sets underlying the
Dold–Kan constructions of the truncated mapping complexes
(`exists_simplicialCategory_chainComplexes`).

For the complexes in degrees `≥ 0` we describe the Dold–Kan functor `enrichedFunctor` in terms of
these truncations. The formula with the chains of simplices determines the functor
(`doldKanFormula_iff`), and the functor is the ordinary Dold–Kan functor on chain maps
(`eHomEquiv_enrichedFunctor_chainModel`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite AlgebraicTopology.DoldKan
open CategoryTheory.SimplicialObject HigherAlgebra.Homology HigherAlgebra.MappingComplex
open HigherAlgebra.DGCategory
open HigherToposTheory.ChainComplexMappingComposition (front back)
open scoped Simplicial

universe v u

namespace HigherAlgebra

variable {A : Type u} [Category.{v} A] [Preadditive A]

section Truncations

variable {Q : ObjectProperty (ChainComplex A ℤ)}
  {T : Q.FullSubcategory → Q.FullSubcategory → ChainComplex AddCommGrpCat.{v} ℕ}
  {i : ∀ (M N : Q.FullSubcategory) (n : ℕ),
    (T M N).X n →+ ((fullChainComplexDGCategory Q).Map M N).X (n : ℤ)}
  (hi : ∀ M N, IsTruncation ((fullChainComplexDGCategory Q).Map M N) (T M N) (i M N))

/-- The formulas for the simplicial category of the complexes with the property `Q`: the vertex of a
chain map has the chain of this chain map, and the composition is given by the Alexander–Whitney
formula. -/
structure IsChainSimplicial [SimplicialCategory Q.FullSubcategory]
    (i : ∀ (M N : Q.FullSubcategory) (n : ℕ),
      (T M N).X n →+ ((fullChainComplexDGCategory Q).Map M N).X (n : ℤ))
    (θ : ∀ M N : Q.FullSubcategory, (M ⟶[SSet.{v}] N) ≅
      ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj (Γ₀.obj (T M N))) :
    Prop where
  /-- The chain of the vertex of a chain map. -/
  vertex (M N : Q.FullSubcategory) (f : M ⟶ N) (z : (𝟙_ SSet.{v}) _⦋0⦌) :
    SimplicialModel.gammaChain i θ
      ((eHomEquiv SSet.{v} f).app (op ⦋0⦌) z) = ofHom f.hom
  /-- The chain of a composite. -/
  comp (M N P : Q.FullSubcategory) (n : ℕ) (f : (M ⟶[SSet.{v}] N) _⦋n⦌)
      (g : (N ⟶[SSet.{v}] P) _⦋n⦌) :
    SimplicialModel.gammaChain i θ
        ((eComp SSet.{v} M N P).app (op ⦋n⦌) (f, g)) =
      ∑ p : Fin (n + 1), (fullChainComplexDGCategory Q).comp
        (by lia : ((p : ℕ) : ℤ) + (n - p : ℕ) = n)
        (SimplicialModel.gammaChain i θ
          ((N ⟶[SSet.{v}] P).map (SimplexCategory.subinterval 0 p (by lia)).op g))
        (SimplicialModel.gammaChain i θ
          ((M ⟶[SSet.{v}] N).map (SimplexCategory.subinterval p (n - p) (by lia)).op f))

include hi in
/-- The simplicial category of the complexes with the property `Q` exists, for every choice of
truncations of the mapping complexes. -/
theorem exists_simplicialCategory_chainComplexes :
    ∃ (_ : SimplicialCategory Q.FullSubcategory)
      (θ : ∀ M N : Q.FullSubcategory, (M ⟶[SSet.{v}] N) ≅
        ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj (Γ₀.obj (T M N))),
      IsChainSimplicial i θ :=
  have ⟨S, θ, h₁, h₂⟩ := (fullChainComplexUnderlyingCategory Q).exists_simplicialCategory hi
  ⟨S, θ, h₁, h₂⟩

variable [SimplicialCategory Q.FullSubcategory]
  {θ : ∀ M N : Q.FullSubcategory, (M ⟶[SSet.{v}] N) ≅
    ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj (Γ₀.obj (T M N))}
  (h : IsChainSimplicial i θ)

/-- A simplicial category that satisfies the formulas is a model of the differential graded category
of chain complexes. -/
noncomputable def IsChainSimplicial.model : (fullChainComplexDGCategory Q).SimplicialModel :=
  (fullChainComplexUnderlyingCategory Q).simplicialModel hi θ h.vertex h.comp

/-- The chain of a simplex for the model `IsChainSimplicial.model`. -/
theorem IsChainSimplicial.chain_model {M N : Q.FullSubcategory} {n : ℕ}
    (s : (M ⟶[SSet.{v}] N) _⦋n⦌) : (h.model hi).chain s =
      SimplicialModel.gammaChain i θ s :=
  (fullChainComplexUnderlyingCategory Q).chain_simplicialModel hi θ h.vertex h.comp s

end Truncations

namespace DoldKan

variable [HasFiniteCoproducts A] {T : (nonnegative A).FullSubcategory →
    (nonnegative A).FullSubcategory → ChainComplex AddCommGrpCat.{v} ℕ}
  {i : ∀ (M N : (nonnegative A).FullSubcategory) (n : ℕ),
    (T M N).X n →+ ((fullChainComplexDGCategory (nonnegative A)).Map M N).X (n : ℤ)}
  (hi : ∀ M N, IsTruncation ((fullChainComplexDGCategory (nonnegative A)).Map M N) (T M N) (i M N))
  [SimplicialCategory (nonnegative A).FullSubcategory]
  {θ : ∀ M N : (nonnegative A).FullSubcategory, (M ⟶[SSet.{v}] N) ≅
    ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj (Γ₀.obj (T M N))}
  (h : IsChainSimplicial i θ)

/-- On chain maps, the functor `enrichedFunctor` for the model of a simplicial category of chain
complexes is the ordinary Dold–Kan functor. -/
theorem eHomEquiv_enrichedFunctor_chainModel {M N : (nonnegative A).FullSubcategory} (f : M ⟶ N) :
    eHomEquiv SSet.{v} f ≫ (enrichedFunctor (h.model hi)).map M N =
      eHomEquiv SSet.{v} ((nonnegativeΓ₀ A).map f) :=
  eHomEquiv_enrichedFunctor_map _ f ((h.model hi).iso_eHomEquiv
    (fullChainComplexUnderlyingCategory _) ((h.chain_model hi _).trans (h.vertex M N f _)))

/-- The formula for the Dold–Kan functor on mapping spaces, with the chains of simplices, holds
exactly for the maps of `enrichedFunctor`. -/
theorem doldKanFormula_iff (φ : ∀ M N : (nonnegative A).FullSubcategory, (M ⟶[SSet.{v}] N) ⟶
      ((nonnegativeΓ₀ A).obj M ⟶[SSet.{v}] (nonnegativeΓ₀ A).obj N)) :
    (∀ (M N : (nonnegative A).FullSubcategory) (n : ℕ) (s : (M ⟶[SSet.{v}] N) _⦋n⦌) (m : ℕ)
      (x : ⦋m⦌ ⟶ ⦋n⦌), (((φ M N).app (op ⦋n⦌) s).app (op ⦋m⦌) x.op ≫
        (Γ₀.splitting ((restrictNat A).obj N)).πSummand (Splitting.IndexSet.id (op ⦋m⦌)) :
          _ ⟶ N.obj.X m) =
        ∑ p : Fin (m + 1), ((nonnegativeΓ₀ A).obj M).map
            (SimplexCategory.subinterval p (m - p) (by lia)).op ≫
          ((Γ₀.splitting ((restrictNat A).obj M)).πSummand
            (Splitting.IndexSet.id (op ⦋m - p⦌)) : _ ⟶ M.obj.X (m - p : ℕ)) ≫
          (i M N p ((Γ₀.splitting (T M N)).πSummand (Splitting.IndexSet.id (op ⦋p⦌))
            ((θ M N).hom.app (op ⦋p⦌) ((M ⟶[SSet.{v}] N).map
              (SimplexCategory.subinterval 0 p (by lia) ≫ x).op s))) :
                Family M.obj N.obj p) (m - p : ℕ) ≫
          (N.obj.XIsoOfEq (by lia)).hom) ↔
      φ = fun M N => (enrichedFunctor (h.model hi)).map M N := by
  have hp (M : (nonnegative A).FullSubcategory) (m : ℕ) : projection M m =
      (Γ₀.splitting ((restrictNat A).obj M)).πSummand (Splitting.IndexSet.id (op ⦋m⦌)) :=
    Normalization.gamma_r_f _ m
  have hf {m : ℕ} (p : Fin (m + 1)) : SimplexCategory.subinterval 0 p (by lia) = front p := by
    ext j : 3
    exact Fin.ext (Nat.add_comm _ _)
  have hb {m : ℕ} (p : Fin (m + 1)) : SimplexCategory.subinterval p (m - p) (by lia) = back p := by
    ext j : 3
    exact Fin.ext (Nat.add_comm _ _)
  have key {M N : (nonnegative A).FullSubcategory} {n : ℕ} (s : (M ⟶[SSet.{v}] N) _⦋n⦌) (m : ℕ)
      (x : ⦋m⦌ ⟶ ⦋n⦌) (p : Fin (m + 1)) :
      ((nonnegativeΓ₀ A).obj M).map (SimplexCategory.subinterval p (m - p) (by lia)).op ≫
          ((Γ₀.splitting ((restrictNat A).obj M)).πSummand
            (Splitting.IndexSet.id (op ⦋m - p⦌)) : _ ⟶ M.obj.X (m - p : ℕ)) ≫
          (i M N p ((Γ₀.splitting (T M N)).πSummand (Splitting.IndexSet.id (op ⦋p⦌))
            ((θ M N).hom.app (op ⦋p⦌) ((M ⟶[SSet.{v}] N).map
              (SimplexCategory.subinterval 0 p (by lia) ≫ x).op s))) :
                Family M.obj N.obj p) (m - p : ℕ) ≫
          (N.obj.XIsoOfEq (by lia)).hom =
        (((nonnegativeΓ₀ A).obj M).map (back p).op ≫ projection M (m - p)) ≫
          entry (M := M.obj) (N := N.obj) ((h.model hi).chain
            ((M ⟶[SSet.{v}] N).map (front p ≫ x).op s)) (m - p : ℕ) m (by lia) := by
    rw [h.chain_model, hp, hf, hb]
    exact (Category.assoc _ _ _).symm
  constructor
  · refine fun H => funext₂ fun M N => eq_enrichedFunctor_map _ fun m s => ?_
    refine (congrArg (_ ≫ ·) (hp N m)).trans ((H M N m s m (𝟙 _)).trans ?_)
    refine Finset.sum_congr rfl fun p _ => (key s m (𝟙 _) p).trans ?_
    rw [Category.comp_id]
  · rintro rfl M N n s m x
    refine (congrArg (_ ≫ ·) (hp N m)).symm.trans ((enrichedFunctor_map_app _ s x).trans ?_)
    exact Finset.sum_congr rfl fun p _ => (key s m x p).symm

end DoldKan

end HigherAlgebra
