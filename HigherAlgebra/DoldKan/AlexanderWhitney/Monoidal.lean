module

public import HigherAlgebra.DoldKan.AlexanderWhitney.BifunctorAssociativity
public import HigherAlgebra.DoldKan.QuasiInverseAdjunction
public import HigherAlgebra.Homology.ChainComplexTensor
public import HigherAlgebra.Monoidal.OplaxQuotient

/-!
# The Alexander–Whitney map as an oplax monoidal structure

Let `A` be an additive monoidal category whose tensor product is additive in both variables. The
simplicial objects of `A` have the pointwise tensor product, and the nonnegatively graded chain
complexes have the monoidal structure of Mathlib.

* The alternating face map complex is an oplax monoidal functor. Its structure map for `X` and `Y`
  is the Alexander–Whitney map `K[X ⊗ Y] ⟶ K[X] ⊗ K[Y]`.
* Let `N` be a normalized chain complex functor, that is, a functor with an isomorphism
  `e : N ⋙ Γ₀ ≅ 𝟭 _`. Its structure map is the normalized Alexander–Whitney map. The axioms follow
  from those for `K[-]`, because the projections `K[X] ⟶ N.obj X` are epimorphisms.
* The functor `N` is left adjoint to `Γ₀`, so `Γ₀` is lax monoidal. Maps to `Γ₀.obj L` are
  determined by the chain maps to `L` that they induce. For the structure maps of `Γ₀` these are
  given by the unnormalized Alexander–Whitney map and the projections from `K[Γ₀.obj L]` to `L`. So
  the lax monoidal structure does not depend on `N` and `e`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open AlgebraicTopology AlgebraicTopology.DoldKan ChainComplex
open HigherToposTheory.ChainComplexMappingComposition
open scoped Simplicial DoldKan

universe v u

namespace HigherAlgebra.DoldKan

/-- The pointwise tensor product of simplicial objects. -/
abbrev simplicialObjectMonoidal (A : Type u) [Category.{v} A] [MonoidalCategory A] :
    MonoidalCategory (SimplicialObject A) :=
  Monoidal.functorCategoryMonoidal (C := SimplexCategoryᵒᵖ) (D := A)

attribute [local instance] simplicialObjectMonoidal

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [Preadditive A]
  [MonoidalPreadditive A] [HasFiniteBiproducts A] [HasZeroObject A]

/-- The Alexander–Whitney map from the chains of a tensor product of simplicial objects to the
tensor product of the chains. -/
noncomputable def tensorAlexanderWhitney (X Y : SimplicialObject A) : K[X ⊗ Y] ⟶ K[X] ⊗ K[Y] :=
  (tensorTotalData A).alexanderWhitney (isBiadditive_tensor A) X Y

variable (A) in
/-- The map from the chains of the unit to the unit complex. In degree `0` it is the identity of the
unit of `A`. -/
noncomputable def chainsUnitHom : K[𝟙_ (SimplicialObject A)] ⟶ 𝟙_ (ChainComplex A ℕ) :=
  HomologicalComplex.mkHomToSingle (𝟙 (𝟙_ A)) fun i hi => by
    obtain rfl : i = 1 := by simpa using hi.symm
    have h (i : Fin 2) : (𝟙_ (SimplicialObject A)).δ (n := 0) i = 𝟙 (𝟙_ A) := rfl
    refine (Category.comp_id _).trans ?_
    rw [AlternatingFaceMapComplex.obj_d_eq, Fin.sum_univ_two, h, h]
    simp

variable (A) in
/-- In degree `0` the map to the unit complex is the isomorphism with the unit of `A`. -/
theorem chainsUnitHom_f_zero : (chainsUnitHom A).f 0 = (tensorUnitXIso A).hom :=
  (HomologicalComplex.mkHomToSingle_f _ _).trans (Category.id_comp _)

/-- The components of the Alexander–Whitney map, followed by a tensor product of chain maps. -/
private lemma tensorAlexanderWhitney_f_map_π (X Y : SimplicialObject A) {K L : ChainComplex A ℕ}
    (f : K[X] ⟶ K) (g : K[Y] ⟶ L) (p q m : ℕ) (h : p + q = m) :
    (tensorAlexanderWhitney X Y).f m ≫ (f ⊗ₘ g).f m ≫ (tensorTotalData A).π K L p q m h =
      (X.map (seg 0 p (by omega)).op ≫ f.f p) ⊗ₘ (Y.map (seg p q h.le).op ≫ g.f q) := by
  refine (congrArg (_ ≫ ·) ((tensorTotalData A).map_f_π f g p q m h)).trans ?_
  refine ((tensorTotalData A).alexanderWhitney_f_π_assoc (isBiadditive_tensor A) X Y p q m h
    _).trans ?_
  exact tensorHom_comp_tensorHom _ _ _ _

private lemma left_unitality (X : SimplicialObject A) :
    (λ_ K[X]).inv = AlternatingFaceMapComplex.map (λ_ X).inv ≫
      tensorAlexanderWhitney (𝟙_ _) X ≫ chainsUnitHom A ▷ K[X] := by
  refine HomologicalComplex.hom_ext _ _ fun m =>
    (tensorTotalData A).hom_ext_π (K := 𝟙_ _) (L := K[X]) fun p q h => ?_
  obtain _ | p := p
  · obtain rfl : q = m := by omega
    have hs : seg 0 q h.le = 𝟙 ⦋q⦌ :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Fin.ext (Nat.zero_add _)))
    rw [leftUnitor_inv_f, ← tensorHom_id (chainsUnitHom A), HomologicalComplex.comp_f,
      HomologicalComplex.comp_f, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      BifunctorTotalData.ι_π, tensorAlexanderWhitney_f_map_π, hs, chainsUnitHom_f_zero]
    refine congrArg (_ ≫ ·) ((Category.comp_id _).trans ((tensorHom_id _ _).symm.trans ?_))
    refine congrArg₂ (· ⊗ₘ ·) (Category.id_comp _).symm ?_
    exact ((Category.comp_id _).trans (X.map_id _)).symm
  · exact ((tensorRight (K[X].X q)).map_isZero (isZero_tensorUnit_X_succ A p)).eq_of_tgt _ _

private lemma right_unitality (X : SimplicialObject A) :
    (ρ_ K[X]).inv = AlternatingFaceMapComplex.map (ρ_ X).inv ≫
      tensorAlexanderWhitney X (𝟙_ _) ≫ K[X] ◁ chainsUnitHom A := by
  refine HomologicalComplex.hom_ext _ _ fun m =>
    (tensorTotalData A).hom_ext_π (K := K[X]) (L := 𝟙_ _) fun p q h => ?_
  obtain _ | q := q
  · obtain rfl : p = m := by omega
    have hs : seg 0 p (Nat.zero_add p).le = 𝟙 ⦋p⦌ :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Fin.ext (Nat.zero_add _)))
    rw [rightUnitor_inv_f, ← id_tensorHom _ (chainsUnitHom A), HomologicalComplex.comp_f,
      HomologicalComplex.comp_f, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      BifunctorTotalData.ι_π, tensorAlexanderWhitney_f_map_π, hs, chainsUnitHom_f_zero]
    refine congrArg (_ ≫ ·) ((Category.comp_id _).trans ((id_tensorHom _ _).symm.trans ?_))
    refine congrArg₂ (· ⊗ₘ ·) ?_ (Category.id_comp _).symm
    exact ((Category.comp_id _).trans (X.map_id _)).symm
  · exact ((tensorLeft (K[X].X p)).map_isZero (isZero_tensorUnit_X_succ A q)).eq_of_tgt _ _

private lemma tensorAlexanderWhitney_naturality {X X' Y Y' : SimplicialObject A} (f : X ⟶ X')
    (g : Y ⟶ Y') : AlternatingFaceMapComplex.map (f ⊗ₘ g) ≫ tensorAlexanderWhitney X' Y' =
      tensorAlexanderWhitney X Y ≫
        (AlternatingFaceMapComplex.map f ⊗ₘ AlternatingFaceMapComplex.map g) :=
  (tensorTotalData A).alexanderWhitney_naturality (isBiadditive_tensor A) f g

variable (A) in
/-- The functor that sends a simplicial object to its alternating face map complex is oplax
monoidal. The structure map for two simplicial objects is the Alexander–Whitney map. -/
@[expose, simps -isSimp, instance_reducible]
noncomputable def chainsOplaxMonoidal : (alternatingFaceMapComplex A).OplaxMonoidal where
  η := chainsUnitHom A
  δ := tensorAlexanderWhitney
  δ_natural_left {X Y} f X' := by
    have h := tensorAlexanderWhitney_naturality f (𝟙 X')
    rw [tensorHom_id] at h
    refine Eq.trans ?_ h.symm
    refine congrArg (_ ≫ ·) ((tensorHom_id _ _).symm.trans (congrArg (_ ⊗ₘ ·) ?_))
    exact ((alternatingFaceMapComplex A).map_id X').symm
  δ_natural_right {X Y} X' f := by
    have h := tensorAlexanderWhitney_naturality (𝟙 X') f
    rw [id_tensorHom] at h
    refine Eq.trans ?_ h.symm
    refine congrArg (_ ≫ ·) ((id_tensorHom _ _).symm.trans (congrArg (· ⊗ₘ _) ?_))
    exact ((alternatingFaceMapComplex A).map_id X').symm
  oplax_associativity X Y Z := by
    have h := (isAssociator_tensor K[X] K[Y] K[Z]).alexanderWhitney (isBiadditive_tensor A)
      (isBiadditive_tensor A) (isBiadditive_tensor A) (isBiadditive_tensor A)
    rw [map₂_tensor_id_right, map₂_tensor_id_left] at h
    exact h
  oplax_left_unitality X := by exact left_unitality X
  oplax_right_unitality X := by exact right_unitality X

/-- The Alexander–Whitney map in degree `m`, as a sum over the pairs of degrees with sum `m`. -/
theorem tensorAlexanderWhitney_f (X Y : SimplicialObject A) (m : ℕ) :
    (tensorAlexanderWhitney X Y).f m = ∑ x ∈ (Finset.antidiagonal m).attach,
      (X.map (seg 0 x.1.1 (by have := Finset.mem_antidiagonal.1 x.2; omega)).op ⊗ₘ
        Y.map (seg x.1.1 x.1.2 (Finset.mem_antidiagonal.1 x.2).le).op) ≫
          (tensorTotalData A).ι K[X] K[Y] x.1.1 x.1.2 m (Finset.mem_antidiagonal.1 x.2) :=
  (tensorTotalData A).alexanderWhitney_f (isBiadditive_tensor A) X Y m

section Normalized

open Normalization Functor.OplaxMonoidal Functor.LaxMonoidal

attribute [local instance] chainsOplaxMonoidal

variable {N : SimplicialObject A ⥤ ChainComplex A ℕ} (e : N ⋙ Γ₀ ≅ 𝟭 (SimplicialObject A))

/-- The normalized Alexander–Whitney map from the normalized chains of a tensor product of
simplicial objects to the tensor product of the normalized chains. -/
noncomputable def normalizedTensorAlexanderWhitney (X Y : SimplicialObject A) :
    N.obj (X ⊗ Y) ⟶ N.obj X ⊗ N.obj Y :=
  (tensorTotalData A).normalizedAlexanderWhitney (isBiadditive_tensor A) (ofQuasiInverse e X)
    (ofQuasiInverse e Y) (ofQuasiInverse e (X ⊗ Y))

/-- The projections to the normalized chains are compatible with the Alexander–Whitney maps. -/
theorem projection_comp_normalizedTensorAlexanderWhitney (X Y : SimplicialObject A) :
    (projection e).app (X ⊗ Y) ≫ normalizedTensorAlexanderWhitney e X Y =
      tensorAlexanderWhitney X Y ≫ ((projection e).app X ⊗ₘ (projection e).app Y) :=
  (tensorTotalData A).r_comp_normalizedAlexanderWhitney (isBiadditive_tensor A) _ _ _

/-- The map from the normalized chains of the unit to the unit complex. -/
noncomputable def normalizedChainsUnitHom :
    N.obj (𝟙_ (SimplicialObject A)) ⟶ 𝟙_ (ChainComplex A ℕ) :=
  (ofQuasiInverse e _).i ≫ chainsUnitHom A

/-- The projection to the normalized chains is compatible with the maps to the unit complex. -/
theorem projection_comp_normalizedChainsUnitHom :
    (projection e).app (𝟙_ _) ≫ normalizedChainsUnitHom e = chainsUnitHom A := by
  refine ((ofQuasiInverse e (𝟙_ (SimplicialObject A))).r_i_assoc _).trans ?_
  ext m
  cases m with
  | zero => exact Category.id_comp _
  | succ m => exact (isZero_tensorUnit_X_succ A m).eq_of_tgt _ _

/-- A normalized chain complex functor is oplax monoidal. The structure map for two simplicial
objects is the normalized Alexander–Whitney map. -/
@[expose, instance_reducible]
noncomputable def normalizedChainsOplaxMonoidal : N.OplaxMonoidal :=
  oplaxMonoidalOfEpi (projection e) (normalizedChainsUnitHom e)
    (normalizedTensorAlexanderWhitney e) (projection_comp_normalizedChainsUnitHom e)
    (projection_comp_normalizedTensorAlexanderWhitney e)

/-- The lax monoidal structure on the Dold–Kan construction that corresponds under the adjunction to
the oplax monoidal structure on a normalized chain complex functor. -/
@[expose, instance_reducible]
noncomputable def gammaLaxMonoidal : (Γ₀ : ChainComplex A ℕ ⥤ SimplicialObject A).LaxMonoidal :=
  letI := normalizedChainsOplaxMonoidal e
  (adjunction e).rightAdjointLaxMonoidal

/-- The structure map of the lax monoidal functor `Γ₀`, in terms of a normalized chain complex
functor. -/
private lemma gammaLaxMonoidal_μ_self (K L : ChainComplex A ℕ) :
    letI := gammaLaxMonoidal e
    μ (Γ₀ : ChainComplex A ℕ ⥤ SimplicialObject A) K L =
      e.inv.app (Γ₀.obj K ⊗ Γ₀.obj L) ≫ Γ₀.map (normalizedTensorAlexanderWhitney e _ _ ≫
        ((compIso e).hom.app K ⊗ₘ (compIso e).hom.app L)) :=
  letI := normalizedChainsOplaxMonoidal e
  ((adjunction e).rightAdjointLaxMonoidal_μ K L).trans (Adjunction.homEquiv_unit _ _ _ _)

private lemma gammaLaxMonoidal_ε_self :
    letI := gammaLaxMonoidal e
    ε (Γ₀ : ChainComplex A ℕ ⥤ SimplicialObject A) =
      e.inv.app (𝟙_ _) ≫ Γ₀.map (normalizedChainsUnitHom e) :=
  letI := normalizedChainsOplaxMonoidal e
  ((adjunction e).rightAdjointLaxMonoidal_ε).trans (Adjunction.homEquiv_unit _ _ _ _)

/-- The chain map that corresponds to the structure map of `Γ₀` does not depend on the normalized
chain complex functor. -/
private lemma map_gamma_r_μ (K L : ChainComplex A ℕ) :
    AlternatingFaceMapComplex.map (e.inv.app (Γ₀.obj K ⊗ Γ₀.obj L) ≫
        Γ₀.map (normalizedTensorAlexanderWhitney e _ _ ≫
          ((compIso e).hom.app K ⊗ₘ (compIso e).hom.app L))) ≫ (gamma (K ⊗ L)).r =
      tensorAlexanderWhitney (Γ₀.obj K) (Γ₀.obj L) ≫ ((gamma K).r ⊗ₘ (gamma L).r) := by
  refine (map_inv_comp_map_gamma_r e _).trans ((Category.assoc _ _ _).symm.trans ?_)
  rw [projection_comp_normalizedTensorAlexanderWhitney, Category.assoc]
  refine congrArg (_ ≫ ·) ((tensorHom_comp_tensorHom _ _ _ _).trans ?_)
  exact congrArg₂ (· ⊗ₘ ·) (projection_comp_compIso_hom_app e K)
    (projection_comp_compIso_hom_app e L)

variable {N' : SimplicialObject A ⥤ ChainComplex A ℕ} (e' : N' ⋙ Γ₀ ≅ 𝟭 (SimplicialObject A))

/-- The structure map of the lax monoidal functor `Γ₀` is given by the same formula for every
normalized chain complex functor. So the structure does not depend on the choice of this functor. -/
theorem gammaLaxMonoidal_μ (K L : ChainComplex A ℕ) :
    letI := gammaLaxMonoidal e
    μ (Γ₀ : ChainComplex A ℕ ⥤ SimplicialObject A) K L =
      e'.inv.app (Γ₀.obj K ⊗ Γ₀.obj L) ≫ Γ₀.map (normalizedTensorAlexanderWhitney e' _ _ ≫
        ((compIso e').hom.app K ⊗ₘ (compIso e').hom.app L)) :=
  (gammaLaxMonoidal_μ_self e K L).trans
    (hom_ext_map_gamma_r e ((map_gamma_r_μ e K L).trans (map_gamma_r_μ e' K L).symm))

/-- The unit map of the lax monoidal functor `Γ₀` is given by the same formula for every normalized
chain complex functor. -/
theorem gammaLaxMonoidal_ε :
    letI := gammaLaxMonoidal e
    ε (Γ₀ : ChainComplex A ℕ ⥤ SimplicialObject A) =
      e'.inv.app (𝟙_ _) ≫ Γ₀.map (normalizedChainsUnitHom e') :=
  (gammaLaxMonoidal_ε_self e).trans (hom_ext_map_gamma_r e
    ((map_inv_comp_map_gamma_r e _).trans ((projection_comp_normalizedChainsUnitHom e).trans
      ((map_inv_comp_map_gamma_r e' _).trans (projection_comp_normalizedChainsUnitHom e')).symm)))

end Normalized

end HigherAlgebra.DoldKan
