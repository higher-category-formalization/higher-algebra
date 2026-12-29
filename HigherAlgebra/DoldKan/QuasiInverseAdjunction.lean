module

public import HigherAlgebra.DoldKan.QuasiInverse

/-!
# The adjunction between a normalized chain complex functor and the Dold–Kan construction

Let `N` be a functor with an isomorphism `e : N ⋙ Γ₀ ≅ 𝟭 _`. Then `N` is left adjoint to `Γ₀`. The
unit is the inverse of `e`, and the counit is `compIso e`, which `Γ₀` sends to `e`.

A map `g : X ⟶ Γ₀.obj L` is determined by the chain map `K[X] ⟶ L` that is the composite of
`K[g]` and the projection to the normalization `L` of `Γ₀.obj L`. If `g` corresponds to
`h : N.obj X ⟶ L` under the adjunction, then this chain map is the projection `K[X] ⟶ N.obj X`,
followed by `h`. So one can compare maps that are constructed from different choices of `N`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial DoldKan

universe v u

namespace HigherAlgebra.DoldKan.Normalization

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C]

/-- The projection from the alternating face map complex of `Γ₀.obj L` to `L` is natural. -/
@[reassoc]
theorem map_gamma_r {L M : ChainComplex C ℕ} (f : L ⟶ M) :
    AlternatingFaceMapComplex.map (Γ₀.map f) ≫ (gamma M).r = (gamma L).r ≫ f :=
  r_naturality _ _ (gamma_naturality f)

variable {N : SimplicialObject C ⥤ ChainComplex C ℕ} (e : N ⋙ Γ₀ ≅ 𝟭 (SimplicialObject C))

/-- The projection to `N.obj X`, in terms of the one for `Γ₀.obj (N.obj X)`. -/
theorem projection_app (X : SimplicialObject C) :
    (projection e).app X = AlternatingFaceMapComplex.map (e.inv.app X) ≫ (gamma (N.obj X)).r := by
  rfl

/-- The projection to `N.obj X` is an epimorphism. -/
instance epi_projection_app (X : SimplicialObject C) : Epi ((projection e).app X) :=
  (SplitEpi.mk _ (ofQuasiInverse e X).retract).epi

/-- Let `h` be a map from `N.obj X` to `L` and let `g` be the corresponding map from `X` to
`Γ₀.obj L`. The composite of `K[g]` with the projection to `L` is the projection to `N.obj X`,
followed by `h`. -/
theorem map_inv_comp_map_gamma_r {X : SimplicialObject C} {L : ChainComplex C ℕ}
    (h : N.obj X ⟶ L) :
    AlternatingFaceMapComplex.map (e.inv.app X ≫ Γ₀.map h) ≫ (gamma L).r =
      (projection e).app X ≫ h := by
  have : AlternatingFaceMapComplex.map (e.inv.app X ≫ Γ₀.map h) =
      AlternatingFaceMapComplex.map (e.inv.app X) ≫ AlternatingFaceMapComplex.map (Γ₀.map h) :=
    (alternatingFaceMapComplex C).map_comp _ _
  rw [this, Category.assoc]
  exact (congrArg (_ ≫ ·) (map_gamma_r h)).trans (Category.assoc _ _ _).symm

include e in
/-- Maps to `Γ₀.obj L` are determined by the chain maps to `L` that they induce. -/
theorem hom_ext_map_gamma_r {X : SimplicialObject C} {L : ChainComplex C ℕ} {f g : X ⟶ Γ₀.obj L}
    (h : AlternatingFaceMapComplex.map f ≫ (gamma L).r =
      AlternatingFaceMapComplex.map g ≫ (gamma L).r) : f = g := by
  have hP (f : X ⟶ Γ₀.obj L) : (ofQuasiInverse e X).i ≫ AlternatingFaceMapComplex.map f =
      (ofQuasiInverse e X).i ≫ (AlternatingFaceMapComplex.map f ≫ (gamma L).r) ≫ (gamma L).i := by
    have hf : AlternatingFaceMapComplex.map f ≫ PInfty =
        PInfty ≫ AlternatingFaceMapComplex.map f := (natTransPInfty C).naturality f
    rw [Category.assoc, r_i, hf, i_PInfty_assoc]
  have hN : N.map f = N.map g := by
    have : Mono (ofQuasiInverse e (Γ₀.obj L)).i :=
      (SplitMono.mk _ (ofQuasiInverse e (Γ₀.obj L)).retract).mono
    rw [← cancel_mono (ofQuasiInverse e (Γ₀.obj L)).i, ofQuasiInverse_naturality,
      ofQuasiInverse_naturality, hP f, hP g, h]
  have hf := e.inv.naturality f
  have hg := e.inv.naturality g
  rw [← cancel_mono (e.inv.app (Γ₀.obj L))]
  refine hf.trans (Eq.trans ?_ hg.symm)
  exact congrArg (e.inv.app X ≫ Γ₀.map ·) hN

/-- The functor `Γ₀` sends the isomorphism `compIso e` to `e`. -/
theorem map_compIso_hom_app (L : ChainComplex C ℕ) :
    Γ₀.map ((compIso e).hom.app L) = e.hom.app (Γ₀.obj L) := by
  refine hom_ext_map_gamma_r e ((map_gamma_r _).trans ?_)
  let f : Γ₀.obj (N.obj (Γ₀.obj L)) ⟶ Γ₀.obj L := e.hom.app (Γ₀.obj L)
  have h : (compIso e).hom.app L =
      (gamma (N.obj (Γ₀.obj L))).i ≫ AlternatingFaceMapComplex.map f ≫ (gamma L).r :=
    Category.assoc _ _ _
  have h' : AlternatingFaceMapComplex.map f ≫ PInfty = PInfty ≫ AlternatingFaceMapComplex.map f :=
    (natTransPInfty C).naturality f
  refine (congrArg (_ ≫ ·) h).trans ?_
  change (gamma (N.obj (Γ₀.obj L))).r ≫ _ = AlternatingFaceMapComplex.map f ≫ (gamma L).r
  rw [r_i_assoc, ← reassoc_of% h', PInfty_r]

/-- On the projection from the alternating face map complex of `Γ₀.obj L` the isomorphism
`compIso e` is the projection to `L`. -/
@[reassoc]
theorem projection_comp_compIso_hom_app (L : ChainComplex C ℕ) :
    (projection e).app (Γ₀.obj L) ≫ (compIso e).hom.app L = (gamma L).r := by
  have h : e.inv.app (Γ₀.obj L) ≫ Γ₀.map ((compIso e).hom.app L) = 𝟙 _ :=
    (congrArg (_ ≫ ·) (map_compIso_hom_app e L)).trans (e.inv_hom_id_app _)
  refine (map_inv_comp_map_gamma_r e _).symm.trans ?_
  exact (congrArg (AlternatingFaceMapComplex.map · ≫ (gamma L).r) h).trans
    ((congrArg (· ≫ (gamma L).r) ((alternatingFaceMapComplex C).map_id _)).trans
      (Category.id_comp _))

/-- A functor `N` with `N ⋙ Γ₀ ≅ 𝟭 _` is left adjoint to `Γ₀`. -/
@[expose]
noncomputable def adjunction : N ⊣ Γ₀ :=
  Adjunction.mkOfUnitCounit
    { unit := e.inv
      counit := (compIso e).hom
      left_triangle := by
        ext X : 2
        refine (congrArg (N.map _ ≫ ·) (Category.id_comp _)).trans ?_
        refine (cancel_epi ((projection e).app X)).1 ?_
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          ((projection e).naturality (e.inv.app X)).symm)).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) (projection_comp_compIso_hom_app e (N.obj X))).trans ?_
        exact (Category.comp_id _).symm
      right_triangle := by
        ext L : 2
        refine (congrArg (_ ≫ ·) ((Category.id_comp _).trans (map_compIso_hom_app e L))).trans ?_
        exact e.inv_hom_id_app _ }

end HigherAlgebra.DoldKan.Normalization
