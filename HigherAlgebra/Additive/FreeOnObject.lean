module

public import HigherAlgebra.Additive.Biadditive
import Mathlib.Algebra.Module.BigOperators

/-!
# Additive categories that are free on one object

Let `L` be an additive category with an object `z` such that every endomorphism of `z` is an integer
in a unique way and every object of `L` is a finite direct sum of copies of `z`. We show that `L` is
the free additive category on `z`: for an object `e` of an additive category `E` there is an
additive functor from `L` to `E` that sends `z` to `e`, and it is unique up to a unique isomorphism.

A map between finite direct sums of copies of `z` is a matrix of integers. The functor sends it to
the map between direct sums of copies of `e` with the same matrix. This defines the functor on the
category of the sums `z ⊕ ⋯ ⊕ z`, which is equivalent to `L`.

A natural transformation between additive functors on `L` is determined by its value at `z`, since
the identity of every object is a sum of maps that factor through `z`. The same sum extends a map
between the values at `z` to a natural transformation.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace HigherAlgebra

variable {L : Type u₁} [Category.{v₁} L] [Preadditive L]

/-- An additive category is free on an object `z` if the endomorphisms of `z` are the integers and
every object is a finite direct sum of copies of `z`. -/
structure IsFreeAdditiveOn (z : L) [HasFiniteBiproducts L] : Prop where
  /-- Every endomorphism of `z` is an integer in a unique way. -/
  bijective_zsmul : Function.Bijective fun n : ℤ => n • 𝟙 z
  /-- Every object is a finite direct sum of copies of `z`. -/
  exists_iso_biproduct (x : L) : ∃ n : ℕ, Nonempty (x ≅ ⨁ fun _ : Fin n => z)

namespace IsFreeAdditiveOn

variable {E : Type u₂} [Category.{v₂} E] [Preadditive E]

variable [HasFiniteBiproducts L] {z : L} (hz : IsFreeAdditiveOn z)

include hz

/-- The identity of an object is a finite sum of maps through `z`. -/
theorem exists_sum_eq_id (x : L) :
    ∃ (n : ℕ) (p : Fin n → (x ⟶ z)) (i : Fin n → (z ⟶ x)), ∑ k, p k ≫ i k = 𝟙 x := by
  obtain ⟨n, ⟨e⟩⟩ := hz.exists_iso_biproduct x
  refine ⟨n, fun k => e.hom ≫ biproduct.π _ k, fun k => biproduct.ι (fun _ => z) k ≫ e.inv, ?_⟩
  have h (k : Fin n) : (e.hom ≫ biproduct.π _ k) ≫ biproduct.ι (fun _ => z) k ≫ e.inv =
      e.hom ≫ (biproduct.π _ k ≫ biproduct.ι (fun _ => z) k) ≫ e.inv := by
    simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun k _ => h k, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    biproduct.total, Category.id_comp, e.hom_inv_id]

/-- The integer that belongs to an endomorphism of `z`. -/
private noncomputable def coeff : (z ⟶ z) ≃+ ℤ :=
  (AddEquiv.ofBijective (smulAddHom ℤ (z ⟶ z) |>.flip (𝟙 z)) hz.bijective_zsmul).symm

private lemma coeff_zsmul (f : z ⟶ z) : hz.coeff f • 𝟙 z = f :=
  hz.coeff.symm_apply_apply f

private lemma coeff_id : hz.coeff (𝟙 z) = 1 :=
  hz.coeff.eq_symm_apply.1 (one_smul ℤ (𝟙 z)).symm

private lemma coeff_comp (f g : z ⟶ z) : hz.coeff (f ≫ g) = hz.coeff f * hz.coeff g := by
  conv_lhs => rw [← hz.coeff_zsmul f, Preadditive.zsmul_comp, Category.id_comp, map_zsmul]
  rfl

/-- The additive functor on the finite direct sums of copies of `z` that replaces `z` by `e`. It
sends the map given by a matrix of integers to the map given by the same matrix. -/
private noncomputable def matrixFunctor [HasFiniteBiproducts E] (e : E) :
    InducedCategory L (fun n : ℕ => ⨁ fun _ : Fin n => z) ⥤ E where
  obj n := ⨁ fun _ : Fin n => e
  map f := biproduct.matrix fun j k => hz.coeff (biproduct.components f.hom j k) • 𝟙 e
  map_id n := by
    refine biproduct.hom_ext _ _ fun k => biproduct.hom_ext' _ _ fun j => ?_
    rw [Category.id_comp, biproduct.matrix_π, biproduct.ι_desc, InducedCategory.id_hom,
      biproduct.components, Category.id_comp, biproduct.ι_π, biproduct.ι_π]
    split_ifs with h
    · subst h
      exact (congrArg (· • 𝟙 e) hz.coeff_id).trans (one_smul _ _)
    · rw [map_zero, zero_smul]
  map_comp {n m l} f g := by
    refine biproduct.hom_ext _ _ fun k => biproduct.hom_ext' _ _ fun j => ?_
    have h : biproduct.components (f ≫ g).hom j k = ∑ i, biproduct.components f.hom j i ≫
        biproduct.components g.hom i k := by
      have h (i : Fin m) : biproduct.components f.hom j i ≫ biproduct.components g.hom i k =
          (biproduct.ι _ j ≫ f.hom) ≫ (biproduct.π _ i ≫ biproduct.ι (fun _ => z) i) ≫
            g.hom ≫ biproduct.π _ k := by
        simp only [biproduct.components, Category.assoc]
      rw [Finset.sum_congr rfl fun i _ => h i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
        biproduct.total, Category.id_comp, InducedCategory.comp_hom, biproduct.components]
      simp only [Category.assoc]
    rw [Category.assoc, biproduct.matrix_π, biproduct.ι_desc, biproduct.matrix_π,
      biproduct.matrix_desc, biproduct.ι_desc, h, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp, Category.id_comp, smul_smul, coeff_comp]

private lemma additive_matrixFunctor [HasFiniteBiproducts E] (e : E) :
    (hz.matrixFunctor e).Additive := ⟨fun {n m f g} => by
  have h (j k) : biproduct.components (f + g).hom j k =
      biproduct.components f.hom j k + biproduct.components g.hom j k :=
    (congrArg (_ ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans (Preadditive.comp_add _ _ _ _ _ _)
  have h' {n m : ℕ} (a b : Fin n → Fin m → (e ⟶ e)) :
      biproduct.matrix (fun j k => a j k + b j k) = biproduct.matrix a + biproduct.matrix b :=
    biproduct.hom_ext _ _ fun k => biproduct.hom_ext' _ _ fun j => by simp
  refine Eq.trans (congrArg biproduct.matrix (funext₂ fun j k => ?_)) (h' _ _)
  rw [h, map_add, add_smul]⟩

/-- For every object `e` of an additive category there is an additive functor that sends `z` to
`e`. -/
theorem exists_functor [HasFiniteBiproducts E] (e : E) :
    ∃ F : L ⥤ E, F.Additive ∧ Nonempty (F.obj z ≅ e) := by
  let G := inducedFunctor fun n : ℕ => ⨁ fun _ : Fin n => z
  have : G.EssSurj := ⟨fun x => by
    obtain ⟨n, ⟨f⟩⟩ := hz.exists_iso_biproduct x
    exact ⟨n, ⟨f.symm⟩⟩⟩
  have : G.IsEquivalence := { }
  have : G.Additive := ⟨rfl⟩
  have : G.asEquivalence.functor.Additive := this
  have : G.inv.Additive := G.asEquivalence.inverse_additive
  have := hz.additive_matrixFunctor e
  refine ⟨G.inv ⋙ hz.matrixFunctor e, inferInstance, ⟨?_⟩⟩
  let i₁ : z ≅ G.obj (1 : ℕ) := (biproductUniqueIso fun _ : Fin 1 => z).symm
  exact (hz.matrixFunctor e).mapIso (G.inv.mapIso i₁ ≪≫ G.asEquivalence.unitIso.symm.app (1 : ℕ)) ≪≫
    biproductUniqueIso fun _ : Fin 1 => e

variable {F G : L ⥤ E} [F.Additive] [G.Additive]

omit [G.Additive] in
/-- A natural transformation between additive functors is determined by its value at `z`. -/
theorem natTrans_ext {φ ψ : F ⟶ G} (h : φ.app z = ψ.app z) : φ = ψ := by
  ext x
  obtain ⟨n, p, i, hpi⟩ := hz.exists_sum_eq_id x
  rw [← Category.id_comp (φ.app x), ← Category.id_comp (ψ.app x), ← F.map_id, ← hpi, F.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [F.map_comp, Category.assoc, Category.assoc, φ.naturality, ψ.naturality, h]

/-- Every map between the values at `z` of two additive functors extends to a natural
transformation. -/
theorem exists_natTrans (τ : F.obj z ⟶ G.obj z) : ∃ φ : F ⟶ G, φ.app z = τ := by
  choose n p i hpi using hz.exists_sum_eq_id
  have hτ (f : z ⟶ z) : F.map f ≫ τ = τ ≫ G.map f := by
    obtain ⟨n, rfl⟩ := hz.bijective_zsmul.2 f
    simp [F.map_zsmul, G.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  let φ (x : L) : F.obj x ⟶ G.obj x := ∑ k, F.map (p x k) ≫ τ ≫ G.map (i x k)
  have key {x : L} (f : z ⟶ x) : F.map f ≫ φ x = τ ≫ G.map f := by
    rw [Preadditive.comp_sum]
    have h (k) : F.map f ≫ F.map (p x k) ≫ τ ≫ G.map (i x k) = τ ≫ G.map (f ≫ p x k ≫ i x k) := by
      rw [← F.map_comp_assoc, reassoc_of% hτ, ← G.map_comp, Category.assoc]
    rw [Finset.sum_congr rfl fun k _ => h k, ← Preadditive.comp_sum, ← G.map_sum,
      ← Preadditive.comp_sum, hpi, Category.comp_id]
  refine ⟨{ app := φ, naturality := fun x y f => ?_ }, ?_⟩
  · have h : F.map f = ∑ k, F.map (p x k) ≫ F.map (i x k ≫ f) := by
      simp only [← F.map_comp, ← Category.assoc, ← F.map_sum, ← Preadditive.sum_comp, hpi,
        Category.id_comp]
    rw [h, Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Category.assoc, key, G.map_comp, Category.assoc, Category.assoc]
  · have h := key (𝟙 z)
    rwa [F.map_id, G.map_id, Category.id_comp, Category.comp_id] at h

/-- Every isomorphism between the values at `z` of two additive functors extends to a unique
isomorphism of the functors. -/
theorem existsUnique_iso (τ : F.obj z ≅ G.obj z) : ∃! φ : F ≅ G, φ.hom.app z = τ.hom := by
  obtain ⟨φ, hφ⟩ := hz.exists_natTrans τ.hom
  obtain ⟨ψ, hψ⟩ := hz.exists_natTrans τ.inv
  refine ⟨⟨φ, ψ, hz.natTrans_ext ?_, hz.natTrans_ext ?_⟩, hφ, fun χ hχ => ?_⟩
  · rw [NatTrans.comp_app, hφ, hψ, τ.hom_inv_id, NatTrans.id_app]
  · rw [NatTrans.comp_app, hφ, hψ, τ.inv_hom_id, NatTrans.id_app]
  · exact Iso.ext (hz.natTrans_ext (hχ.trans hφ.symm))

end IsFreeAdditiveOn

end HigherAlgebra
