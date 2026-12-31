module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Configuration spaces

Let `I` be a set and `M` be a topological space. The configuration space `ConfigurationSpace I M`
is the space `{ f : I → M // Function.Injective f }` of injective maps `I → M`, endowed with the
subspace topology inherited from the product topology on `I → M`.

This module establishes the basic point-set topological properties of configuration spaces
(Higher Algebra, Definition 5.1.1.2):
* for finite `I` and Hausdorff `M`, the set of injective maps is open in `I → M`;
* precomposition along an injection `p : J → I` is continuous, and along a bijection `e : J ≃ I`
  it defines a homeomorphism `ConfigurationSpace I M ≃ₜ ConfigurationSpace J M`;
* for empty `I`, `ConfigurationSpace I M` is homeomorphic to a one-point space;
* for a unique index type `I`, evaluation at `default` gives a homeomorphism
  `ConfigurationSpace I M ≃ₜ M`;
* for `p ∈ ConfigurationSpace J M`, the fiber of restriction `ConfigurationSpace (I ⊕ J) M →
  ConfigurationSpace J M` over `p` is homeomorphic to
  `ConfigurationSpace I { x : M // x ∉ Set.range p.1 }`.
-/

public section

universe u v

namespace HigherAlgebra.Topology

/-- The configuration space `Conf(I; M)` of injective maps `I → M`, equipped with the subspace
topology inherited from `I → M`. -/
abbrev ConfigurationSpace (I : Type u) (M : Type v) : Type (max u v) :=
  { f : I → M // Function.Injective f }

/-- For finite `I` and Hausdorff `M`, the injective maps form an open subset of `I → M`. -/
theorem isOpen_injective (I : Type u) [Finite I] (M : Type v) [TopologicalSpace M] [T2Space M] :
    IsOpen { f : I → M | Function.Injective f } := by
  have h : { f : I → M | Function.Injective f } =
      ⋂ (i : I), ⋂ (j : I), ⋂ (_ : i ≠ j), { f : I → M | f i ≠ f j } := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ne_eq]
    exact ⟨fun hf i j hij h ↦ hij (hf h), fun hf i j h ↦ by_contra fun hij ↦ hf i j hij h⟩
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦
      (isClosed_eq (continuous_apply i) (continuous_apply j)).isOpen_compl

/-- Precomposition along an injection `p : J → I` defines a continuous map
`Conf(I; M) → Conf(J; M)`. -/
theorem continuous_precomp {I J : Type u} {M : Type v} [TopologicalSpace M]
    (p : J → I) (hp : Function.Injective p) :
    Continuous (fun f : ConfigurationSpace I M ↦
      (⟨f.1 ∘ p, f.2.comp hp⟩ : ConfigurationSpace J M)) := by
  refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
  exact (continuous_apply (p j)).comp continuous_subtype_val

/-- Precomposition along a bijection `e : J ≃ I` defines a homeomorphism
`Conf(I; M) ≃ₜ Conf(J; M)`. -/
def precompHomeomorph {I J : Type u} {M : Type v} [TopologicalSpace M] (e : J ≃ I) :
    ConfigurationSpace I M ≃ₜ ConfigurationSpace J M where
  toFun f := ⟨f.1 ∘ e, f.2.comp e.injective⟩
  invFun g := ⟨g.1 ∘ e.symm, g.2.comp e.symm.injective⟩
  left_inv f := Subtype.ext (funext fun i ↦ congrArg f.1 (e.apply_symm_apply i))
  right_inv g := Subtype.ext (funext fun j ↦ congrArg g.1 (e.symm_apply_apply j))
  continuous_toFun := continuous_precomp e e.injective
  continuous_invFun := continuous_precomp e.symm e.symm.injective

@[simp]
theorem precompHomeomorph_coe {I J : Type u} {M : Type v} [TopologicalSpace M]
    (e : J ≃ I) (f : ConfigurationSpace I M) :
    (precompHomeomorph e f).1 = f.1 ∘ e := by
  rfl

/-- For empty `I`, the configuration space `Conf(I; M)` is homeomorphic to a one-point space. -/
def isEmptyHomeomorph (I : Type u) [IsEmpty I] (M : Type v) [TopologicalSpace M] :
    ConfigurationSpace I M ≃ₜ PUnit.{max u v + 1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨isEmptyElim, isEmptyElim⟩
  left_inv _ := Subtype.ext (funext isEmptyElim)
  right_inv _ := rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- For a unique index type `I`, evaluation at `default` gives a homeomorphism
`Conf(I; M) ≃ₜ M`. -/
def evalUniqueHomeomorph (I : Type u) [Unique I] (M : Type v) [TopologicalSpace M] :
    ConfigurationSpace I M ≃ₜ M where
  toFun f := f.1 default
  invFun x := ⟨fun _ ↦ x, fun i j _ ↦ Subsingleton.elim i j⟩
  left_inv f := Subtype.ext (funext fun i ↦ congrArg f.1 (Unique.eq_default i).symm)
  right_inv _ := rfl
  continuous_toFun := (continuous_apply default).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ ↦ continuous_id) _

@[simp]
theorem evalUniqueHomeomorph_apply (I : Type u) [Unique I] (M : Type v) [TopologicalSpace M]
    (f : ConfigurationSpace I M) :
    evalUniqueHomeomorph I M f = f.1 default := by
  rfl

/-- For `p ∈ Conf(J; M)`, the fiber of the restriction map `Conf(I ⊕ J; M) → Conf(J; M)` over `p`
is homeomorphic via restriction to `I` to `Conf(I; M \ range p)`. -/
def fiberHomeomorph {I J : Type u} {M : Type v} [TopologicalSpace M]
    (p : ConfigurationSpace J M) :
    { f : ConfigurationSpace (I ⊕ J) M // ∀ j : J, f.1 (Sum.inr j) = p.1 j } ≃ₜ
      ConfigurationSpace I { x : M // x ∉ Set.range p.1 } where
  toFun f :=
    ⟨fun i ↦ ⟨f.1.1 (Sum.inl i), by
        rintro ⟨j, hj⟩
        have h : f.1.1 (Sum.inr j) = f.1.1 (Sum.inl i) := (f.2 j).trans hj
        exact Sum.inr_ne_inl (f.1.2 h)⟩,
      fun i₁ i₂ h ↦ Sum.inl.inj (f.1.2 (congrArg Subtype.val h))⟩
  invFun g :=
    ⟨⟨Sum.elim (fun i ↦ (g.1 i).1) p.1, by
        rintro (i₁ | j₁) (i₂ | j₂) h
        · exact congrArg Sum.inl (g.2 (Subtype.ext h))
        · exact ((g.1 i₁).2 ⟨j₂, h.symm⟩).elim
        · exact ((g.1 i₂).2 ⟨j₁, h⟩).elim
        · exact congrArg Sum.inr (p.2 h)⟩,
      fun _ ↦ rfl⟩
  left_inv f := Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    cases x with
    | inl i => rfl
    | inr j => exact (f.2 j).symm
  right_inv g := Subtype.ext <| funext fun _ ↦ Subtype.ext rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ Continuous.subtype_mk ?_ _) _
    exact ((continuous_apply (Sum.inl i)).comp continuous_subtype_val).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun x ↦ ?_) _) _
    cases x with
    | inl i => exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
    | inr j => exact continuous_const

@[simp]
theorem fiberHomeomorph_apply_coe {I J : Type u} {M : Type v} [TopologicalSpace M]
    (p : ConfigurationSpace J M)
    (f : { f : ConfigurationSpace (I ⊕ J) M // ∀ j : J, f.1 (Sum.inr j) = p.1 j }) (i : I) :
    ((fiberHomeomorph p f).1 i).1 = f.1.1 (Sum.inl i) := by
  rfl

/-- Summary of the basic structural properties of configuration spaces `Conf(I; M)` for any
Hausdorff topological space `M` (Higher Algebra, Definition 5.1.1.2). -/
theorem configurationSpace_structural_properties (M : Type v) [TopologicalSpace M] [T2Space M] :
    (∀ (I : Type u) [Finite I], IsOpen { f : I → M | Function.Injective f }) ∧
    (∀ (I J : Type u) [Finite I] [Finite J] (p : J → I) (hp : Function.Injective p),
      Continuous (fun f : ConfigurationSpace I M ↦
        (⟨f.1 ∘ p, f.2.comp hp⟩ : ConfigurationSpace J M))) ∧
    (∀ (I J : Type u) [Finite I] [Finite J] (e : J ≃ I),
      ∃ h : ConfigurationSpace I M ≃ₜ ConfigurationSpace J M,
        ∀ f : ConfigurationSpace I M, (h f).1 = f.1 ∘ e) ∧
    (∀ (I : Type u) [IsEmpty I],
      Nonempty (ConfigurationSpace I M ≃ₜ PUnit.{max u v + 1})) ∧
    (∀ (I : Type u) [Unique I],
      ∃ h : ConfigurationSpace I M ≃ₜ M, ∀ f : ConfigurationSpace I M, h f = f.1 default) ∧
    ∀ (I J : Type u) [Finite I] [Finite J] (p : ConfigurationSpace J M),
      ∃ h : { f : ConfigurationSpace (I ⊕ J) M // ∀ j : J, f.1 (Sum.inr j) = p.1 j } ≃ₜ
          ConfigurationSpace I { x : M // x ∉ Set.range p.1 },
        ∀ f (i : I), ((h f).1 i).1 = f.1.1 (Sum.inl i) :=
  ⟨fun I _ ↦ isOpen_injective I M,
    fun _ _ _ _ p hp ↦ continuous_precomp p hp,
    fun _ _ _ _ e ↦ ⟨precompHomeomorph e, precompHomeomorph_coe e⟩,
    fun I _ ↦ ⟨isEmptyHomeomorph I M⟩,
    fun I _ ↦ ⟨evalUniqueHomeomorph I M, evalUniqueHomeomorph_apply I M⟩,
    fun _ _ _ _ p ↦ ⟨fiberHomeomorph p, fiberHomeomorph_apply_coe p⟩⟩

end HigherAlgebra.Topology
