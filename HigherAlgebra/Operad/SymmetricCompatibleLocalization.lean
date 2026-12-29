module

public import HigherAlgebra.Operad.CompatibleLocalization
import HigherAlgebra.Localization.ProductTests
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.SymmetricMonoidalSubcategory
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.SheafStalks

/-!
# Localizations of symmetric monoidal ∞-categories

Let `q : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category and let `L` be a functor from the fiber
over `⟨1⟩` to itself. The functor `L` is compatible with all operations of `q` if and only if tensor
products with a fixed object in the second variable preserve the edges inverted by `L`
(`isCompatibleFamily_id_iff`).

For the proof, a family of edges is changed in one variable `j` at a time. The operation of arity
`n` is divided through the morphism `⟨n⟩ ⟶ ⟨2⟩` that sends `j` to the first element and all others
to the second one. The second component of the image in the product of two fibers is an equivalence,
because the other edges are constant.
-/

public section

open CategoryTheory HigherAlgebra.Localization HigherAlgebra.Quasicategory HomotopicalAlgebra Limits
  MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.FinitePointed (allToOne ρ)
open HigherToposTheory (AreHomotopic IsCocartesianFibration IsEquivalenceEdge
  isEquivalenceEdge_iff_of_areHomotopic)
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.UniversalToposSheafMorphisms (IsEquivalenceEdge.comp_functor
  isEquivalenceEdge_const)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-! ### Morphisms of finite pointed sets -/

section

private theorem hom_ext {M N : FinitePointed.{u}} {f g : M ⟶ N}
    (h : ∀ i, f.toFun (some i) = g.toFun (some i)) : f = g := by
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact f.map_point.trans g.map_point.symm
  | some i => exact h i

private theorem ρ_some (N : FinitePointed.{u}) (i j : ULift.{u} (Fin N.arity)) :
    (ρ N i).toFun (some j) = if j = i then some ⟨0⟩ else none := by
  change (if some j = some i then _ else _) = _
  simp only [Option.some.injEq]

variable {N : FinitePointed.{u}} (j : ULift.{u} (Fin N.arity))

/-- The active morphism that sends `j` to the first element and the others to the second one. -/
private def splitAt : N ⟶ FinitePointed.obj 2 :=
  ⟨Option.map fun i ↦ if i = j then ⟨0⟩ else ⟨1⟩, rfl⟩

/-- The pointed set of the elements different from `j`. -/
private noncomputable def others : FinitePointed.{u} := FinitePointed.obj (Nat.card {i // i ≠ j})

/-- The numbering of the elements different from `j`. -/
private noncomputable def othersEquiv : {i // i ≠ j} ≃ Fin (others j).arity := Finite.equivFin _

/-- The inert morphism that forgets `j`. -/
private noncomputable def forget : N ⟶ others j :=
  ⟨fun x ↦ x.bind fun i ↦ if h : i = j then none else some ⟨othersEquiv j ⟨i, h⟩⟩, rfl⟩

private theorem forget_self : (forget j).toFun (some j) = none := dite_eq_left rfl

private theorem forget_of_ne {i j : ULift.{u} (Fin N.arity)} (h : i ≠ j) :
    (forget j).toFun (some i) = some ⟨othersEquiv j ⟨i, h⟩⟩ := dite_eq_right h

private theorem splitAt_ρ_zero : splitAt j ≫ ρ (FinitePointed.obj 2) ⟨0⟩ = ρ N j := by
  refine hom_ext fun i ↦ ?_
  change (ρ (FinitePointed.obj 2) ⟨0⟩).toFun (some (if i = j then ⟨0⟩ else ⟨1⟩)) = _
  rw [ρ_some, ρ_some]
  by_cases h : i = j <;> simp [h]

private theorem splitAt_ρ_one :
    splitAt j ≫ ρ (FinitePointed.obj 2) ⟨1⟩ = forget j ≫ allToOne _ := by
  refine hom_ext fun i ↦ ?_
  change (ρ (FinitePointed.obj 2) ⟨1⟩).toFun (some (if i = j then ⟨0⟩ else ⟨1⟩)) =
    (allToOne _).toFun ((forget j).toFun (some i))
  rw [ρ_some]
  by_cases h : i = j
  · subst h
    rw [forget_self]
    simp
    rfl
  · rw [forget_of_ne h]
    simp [h]
    rfl

private theorem splitAt_allToOne : splitAt j ≫ allToOne _ = allToOne N := hom_ext fun _ ↦ rfl

private theorem forget_ρ (i : ULift.{u} (Fin (others j).arity)) :
    forget j ≫ ρ _ i = ρ N ((othersEquiv j).symm i.down).1 := by
  refine hom_ext fun k ↦ ?_
  change (ρ (others j) i).toFun ((forget j).toFun (some k)) = _
  rw [ρ_some]
  by_cases h : k = j
  · subst h
    rw [forget_self, ite_eq_right (Ne.symm ((othersEquiv k).symm i.down).2)]
    rfl
  · have : (⟨othersEquiv j ⟨k, h⟩⟩ : ULift.{u} (Fin (others j).arity)) = i ↔
        k = ((othersEquiv j).symm i.down).1 := by
      rw [ULift.ext_iff, ← Equiv.eq_symm_apply, Subtype.ext_iff]
    rw [forget_of_ne h, ρ_some]
    simp only [this]

end

/-! ### Edges in a product of fibers -/

/-- An equivalence of quasicategories detects equivalences. -/
private theorem isEquivalenceEdge_of_comp {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {F : A ⟶ B} (hF : categoricalEquivalences F) {k : (Δ[1] : SSet.{u}) ⟶ A}
    (hk : IsEquivalenceEdge (k ≫ F)) : IsEquivalenceEdge k := by
  obtain ⟨E, hE, -⟩ := (SSet.categoricalEquivalences_iff_exists_inverse F).1 hF
  have h := (isEquivalenceEdge_iff_of_areHomotopic
    (((HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hE).comp_left k)).1 (by
      rw [← Category.assoc]
      exact IsEquivalenceEdge.comp_functor hk E)
  rwa [Category.comp_id] at h

/-- Let `E` be a homotopy section of a functor to a product with components `F i`. The image of a
family `k` under `E` and `F i` is an equivalence if and only if `k i` is one. -/
private theorem isEquivalenceEdge_component_iff {J : Type u} {A : J → SSet.{u}} {B C : SSet.{u}}
    [C.Quasicategory] {E : (∏ᶜ A) ⟶ B} {F : ∀ i, B ⟶ A i} (hE : AreHomotopic (E ≫ Pi.lift F) (𝟙 _))
    (k : ∀ i, (Δ[1] : SSet.{u}) ⟶ A i) (i : J) {F' : B ⟶ A i} (hF' : AreHomotopic F' (F i))
    (M : A i ⟶ C) :
    IsEquivalenceEdge (((Pi.lift k ≫ E) ≫ F') ≫ M) ↔ IsEquivalenceEdge (k i ≫ M) := by
  have h₁ := hE.comp_right (Pi.π A i)
  rw [Category.assoc, Limits.Pi.lift_comp_π, Category.id_comp] at h₁
  have h := isEquivalenceEdge_iff_of_areHomotopic
    ((((hF'.comp_left E).trans h₁).comp_right M).comp_left (Pi.lift k))
  rw [← Category.assoc (Pi.lift k) (Pi.π A i), Limits.Pi.lift_comp_π] at h
  simpa only [Category.assoc] using h

variable {X O : SSet.{u}} [X.Quasicategory] {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O}

/-- A family `k` of edges in the fibers over the components of a direct sum `T` comes from an edge
`w` of the fiber over `T`, up to equivalence. Every tensor functor sends `k` to the image of `w`
under a transport, up to equivalence. -/
private theorem exists_edge_of_family [O.Quasicategory] (hr : IsInfinityOperad r)
    (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r)) {N : FinitePointed.{u}}
    {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌} {g : ∀ i, Edge T (T' i)} {f : Edge T U}
    (hT : IsDirectSum r T' T g) {K : (∏ᶜ fun i ↦ strictFiber p (T' i)) ⟶ strictFiber p U}
    (hK : IsTensorFunctor p g f K) (k : ∀ i, (Δ[1] : SSet.{u}) ⟶ strictFiber p (T' i)) :
    ∃ w : (Δ[1] : SSet.{u}) ⟶ strictFiber p T,
      (∀ i F, (∃ H, IsEdgeTransport p (g i) F H) →
        ∀ M : strictFiber p (T' i) ⟶ strictFiber p (T' i),
          IsEquivalenceEdge ((w ≫ F) ≫ M) ↔ IsEquivalenceEdge (k i ≫ M)) ∧
      ∀ B, (∃ H, IsEdgeTransport p f B H) → ∀ M : strictFiber p U ⟶ strictFiber p U,
        IsEquivalenceEdge ((Pi.lift k ≫ K) ≫ M) ↔ IsEquivalenceEdge ((w ≫ B) ≫ M) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  have : (∏ᶜ fun i ↦ strictFiber p (T' i)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  obtain ⟨F, B, hF, ⟨_, hB⟩, hFB⟩ := hK
  obtain ⟨E, -, hE⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1
    (hr.categoricalEquivalences_lift hp hq hT hF)
  have hE := (HigherToposTheory.areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hE
  refine ⟨Pi.lift k ≫ E, fun i F' ⟨_, hF'⟩ M ↦ ?_, fun B' ⟨_, hB'⟩ M ↦ ?_⟩
  · exact isEquivalenceEdge_component_iff hE k i (hF'.areHomotopic hp (hF i).choose_spec) M
  · have h₁ := hE.comp_right K
    rw [Category.id_comp, Category.assoc] at h₁
    have h₂ := (h₁.symm.trans ((hFB.trans (hB.areHomotopic hp hB')).comp_left E)).comp_right M
    simpa only [Category.assoc] using
      isEquivalenceEdge_iff_of_areHomotopic (h₂.comp_left (Pi.lift k))

/-! ### Reduction to the arity two -/

private theorem piLift_comp_two {A C D : SSet.{u}} (k : ULift.{u} (Fin 2) → (A ⟶ C))
    (G : C ⊗ C ⟶ D) :
    Pi.lift k ≫ lift (Pi.π (fun _ ↦ C) ⟨0⟩) (Pi.π (fun _ ↦ C) ⟨1⟩) ≫ G =
      lift (k ⟨0⟩) (k ⟨1⟩) ≫ G := by
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Limits.Pi.lift_comp_π,
    Limits.Pi.lift_comp_π]

/-- If tensor products with a fixed object in the second variable preserve the edges inverted by
`L`, then the tensor product of an edge inverted by `L` with an equivalence is inverted by `L`. -/
private theorem isEquivalenceEdge_tensor {C : SSet.{u}} [C.Quasicategory] {L : C ⟶ C}
    {G : C ⊗ C ⟶ C}
    (h : ∀ (f : (Δ[1] : SSet.{u}) ⟶ C) (z : C _⦋0⦌), IsEquivalenceEdge (f ≫ L) →
      IsEquivalenceEdge ((lift f (SSet.const z) ≫ G) ≫ L))
    {k : ULift.{u} (Fin 2) → ((Δ[1] : SSet.{u}) ⟶ C)} (h₀ : IsEquivalenceEdge (k ⟨0⟩ ≫ L))
    (h₁ : IsEquivalenceEdge (k ⟨1⟩)) :
    IsEquivalenceEdge ((Pi.lift k ≫ lift (Pi.π (fun _ ↦ C) ⟨0⟩) (Pi.π (fun _ ↦ C) ⟨1⟩) ≫ G) ≫
      L) := by
  have := (invertsFamilies_iff_oneVariable (C := fun _ : ULift.{u} (Fin 2) ↦ C)
    (fun i ↦ if i = ⟨0⟩ then L else 𝟙 _)
    ((lift (Pi.π (fun _ ↦ C) ⟨0⟩) (Pi.π (fun _ ↦ C) ⟨1⟩) ≫ G) ≫ L)).2 ?_ k ?_
  · simpa only [Category.assoc] using this
  · rintro ⟨j⟩ k hc hj
    rw [← Category.assoc, piLift_comp_two]
    fin_cases j
    · obtain ⟨c, hc⟩ := hc ⟨1⟩ (by simp)
      rw [hc]
      exact h _ c (by simpa using hj)
    · obtain ⟨c, hc⟩ := hc ⟨0⟩ (by simp)
      have w : lift (SSet.const c) (k ⟨1⟩) = k ⟨1⟩ ≫ lift (SSet.const c) (𝟙 C) := by
        rw [CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
      rw [hc, w, Category.assoc, Category.assoc]
      have hj : IsEquivalenceEdge (k ⟨1⟩) := by simpa using hj
      exact IsEquivalenceEdge.comp_functor hj _
  · rintro ⟨i⟩
    fin_cases i
    · simpa using h₀
    · simpa using h₁

/-- Let `S` be a direct sum of two copies of `V`. For a compatible family, a tensor functor for `S`
preserves the edges inverted by `L V` in the first variable. -/
private theorem IsCompatibleFamily.isEquivalenceEdge_tensor_const [O.Quasicategory]
    {L : ∀ T : O _⦋0⦌, strictFiber p T ⟶ strictFiber p T} (h : IsCompatibleFamily r p L)
    (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r))
    {S V : O _⦋0⦌} {g : ULift.{u} (Fin 2) → Edge S V}
    (hS : IsDirectSum r (N := FinitePointed.obj 2) (fun _ ↦ V) S g) {f : Edge S V}
    (hf : EdgeOver r f (allToOne (FinitePointed.obj 2)))
    {G : (strictFiber p V ⊗ strictFiber p V : SSet.{u}) ⟶ strictFiber p V}
    (hG : IsTensorFunctor p g f (lift (Pi.π (fun _ ↦ strictFiber p V) ⟨0⟩)
      (Pi.π (fun _ ↦ strictFiber p V) ⟨1⟩) ≫ G))
    (a : (Δ[1] : SSet.{u}) ⟶ strictFiber p V) (z : (strictFiber p V) _⦋0⦌)
    (ha : IsEquivalenceEdge (a ≫ L V)) :
    IsEquivalenceEdge ((lift a (SSet.const z) ≫ G) ≫ L V) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  obtain ⟨k, hk₀, hk₁⟩ : ∃ k : ULift.{u} (Fin 2) → ((Δ[1] : SSet.{u}) ⟶ strictFiber p V),
      k ⟨0⟩ = a ∧ k ⟨1⟩ = SSet.const z := ⟨fun i ↦ if i = ⟨0⟩ then a else SSet.const z, by simp⟩
  have h' := h.isEquivalenceEdge_comp hr hp hq hS hf hG k (by
    rintro ⟨i⟩
    fin_cases i
    · exact hk₀ ▸ ha
    · change IsEquivalenceEdge (k ⟨1⟩ ≫ L V)
      rw [hk₁, SSet.const_comp]
      exact isEquivalenceEdge_const _)
  have e := piLift_comp_two k G
  rw [hk₀, hk₁] at e
  exact e ▸ h'

/-- Let `T` be a direct sum of copies of `V`, and let `K` be a tensor functor for `f : T ⟶ V`.
Divide `f` through an edge `s` from `T` to a direct sum `S` of two copies of `V`, such that the
first component of `s` is the component `g j` of `T` and the second component of `s` factors
through a direct sum `R` of the other components. Suppose that a tensor functor for `S`
preserves the edges inverted by `L` in the first variable. Then `K` sends a family of edges with
one edge inverted by `L` and constant other edges to an edge inverted by `L`. -/
private theorem isEquivalenceEdge_of_division [O.Quasicategory] (hr : IsInfinityOperad r)
    (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r)) {N M : FinitePointed.{u}}
    {T S R V : O _⦋0⦌} {g : ULift.{u} (Fin N.arity) → Edge T V}
    (hT : IsDirectSum r (fun _ ↦ V) T g) {g₂ : ULift.{u} (Fin 2) → Edge S V}
    {g' : ULift.{u} (Fin M.arity) → Edge R V} (hR : IsDirectSum r (fun _ ↦ V) R g')
    {f e : Edge T V} {f₂ : Edge S V} {m : Edge R V} {s : Edge T S} {d : Edge T R}
    {j : ULift.{u} (Fin N.arity)} (τ : Edge.CompStruct s f₂ f)
    (τ₀ : Edge.CompStruct s (g₂ ⟨0⟩) (g j)) (τ₁ : Edge.CompStruct s (g₂ ⟨1⟩) e)
    (τ₁' : Edge.CompStruct d m e)
    (τ' : ∀ i, ∃ i', i' ≠ j ∧ Nonempty (Edge.CompStruct d (g' i) (g i')))
    {G : (strictFiber p V ⊗ strictFiber p V : SSet.{u}) ⟶ strictFiber p V}
    (hG : IsTensorFunctor p g₂ f₂ (lift (Pi.π (fun _ ↦ strictFiber p V) ⟨0⟩)
      (Pi.π (fun _ ↦ strictFiber p V) ⟨1⟩) ≫ G)) {L : strictFiber p V ⟶ strictFiber p V}
    (h : ∀ (f : (Δ[1] : SSet.{u}) ⟶ strictFiber p V) (z : (strictFiber p V) _⦋0⦌),
      IsEquivalenceEdge (f ≫ L) → IsEquivalenceEdge ((lift f (SSet.const z) ≫ G) ≫ L))
    {K : (∏ᶜ fun _ : ULift.{u} (Fin N.arity) ↦ strictFiber p V) ⟶ strictFiber p V}
    (hK : IsTensorFunctor p g f K)
    (k : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ strictFiber p V))
    (hk : ∀ i, i ≠ j → ∃ c, k i = SSet.const c) (hj : IsEquivalenceEdge (k j ≫ L)) :
    IsEquivalenceEdge ((Pi.lift k ≫ K) ≫ L) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  obtain ⟨w, hw, hw'⟩ := exists_edge_of_family hr hp hq hT hK k
  obtain ⟨A, _, hA⟩ := exists_isEdgeTransport hp s
  obtain ⟨D, _, hD⟩ := exists_isEdgeTransport hp d
  obtain ⟨F, B, hF, ⟨_, hB⟩, hFB⟩ := hG
  -- The edges different from `k j` are equivalences.
  have hwD : IsEquivalenceEdge (w ≫ D) := by
    choose F' hF' using fun i ↦ exists_isEdgeTransport hp (g' i)
    have : (∏ᶜ fun _ : ULift.{u} (Fin M.arity) ↦ strictFiber p V).Quasicategory :=
      HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
    refine isEquivalenceEdge_of_comp (hr.categoricalEquivalences_lift hp hq hR hF')
      ((HigherToposTheory.isEquivalenceEdge_pi_iff _).2 fun i ↦ ?_)
    rw [Category.assoc, Category.assoc, Limits.Pi.lift_comp_π]
    obtain ⟨i', hi, ⟨σ⟩⟩ := τ' i
    have := (hw i' _ (hD.exists_comp σ (hF' i).choose_spec) (𝟙 _)).2 (by
      obtain ⟨c, hc⟩ := hk i' hi
      rw [hc, SSet.const_comp]
      exact isEquivalenceEdge_const _)
    rwa [Category.comp_id] at this
  have h₁ : IsEquivalenceEdge (w ≫ A ≫ F ⟨1⟩) := by
    obtain ⟨M, _, hM⟩ := exists_isEdgeTransport hp m
    have e := (hA.exists_comp τ₁ (hF ⟨1⟩).choose_spec).choose_spec.areHomotopic
      hp (hD.exists_comp τ₁' hM).choose_spec
    rw [isEquivalenceEdge_iff_of_areHomotopic (e.comp_left w), ← Category.assoc]
    exact IsEquivalenceEdge.comp_functor hwD M
  have h₀ : IsEquivalenceEdge ((w ≫ A ≫ F ⟨0⟩) ≫ L) :=
    (hw j _ (hA.exists_comp τ₀ (hF ⟨0⟩).choose_spec) L).2 hj
  have t := isEquivalenceEdge_tensor h (k := fun i ↦ w ≫ A ≫ F i) h₀ h₁
  rw [hw' _ (hA.exists_comp τ hB) L, Category.assoc,
    ← isEquivalenceEdge_iff_of_areHomotopic (((hFB.comp_left A).comp_right L).comp_left w)]
  have e : Pi.lift (fun i ↦ w ≫ A ≫ F i) = w ≫ A ≫ Pi.lift F := by
    refine Limits.Pi.hom_ext _ _ fun i ↦ ?_
    simp only [Category.assoc, Limits.Pi.lift_comp_π]
  rw [e] at t
  simpa only [Category.assoc] using t

variable {q : X ⟶ FinitePointed.nerve.{u}}

/-- The object `⟨1⟩` of the nerve of `Fin∗`. -/
local notation "one" => ComposableArrows.mk₀ (FinitePointed.obj 1)

private theorem nonempty_compStruct_edgeMk {M N K : FinitePointed.{u}} {f : M ⟶ N} {g : N ⟶ K}
    {h : M ⟶ K} (e : f ≫ g = h) :
    Nonempty ((nerve.edgeMk f).CompStruct (nerve.edgeMk g) (nerve.edgeMk h)) :=
  (nerve.nonempty_compStruct_iff f g h).2 e

/-- The case of `isEquivalenceEdge_of_division` for the operation of arity `n` of a symmetric
monoidal ∞-category. -/
private theorem isEquivalenceEdge_of_edgeMk_ρ (hq : IsCocartesianFibration q)
    (hq' : IsInfinityOperad (q ≫ 𝟙 _))
    {G : (strictFiber q one ⊗ strictFiber q one : SSet.{u}) ⟶ strictFiber q one}
    (hG : IsTensorFunctor q (T' := fun _ : ULift.{u} (Fin 2) ↦ one)
      (fun i ↦ nerve.edgeMk (ρ (FinitePointed.obj 2) i))
      (nerve.edgeMk (allToOne (FinitePointed.obj 2)))
      (lift (Pi.π (fun _ ↦ strictFiber q one) ⟨0⟩) (Pi.π (fun _ ↦ strictFiber q one) ⟨1⟩) ≫ G))
    {L : strictFiber q one ⟶ strictFiber q one}
    (h : ∀ (f : (Δ[1] : SSet.{u}) ⟶ strictFiber q one) (z : (strictFiber q one) _⦋0⦌),
      IsEquivalenceEdge (f ≫ L) → IsEquivalenceEdge ((lift f (SSet.const z) ≫ G) ≫ L))
    {N : FinitePointed.{u}}
    {K : (∏ᶜ fun _ : ULift.{u} (Fin N.arity) ↦ strictFiber q one) ⟶ strictFiber q one}
    (hK : IsTensorFunctor q (T' := fun _ ↦ one) (fun i ↦ nerve.edgeMk (ρ N i))
      (nerve.edgeMk (allToOne N)) K) (j : ULift.{u} (Fin N.arity))
    (k : ULift.{u} (Fin N.arity) → ((Δ[1] : SSet.{u}) ⟶ strictFiber q one))
    (hk : ∀ i, i ≠ j → ∃ c, k i = SSet.const c) (hj : IsEquivalenceEdge (k j ≫ L)) :
    IsEquivalenceEdge ((Pi.lift k ≫ K) ≫ L) := by
  obtain ⟨τ⟩ := nonempty_compStruct_edgeMk (splitAt_allToOne j)
  obtain ⟨τ₀⟩ := nonempty_compStruct_edgeMk (splitAt_ρ_zero j)
  obtain ⟨τ₁⟩ := nonempty_compStruct_edgeMk (splitAt_ρ_one j)
  obtain ⟨τ₁'⟩ := nonempty_compStruct_edgeMk (f := forget j) (g := allToOne _) rfl
  exact isEquivalenceEdge_of_division isInfinityOperad_id hq hq' (isDirectSum_edgeMk_ρ N)
    (isDirectSum_edgeMk_ρ (others j)) τ τ₀ τ₁ τ₁'
    (fun i ↦ ⟨_, ((othersEquiv j).symm i.down).2, nonempty_compStruct_edgeMk (forget_ρ j i)⟩)
    hG h hK k hk hj

/-- Let `G` be a tensor product functor of a symmetric monoidal ∞-category. A family of functors `L`
from the fibers to themselves is compatible with the operations if and only if tensor products with
a fixed object in the second variable preserve the edges inverted by the functor on the fiber
over `⟨1⟩`. -/
theorem isCompatibleFamily_id_iff (hq : IsCocartesianFibration q) (hq' : IsInfinityOperad q)
    {G : (strictFiber q one ⊗ strictFiber q one : SSet.{u}) ⟶ strictFiber q one}
    (hG : IsTensorFunctor q (T' := fun _ : ULift.{u} (Fin 2) ↦ one)
      (fun i ↦ nerve.edgeMk (ρ (FinitePointed.obj 2) i))
      (nerve.edgeMk (allToOne (FinitePointed.obj 2)))
      (lift (Pi.π (fun _ ↦ strictFiber q one) ⟨0⟩) (Pi.π (fun _ ↦ strictFiber q one) ⟨1⟩) ≫ G))
    {L : ∀ T, strictFiber q T ⟶ strictFiber q T} :
    IsCompatibleFamily (𝟙 _) q L ↔
      ∀ (f : (Δ[1] : SSet.{u}) ⟶ strictFiber q one) (z : (strictFiber q one) _⦋0⦌),
        IsEquivalenceEdge (f ≫ L one) →
          IsEquivalenceEdge ((lift f (SSet.const z) ≫ G) ≫ L one) := by
  have := ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have qf := quasicategory_strictFiber (p := q)
  have hq₁ : IsInfinityOperad (q ≫ 𝟙 _) := by rwa [Category.comp_id]
  refine ⟨fun h f z hf ↦ ?_, fun h N T' T U g f hT hf ↦ ?_⟩
  · exact h.isEquivalenceEdge_tensor_const isInfinityOperad_id hq hq₁
      (isDirectSum_edgeMk_ρ (FinitePointed.obj 2)) (f := nerve.edgeMk (allToOne _)) rfl hG f z hf
  · obtain ⟨K, hK⟩ := isInfinityOperad_id.exists_isTensorFunctor hq hq₁ hT f
    refine ⟨K, hK, fun k hk ↦ ?_⟩
    obtain rfl : T = ComposableArrows.mk₀ N := hT.1
    obtain rfl : T' = fun _ ↦ ComposableArrows.mk₀ (FinitePointed.obj 1) :=
      funext fun i ↦ (hT.2 i).1.target
    obtain rfl : U = ComposableArrows.mk₀ (FinitePointed.obj 1) := hf.target
    obtain rfl : g = fun i ↦ nerve.edgeMk (ρ N i) := funext fun i ↦ Edge.ext (hT.2 i).1
    obtain rfl : f = nerve.edgeMk (allToOne N) := Edge.ext hf
    rw [Category.assoc]
    refine (invertsFamilies_iff_oneVariable (fun _ ↦ L _) (K ≫ L _)).2 (fun j k hc hj ↦ ?_) k hk
    rw [← Category.assoc]
    exact isEquivalenceEdge_of_edgeMk_ρ hq hq₁ hG h hK j k hc hj

end HigherAlgebra.Operad
