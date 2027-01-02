module

public import HigherAlgebra.MarkedSimplicialSet.FlatObject
public import HigherAlgebra.Operad.AlgebraOperadFibration
import HigherAlgebra.Operad.BifunctorEdges
import HigherAlgebra.Operad.PreoperadMonoidalModel

/-!
# Evaluation of algebras at an object

Let `E : A × Q ⟶ X` be the universal family of algebras over `P` for a map `f : P × Q ⟶ R` and a
fibration of ∞-operads `u : X ⟶ R`. Let `v` be a vertex of `Q`. We mark the inert edges of `Q`, and
we assume that `Q` is a preoperad `C` such that the inclusion of `v` into `C` is a weak equivalence
of preoperads. Then a family of algebras over a simplicial set `L` is determined, up to a
contractible choice, by its values at `v`.

More precisely, let `K ⟶ L` be a monomorphism, and let `L` be a simplicial set over `P` such that
the finite pointed set of `f` on `L × Q` is a smash product. Then every family of algebras on `K`
together with an extension to `L` of its value at `v` extends to a family of algebras on `L`
(`IsUniversalAlgebraFamily.exists_extension`).

For the proof, the extension is a lift of the pushout product of `K ⟶ L` and of the inclusion of
`v`. This pushout product is a trivial cofibration because the model category of preoperads is
monoidal. It follows that the evaluation at `v` is a trivial Kan fibration
(`IsUniversalAlgebraFamily.trivialKanFibrations_evaluation`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory Opposite
open SSet
open HigherAlgebra.FinitePointed (smashFunctor)
open HigherAlgebra.MarkedOver HigherAlgebra.SimplicialCategory
open HigherAlgebra.Operad.SmashPattern (baseMap)
open HigherToposTheory (MarkedSSet MarkedSSetOver PushoutProductModelAxiom
  simplicialGeometricWeakEquivalences trivialKanFibrations)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

/-- The inclusion of a vertex into a preoperad. -/
@[expose] noncomputable def vertexInclusion (C : MarkedOver inertEdges.{u})
    (v : C.obj.left.obj _⦋0⦌) :
    flat const_mem_inertEdges ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ≫ C.obj.hom.hom) ⟶ C :=
  flatLift const_mem_inertEdges (SSet.const v) rfl

variable {C : MarkedOver inertEdges.{u}} {A P R X : SSet.{u}} [R.Quasicategory] [X.Quasicategory]
  {q : C.obj.left.obj ⟶ FinitePointed.nerve.{u}} {r : R ⟶ FinitePointed.nerve.{u}}
  {f : P ⊗ C.obj.left.obj ⟶ R} {u : X ⟶ R} {π : A ⟶ P} {E : A ⊗ C.obj.left.obj ⟶ X}

/-- A marked edge of the product of a preoperad and a simplicial set with degenerate marked edges
is constant in the second component. -/
private theorem eq_lift_const {K : SSet.{u}} (Q : MarkedSSet.{u})
    {e : (Δ[1] : SSet.{u}) ⟶ Q.obj ⊗ K} (he : e ∈ (Q ⊗ MarkedSSet.flat.obj K).marked) :
    e ≫ fst _ _ ∈ Q.marked ∧ ∃ y, e = lift (e ≫ fst _ _) (SSet.const y) := by
  obtain ⟨h₁, y, h₂⟩ := (MarkedSSet.mem_tensorObj_marked_iff Q (MarkedSSet.flat.obj K) e).1 he
  refine ⟨h₁, y, ?_⟩
  refine (lift_comp_fst_snd e).symm.trans (congrArg (lift (e ≫ fst _ _)) ?_)
  exact h₂.symm

/-- The value of a family at a vertex, as a map out of a product with `Δ[0]`. -/
private theorem const_tensorHom_braiding {Q K B : SSet.{u}} (v : Q _⦋0⦌) (g : K ⟶ B) :
    ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ Q) ⊗ₘ 𝟙 K) ≫ (β_ Q K).hom ≫ g ▷ Q =
      snd Δ[0] K ≫ lift g (SSet.const v) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

/-- Let the inclusion of a vertex `v` into the preoperad `C` be a weak equivalence. Then a family of
algebras on `K` extends to `L` if its value at `v` extends to `L`. -/
theorem IsUniversalAlgebraFamily.exists_extension
    (hE : IsUniversalAlgebraFamily q (u ≫ r) f u π E) (hr : IsInfinityOperad r)
    (hX : IsInfinityOperad (u ≫ r)) (hu : IsOperadFibration (u ≫ r) r u)
    (hf : ∀ (y : P _⦋0⦌) (β : (Δ[1] : SSet.{u}) ⟶ C.obj.left.obj), IsInertEdge q β →
      IsInertEdge r (lift (SSet.const y) β ≫ f))
    (hC : ∀ β : (Δ[1] : SSet.{u}) ⟶ C.obj.left.obj, β ∈ C.obj.left.marked ↔ IsInertEdge q β)
    {v : C.obj.left.obj _⦋0⦌} (hv : ∀ Z, IsMarkedOperad Z →
      simplicialGeometricWeakEquivalences (precomp (vertexInclusion C v) Z))
    {K L : SSet.{u}} (j : K ⟶ L) [Mono j] (b : L ⟶ P) (c : L ⟶ FinitePointed.nerve.{u})
    (hc : (β_ C.obj.left.obj L).hom ≫ b ▷ C.obj.left.obj ≫ f ≫ r =
      (C.obj.hom.hom ⊗ₘ c) ≫ baseMap smashFunctor)
    (a : K ⟶ A) (x : L ⟶ X) (ha : a ≫ π = j ≫ b) (hx : x ≫ u = lift b (SSet.const v) ≫ f)
    (hax : lift a (SSet.const v) ≫ E = j ≫ x) :
    ∃ l : L ⟶ A, l ≫ π = b ∧ j ≫ l = a ∧ lift l (SSet.const v) ≫ E = x := by
  obtain ⟨M, hMC, hMW, -, -, -, hMF, hfib⟩ := exists_modelCategory.{u}
  let := M
  let := preoperadMonoidalCategory.{u}
  let Q : SSet.{u} := C.obj.left.obj
  let w : Q ⟶ FinitePointed.nerve.{u} := C.obj.hom.hom
  let i := vertexInclusion C v
  let j' : flat const_mem_inertEdges (j ≫ c) ⟶ flat const_mem_inertEdges c :=
    flatLift const_mem_inertEdges j rfl
  have hi : Cofibration i := by
    rw [cofibration_iff, hMC]
    change Mono (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Q)
    exact stdSimplex.isTerminalObj₀.mono_from _
  have hj : Cofibration j' := by
    rw [cofibration_iff, hMC]
    exact ‹Mono j›
  let O := Functor.PushoutObjObj.ofHasPushout (curriedTensor (MarkedOver inertEdges.{u})) i j'
  have hO := (pushoutProductModelAxiom_preoperad hMC hMW hMF i j' O hi hj).2
    (Or.inl ((hMW i).2 hv))
  obtain ⟨hO₁, hO₂⟩ := (mem_trivialCofibrations_iff _).1 hO
  have hu' : Fibration (naturalPreoperadMap hu.1) :=
    (hfib _ (isMarkedOperad_naturalPreoperad hr)).2 ⟨isMarkedOperad_naturalPreoperad hX, hu.2⟩
  -- The family on `K`, the value at `v` on `L`, and the map to the base.
  let g₁ : C ⊗ flat const_mem_inertEdges (j ≫ c) ⟶ naturalPreoperad (u ≫ r) :=
    ObjectProperty.homMk (Over.homMk ⟨(β_ Q K).hom ≫ a ▷ Q ≫ E, fun {e} he ↦ by
      obtain ⟨h₁, y, h₂⟩ := eq_lift_const _ he
      have h := hE.isInertEdge (a.app _ y) _ ((hC _).1 h₁)
      rw [← SSet.const_comp, ← lift_whiskerRight_assoc, ← lift_braiding_hom_assoc] at h
      exact Or.inl ((congrArg (IsInertEdge (u ≫ r)) (congrArg (· ≫ _) h₂)).mpr h)⟩
      (MarkedSSet.hom_ext (by
        change ((β_ Q K).hom ≫ a ▷ Q ≫ E) ≫ u ≫ r = (w ⊗ₘ (j ≫ c)) ≫ baseMap smashFunctor
        have h := (Q ◁ j) ≫= hc
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, id_tensorHom,
          BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight_assoc, ← ha] at h
        rw [Category.assoc, Category.assoc, reassoc_of% hE.comp_eq, ← comp_whiskerRight_assoc]
        exact h)))
  let g₂ : flat const_mem_inertEdges ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ≫ C.obj.hom.hom) ⊗
      flat const_mem_inertEdges c ⟶ naturalPreoperad (u ≫ r) :=
    ObjectProperty.homMk (Over.homMk ⟨snd Δ[0] L ≫ x, fun {e} he ↦ by
      obtain ⟨h₁, y, h₂⟩ := eq_lift_const _ he
      have h := isInertEdge_const (u ≫ r) (x.app _ y)
      rw [← SSet.const_comp, ← lift_snd (e ≫ fst _ _) (SSet.const y), Category.assoc] at h
      exact Or.inl ((congrArg (IsInertEdge (u ≫ r)) (congrArg (· ≫ _) h₂)).mpr h)⟩
      (MarkedSSet.hom_ext (by
        change (snd Δ[0] L ≫ x) ≫ u ≫ r = ((SSet.const v ≫ w) ⊗ₘ c) ≫ baseMap smashFunctor
        have h := ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ Q) ⊗ₘ 𝟙 L) ≫= hc
        rw [tensorHom_comp_tensorHom_assoc, Category.id_comp,
          reassoc_of% const_tensorHom_braiding v b] at h
        rw [Category.assoc, reassoc_of% hx]
        exact h)))
  let g₃ : C ⊗ flat const_mem_inertEdges c ⟶ naturalPreoperad r :=
    ObjectProperty.homMk (Over.homMk ⟨(β_ Q L).hom ≫ b ▷ Q ≫ f, fun {e} he ↦ by
      obtain ⟨h₁, y, h₂⟩ := eq_lift_const _ he
      have h := hf (b.app _ y) _ ((hC _).1 h₁)
      rw [← SSet.const_comp, ← lift_whiskerRight_assoc, ← lift_braiding_hom_assoc] at h
      exact Or.inl ((congrArg (IsInertEdge r) (congrArg (· ≫ _) h₂)).mpr h)⟩
      (MarkedSSet.hom_ext (by
        change ((β_ Q L).hom ≫ b ▷ Q ≫ f) ≫ r = (w ⊗ₘ c) ≫ baseMap smashFunctor
        rw [Category.assoc, Category.assoc, hc])))
  have hg : ((curriedTensor _).map i).app _ ≫ g₁ = ((curriedTensor _).obj _).map j' ≫ g₂ :=
    MarkedOver.hom_ext (by
      change (SSet.const v ⊗ₘ 𝟙 K) ≫ (β_ Q K).hom ≫ a ▷ Q ≫ E = (𝟙 Δ[0] ⊗ₘ j) ≫ snd _ _ ≫ x
      rw [tensorHom_snd_assoc, ← hax, reassoc_of% const_tensorHom_braiding v a])
  let g : O.pt ⟶ naturalPreoperad (u ≫ r) := O.isPushout.desc g₁ g₂ hg
  have sq : CommSq g O.ι (naturalPreoperadMap hu.1) g₃ := ⟨O.isPushout.hom_ext
    (by
      rw [O.isPushout.inl_desc_assoc, O.inl_ι_assoc]
      refine MarkedOver.hom_ext ?_
      change ((β_ Q K).hom ≫ a ▷ Q ≫ E) ≫ u = (𝟙 Q ⊗ₘ j) ≫ (β_ Q L).hom ≫ b ▷ Q ≫ f
      rw [Category.assoc, Category.assoc, hE.comp_eq, id_tensorHom,
        BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, ha])
    (by
      rw [O.isPushout.inr_desc_assoc, O.inr_ι_assoc]
      refine MarkedOver.hom_ext ?_
      change (snd Δ[0] L ≫ x) ≫ u = (SSet.const v ⊗ₘ 𝟙 L) ≫ (β_ Q L).hom ≫ b ▷ Q ≫ f
      rw [Category.assoc, hx, reassoc_of% const_tensorHom_braiding v b])⟩
  let F : Q ⊗ L ⟶ X := sq.lift.hom.left.hom
  have hF₁ : (𝟙 Q ⊗ₘ j) ≫ F = (β_ Q K).hom ≫ a ▷ Q ≫ E := by
    have h := O.inl ≫= sq.fac_left
    rw [O.isPushout.inl_desc, O.inl_ι_assoc] at h
    exact congrArg (fun k ↦ k.hom.left.hom) h
  have hF₂ : (SSet.const v ⊗ₘ 𝟙 L) ≫ F = snd Δ[0] L ≫ x := by
    have h := O.inr ≫= sq.fac_left
    rw [O.isPushout.inr_desc, O.inr_ι_assoc] at h
    exact congrArg (fun k ↦ k.hom.left.hom) h
  have hF₃ : F ≫ u = (β_ Q L).hom ≫ b ▷ Q ≫ f := congrArg (fun k ↦ k.hom.left.hom) sq.fac_right
  obtain ⟨l, ⟨h₁, h₂⟩, -⟩ := hE.existsUnique b ((β_ L Q).hom ≫ F)
    (by rw [Category.assoc, hF₃, SymmetricCategory.symmetry_assoc]) fun y β hβ ↦ by
      have h := sq.lift.hom.left.map_mem (e := lift β (SSet.const y))
        ((MarkedSSet.mem_tensorObj_marked_iff _ _ _).2 ⟨(hC β).2 hβ, y, rfl⟩)
      rw [marked_naturalPreoperad] at h
      rw [lift_braiding_hom_assoc]
      exact h
  refine ⟨l, h₁, hE.hom_ext (by rw [Category.assoc, h₁, ha]) ?_, ?_⟩
  · rw [comp_whiskerRight, Category.assoc, h₂, BraidedCategory.braiding_naturality_left_assoc,
      ← id_tensorHom, hF₁, SymmetricCategory.symmetry_assoc]
  · have h := reassoc_of% const_tensorHom_braiding v l
    have h' : ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ Q) ⊗ₘ 𝟙 L) ≫ F =
        snd Δ[0] L ≫ lift l (SSet.const v) ≫ E := by
      rw [← h, h₂, SymmetricCategory.symmetry_assoc]
    have h'' := lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L) ≫= (h'.symm.trans hF₂)
    rwa [lift_snd_assoc, lift_snd_assoc, Category.id_comp, Category.id_comp] at h''

/-- Let the inclusion of a vertex `v` into the preoperad `C` be a weak equivalence, and let `B` be a
simplicial set over `P` such that the finite pointed set of `f` on `B × Q` is a smash product. Then
the evaluation at `v` is a trivial Kan fibration from the base change `A'` of `A` to `B` to the base
change `X'` of `X` to `B`. -/
theorem IsUniversalAlgebraFamily.trivialKanFibrations_evaluation
    (hE : IsUniversalAlgebraFamily q (u ≫ r) f u π E) (hr : IsInfinityOperad r)
    (hX : IsInfinityOperad (u ≫ r)) (hu : IsOperadFibration (u ≫ r) r u)
    (hf : ∀ (y : P _⦋0⦌) (β : (Δ[1] : SSet.{u}) ⟶ C.obj.left.obj), IsInertEdge q β →
      IsInertEdge r (lift (SSet.const y) β ≫ f))
    (hC : ∀ β : (Δ[1] : SSet.{u}) ⟶ C.obj.left.obj, β ∈ C.obj.left.marked ↔ IsInertEdge q β)
    {v : C.obj.left.obj _⦋0⦌} (hv : ∀ Z, IsMarkedOperad Z →
      simplicialGeometricWeakEquivalences (precomp (vertexInclusion C v) Z))
    {A' B X' : SSet.{u}} (k : B ⟶ P) (c : B ⟶ FinitePointed.nerve.{u})
    (hc : (β_ C.obj.left.obj B).hom ≫ k ▷ C.obj.left.obj ≫ f ≫ r =
      (C.obj.hom.hom ⊗ₘ c) ≫ baseMap smashFunctor)
    {a : A' ⟶ A} {π' : A' ⟶ B} (ha : IsPullback a π' π k)
    {x : X' ⟶ X} {u' : X' ⟶ B} (hx : IsPullback x u' u (lift k (SSet.const v) ≫ f))
    {e : A' ⟶ X'} (he : e ≫ x = lift a (SSet.const v) ≫ E) (he' : e ≫ u' = π') :
    trivialKanFibrations e := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {g y} sq ↦ ?_⟩
  have hc' := (C.obj.left.obj ◁ (y ≫ u')) ≫= hc
  rw [BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight_assoc,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc,
    Category.assoc] at hc'
  have h₁ : (g ≫ a) ≫ π = (∂Δ[n]).ι ≫ y ≫ u' ≫ k := by
    rw [Category.assoc, ha.w, ← he', Category.assoc, reassoc_of% sq.w]
  have h₂ : (y ≫ x) ≫ u = lift (y ≫ u' ≫ k) (SSet.const v) ≫ f := by
    rw [Category.assoc, hx.w, ← Category.assoc, ← Category.assoc, comp_lift, SSet.comp_const,
      Category.assoc]
  have h₃ : lift (g ≫ a) (SSet.const v) ≫ E = (∂Δ[n]).ι ≫ y ≫ x := by
    rw [← reassoc_of% sq.w, he, comp_lift_assoc, SSet.comp_const]
  obtain ⟨l, h₁, h₂, h₃⟩ := hE.exists_extension hr hX hu hf hC hv (∂Δ[n]).ι (y ≫ u' ≫ k)
    (y ≫ u' ≫ c) hc' (g ≫ a) (y ≫ x) h₁ h₂ h₃
  refine ⟨⟨⟨ha.lift l (y ≫ u') (by rw [h₁, Category.assoc]), ha.hom_ext ?_ ?_, hx.hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, ha.lift_fst, h₂]
  · rw [Category.assoc, ha.lift_snd, ← he', reassoc_of% sq.w]
  · rw [Category.assoc, he, comp_lift_assoc, ha.lift_fst, SSet.comp_const, h₃]
  · rw [Category.assoc, he', ha.lift_snd]

end HigherAlgebra.Operad
