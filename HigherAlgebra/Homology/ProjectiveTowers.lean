module

public import HigherAlgebra.Homology.BoundedChainComplex
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import HigherAlgebra.Homology.BoundedDerivedCategory
import HigherAlgebra.Homology.CochainRegrading
import HigherAlgebra.Homology.ConnectiveCover
import HigherAlgebra.Homology.KInjectiveLifting
import HigherToposTheory.Chapter4.ChainComplexMappingGroups
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# Towers of complexes of projective objects

Let `A` be an abelian category with enough projective objects. We consider towers
`⋯ ⟶ T 2 ⟶ T 1 ⟶ T 0` of bounded below chain complexes of projective objects in which `T k` is a
truncation of `T (k + 1)`: the map `T (k + 1) ⟶ T k` is an isomorphism on homology in the degrees up
to `k`, and the homology of `T k` vanishes in degree `k + 1`. We construct a complex `X` with
compatible maps `X ⟶ T k` that are isomorphisms on homology in the degrees up to `k`.

First we replace the terms of the tower by quasi-isomorphic complexes such that the `k`-th map is an
isomorphism of objects in the degrees up to `k`. For a map `f : Y ⟶ T` we choose a complex `P` of
projective objects that is quasi-isomorphic to the mapping cone of `f` and vanishes below degree
`k + 2`. The replacement of `Y` is the mapping cocone of a map `T ⟶ P`. It has the terms
`T.X n ⊞ P.X (n + 1)`, and these are the terms of `T` for `n ≤ k`.

After the replacement the tower is constant in each degree from some term on, so it has a limit.
The limit is again a bounded below complex of projective objects.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open CategoryTheory.Pretriangulated

universe w v u

namespace HigherAlgebra.Homology

variable {A : Type u} [Category.{v} A] [Abelian A]

local notation "E" => ChainComplex.cochainComplexEquivalence A

section Cochain

variable [HasDerivedCategory.{w} A] {Y T P : CochainComplex A ℤ}

/-- Let `P` be a model of the mapping cone of `f`. Then `f` is the projection from a mapping
cocone. -/
private theorem exists_iso_mappingCocone (f : Y ⟶ T) (g : P ⟶ mappingCone f) [QuasiIso g]
    (q : T ⟶ P) (hq : DerivedCategory.Q.map q ≫ DerivedCategory.Q.map g =
      DerivedCategory.Q.map (mappingCone.inr f)) :
    ∃ e : DerivedCategory.Q.obj Y ≅ DerivedCategory.Q.obj (mappingCocone q),
      e.hom ≫ DerivedCategory.Q.map (mappingCocone.fst q) = DerivedCategory.Q.map f := by
  let T₁ := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle f)
  have h₁ : T₁ ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished f
  let T₂ := DerivedCategory.Q.mapTriangle.obj (mappingCocone.triangle q)
  have h₂ : T₂ ∈ distTriang _ := DerivedCategory.mappingCocone_triangle_distinguished q
  let a : Arrow.mk T₁.rotate.mor₁ ≅ Arrow.mk T₂.rotate.mor₁ :=
    Arrow.isoMk (Iso.refl _) (asIso (DerivedCategory.Q.map g)).symm (by
      change 𝟙 _ ≫ DerivedCategory.Q.map q =
        DerivedCategory.Q.map (mappingCone.inr f) ≫ inv (DerivedCategory.Q.map g)
      rw [Category.id_comp, IsIso.eq_comp_inv, hq])
  obtain ⟨e', h₃, -⟩ := exists_iso_of_arrow_iso T₁.rotate T₂.rotate (rot_of_distTriang _ h₁)
    (rot_of_distTriang _ h₂) a
  let e : T₁ ≅ T₂ := (triangleRotation (DerivedCategory A)).fullyFaithfulFunctor.preimageIso e'
  have h₅ : e.hom.hom₂ = 𝟙 _ := (congrArg (fun k ↦ k.hom₁)
    ((triangleRotation (DerivedCategory A)).fullyFaithfulFunctor.map_preimage e'.hom)).trans h₃
  refine ⟨Triangle.π₁.mapIso e, ?_⟩
  have := e.hom.comm₁
  rw [h₅] at this
  exact this.symm.trans (Category.comp_id _)

omit [HasDerivedCategory.{w} A] in
/-- The projection from a mapping cocone is an isomorphism in the degrees in which the target
contributes nothing. -/
private theorem isIso_mappingCocone_fst (q : T ⟶ P) (n : ℤ) (h : IsZero (P.X (n + -1))) :
    IsIso ((mappingCocone.fst q).f n) := by
  refine ⟨(mappingCocone.inl q).v n n (add_zero n), ?_, by simp⟩
  have := mappingCocone.id_X q n (n + -1) rfl
  rwa [show (mappingCocone.snd q).v n (n + -1) rfl = 0 from h.eq_of_tgt _ _, zero_comp,
    add_zero] at this

omit [HasDerivedCategory.{w} A] in
private theorem projective_mappingCocone (q : T ⟶ P) (hT : ∀ n, Projective (T.X n))
    (hP : ∀ n, Projective (P.X n)) (n : ℤ) : Projective ((mappingCocone q).X n) := by
  let r : Retract ((mappingCocone q).X n) (T.X n ⊞ P.X (n + -1)) :=
    { i := biprod.lift ((mappingCocone.fst q).f n) ((mappingCocone.snd q).v n (n + -1) rfl)
      r := biprod.desc ((mappingCocone.inl q).v n n (add_zero n))
        ((mappingCocone.inr q).1.v (n + -1) n (by lia))
      retract := biprod.lift_desc.trans (mappingCocone.id_X q n (n + -1) rfl) }
  exact r.projective

/-- The homology of a mapping cone vanishes in a degree in which the map is an epimorphism on
homology and in which it is a monomorphism one degree higher. -/
private theorem isZero_homology_mappingCone (f : Y ⟶ T) (n : ℤ) [Epi (homologyMap f n)]
    [Mono (homologyMap f (n + 1))] : IsZero ((mappingCone f).homology n) := by
  have hT := DerivedCategory.mappingCone_triangle_distinguished f
  refine (homologyMap_exact₃_of_distTriang _ hT n (n + 1)).isZero_of_both_zeros ?_ ?_
  · exact (cancel_epi (homologyMap f n)).1
      ((homologyMap_comp_eq_zero_of_distTriang _ hT n).trans comp_zero.symm)
  · exact (cancel_mono (homologyMap f (n + 1))).1
      ((homologyδOfTriangle_homologyMap _ hT n (n + 1)).trans zero_comp.symm)

end Cochain

section Projective

variable [HasDerivedCategory.{w} A] {P : ChainComplex A ℤ}

/-- The morphisms of the derived category from a bounded below complex of projective objects are the
homotopy classes of chain maps. -/
private theorem chainComplexToDerived_map (hP : ∀ n, Projective (P.X n)) (hP' : boundedBelow A P)
    (L : ChainComplex A ℤ) :
    (∀ y : (chainComplexToDerived A).obj P ⟶ (chainComplexToDerived A).obj L,
      ∃ f : P ⟶ L, (chainComplexToDerived A).map f = y) ∧
    ∀ f g : P ⟶ L, (chainComplexToDerived A).map f = (chainComplexToDerived A).map g →
      Nonempty (Homotopy f g) := by
  obtain ⟨a, ha⟩ := (boundedBelow_iff P).1 hP'
  have := isKProjective_cochainComplex_of_projective hP a ha
  let i := DerivedCategory.quotientCompQhIso A
  have hb := CochainComplex.IsKProjective.Qh_map_bijective ((E).functor.obj P)
    ((HomotopyCategory.quotient _ _).obj ((E).functor.obj L))
  refine ⟨fun y ↦ ?_, fun f g h ↦
    ⟨HigherToposTheory.ChainComplexMappingGroups.cochainHomotopyToChain
      (HomotopyCategory.homotopyOfEq _ _ (hb.1 ?_))⟩⟩
  · obtain ⟨z, hz⟩ := hb.2 (i.hom.app _ ≫ y ≫ i.inv.app _)
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective z
    obtain ⟨f, rfl⟩ := (E).functor.map_surjective f
    refine ⟨f, (cancel_epi (i.hom.app _)).1 ?_⟩
    refine (DerivedCategory.quotientCompQhIso_hom_naturality _).symm.trans ?_
    rw [hz]
    simp [i]
  · rw [← cancel_mono (i.hom.app _)]
    exact (DerivedCategory.quotientCompQhIso_hom_naturality ((E).functor.map f)).trans
      ((congrArg (i.hom.app _ ≫ ·) h).trans
        (DerivedCategory.quotientCompQhIso_hom_naturality ((E).functor.map g)).symm)

omit [HasDerivedCategory.{w} A] in
private theorem quasiIso_of_cochainComplex_map {K L : ChainComplex A ℤ} (f : K ⟶ L)
    [QuasiIso ((E).functor.map f)] : QuasiIso f := by
  have : f = (E).unit.app K ≫ (E).inverse.map ((E).functor.map f) ≫ (E).unitInv.app L := by simp
  rw [this]
  infer_instance

end Projective

section Tower

variable [EnoughProjectives A]

/-- Let `f` be a map between bounded below complexes of projective objects that is an isomorphism on
homology in the degrees up to `k`, and let the homology of the target vanish in degree `k + 1`.
Then `f` is homotopic to the composite of a quasi-isomorphism of such complexes and a chain map
that is an isomorphism in the degrees up to `k`. -/
theorem exists_homotopy_comp_isIso_f {Y T : ChainComplex A ℤ}
    (hY : ∀ n, Projective (Y.X n)) (hY' : boundedBelow A Y) (hT : ∀ n, Projective (T.X n))
    (hT' : boundedBelow A T) (f : Y ⟶ T) (k : ℤ) (hf : ∀ i ≤ k, IsIso (homologyMap f i))
    (hk : IsZero (T.homology (k + 1))) :
    ∃ (W : ChainComplex A ℤ) (u : Y ⟶ W) (π : W ⟶ T), (∀ n, Projective (W.X n)) ∧
      boundedBelow A W ∧ QuasiIso u ∧ Nonempty (Homotopy (u ≫ π) f) ∧
        ∀ i ≤ k, IsIso (π.f i) := by
  let := HasDerivedCategory.standard A
  let f' := (E).functor.map f
  let K := (E).inverse.obj (mappingCone f')
  -- The homology of the mapping cone vanishes below degree `k + 2`.
  have hf' (n : ℤ) (hn : -k ≤ n) : IsIso (homologyMap f' n) := by
    have := hf (-n) (by lia)
    have : QuasiIsoAt f (-n) := (quasiIsoAt_iff_isIso_homologyMap _ _).2 this
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).1
      (quasiIsoAt_restrictionMap ComplexShape.embeddingUpIntDownInt f (n - 1) n (n + 1)
        (by simp) (by simp) (by simp; lia) (by simp; lia) this)
  have hk' : IsZero (((E).functor.obj T).homology (-(k + 1))) := by
    refine (exactAt_iff_isZero_homology _ _).1 (exactAt_restriction
      ComplexShape.embeddingUpIntDownInt (-(k + 1) - 1) _ (-(k + 1) + 1) (by simp) (by simp)
        (by simp; lia) (by simp) ((exactAt_iff_isZero_homology _ _).2 ?_))
    change IsZero (T.homology (- -(k + 1)))
    rwa [neg_neg]
  have hK (i : ℤ) (hi : i < k + 2) : IsZero (K.homology i) := by
    refine (exactAt_iff_isZero_homology _ _).1 (exactAt_restriction
      ComplexShape.embeddingDownIntUpInt (i + 1) i (i - 1) (by simp) (by simp)
        (by simp; lia) (by simp; lia) ((exactAt_iff_isZero_homology _ _).2 ?_))
    change IsZero ((mappingCone f').homology (-i))
    have : Epi (homologyMap f' (-i)) := by
      obtain hi | rfl : i ≤ k ∨ i = k + 1 := by lia
      · have := hf' (-i) (by lia)
        infer_instance
      · exact ⟨fun _ _ _ ↦ hk'.eq_of_src _ _⟩
    have := hf' (-i + 1) (by lia)
    exact isZero_homology_mappingCone f' (-i)
  -- A complex of projective objects in degrees at least `k + 2` replaces the mapping cone.
  obtain ⟨P, g, hP, hP', hg⟩ := exists_projective_isIso_homologyMap K (k + 2)
  have : QuasiIso g := ⟨fun i ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).2 (by
    obtain hi | hi := lt_or_ge i (k + 2)
    · exact IsZero.isIso ((exactAt_iff_isZero_homology _ _).1
        (ShortComplex.exact_of_isZero_X₂ _ (hP' i hi))) (hK i hi) _
    · exact hg i hi)⟩
  let g' : (E).functor.obj P ⟶ mappingCone f' := (E).functor.map g ≫ (E).counit.app _
  obtain ⟨q, hq⟩ := (chainComplexToDerived_map hT hT' P).1
    (DerivedCategory.Q.map (mappingCone.inr f') ≫ inv (DerivedCategory.Q.map g'))
  let q' := (E).functor.map q
  obtain ⟨e, he⟩ := exists_iso_mappingCocone f' g' q' (by
    change (chainComplexToDerived A).map q ≫ _ = _
    rw [hq, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  let W := (E).inverse.obj (mappingCocone q')
  let c : (E).functor.obj W ≅ mappingCocone q' := (E).counitIso.app _
  have hW : ∀ n, Projective (W.X n) := fun n ↦
    projective_mappingCocone q' (fun n ↦ hT (-n)) (fun n ↦ hP (-n)) (-n)
  let π : W ⟶ T := (E).functor.preimage (c.hom ≫ mappingCocone.fst q')
  have hπ : (E).functor.map π = c.hom ≫ mappingCocone.fst q' := (E).functor.map_preimage _
  have hπ' (i : ℤ) (hi : i ≤ k) : IsIso (π.f i) := by
    have : IsIso (((E).functor.map π).f (-i)) := by
      rw [hπ, HomologicalComplex.comp_f]
      have := isIso_mappingCocone_fst q' (-i) (hP' (-(-i + -1)) (by lia))
      infer_instance
    have : IsIso (π.f (- -i)) := this
    rwa [neg_neg] at this
  have hW' : boundedBelow A W := by
    obtain ⟨a, ha⟩ := (boundedBelow_iff T).1 hT'
    refine (boundedBelow_iff W).2 ⟨min a k, fun i hi ↦ ?_⟩
    have := hπ' i (hi.le.trans (min_le_right _ _))
    exact (ha i (hi.trans_le (min_le_left _ _))).of_iso (asIso (π.f i))
  obtain ⟨u, hu⟩ := (chainComplexToDerived_map hY hY' W).1
    (e.hom ≫ DerivedCategory.Q.map c.inv)
  refine ⟨W, u, π, hW, hW', ?_, (chainComplexToDerived_map hY hY' T).2 _ _ ?_, hπ'⟩
  · have : IsIso (DerivedCategory.Q.map ((E).functor.map u)) := by
      change IsIso ((chainComplexToDerived A).map u)
      rw [hu]
      infer_instance
    have := (DerivedCategory.isIso_Q_map_iff_quasiIso A _).1 this
    exact quasiIso_of_cochainComplex_map u
  · rw [Functor.map_comp, hu]
    change _ ≫ DerivedCategory.Q.map ((E).functor.map π) = _
    rw [hπ, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc]
    exact he

/-- The replacement of one map of a tower. The complex `W` is a model of `T`. -/
private theorem exists_tower_step {Y T W : ChainComplex A ℤ}
    (hY : ∀ n, Projective (Y.X n)) (hY' : boundedBelow A Y) (hW : ∀ n, Projective (W.X n))
    (hW' : boundedBelow A W) (f : Y ⟶ T) (v : W ⟶ T) [QuasiIso v] (k : ℤ)
    (hf : ∀ i ≤ k, IsIso (homologyMap f i)) (hk : IsZero (T.homology (k + 1))) :
    ∃ (W' : ChainComplex A ℤ) (v' : W' ⟶ Y) (π : W' ⟶ W), (∀ n, Projective (W'.X n)) ∧
      boundedBelow A W' ∧ QuasiIso v' ∧ Nonempty (Homotopy (v' ≫ f) (π ≫ v)) ∧
        ∀ i ≤ k, IsIso (π.f i) := by
  let := HasDerivedCategory.standard A
  let D := chainComplexToDerived A
  have hv : IsIso (D.map v) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A _).2 (quasiIso_cochainComplex_map v)
  have hv' (i : ℤ) : IsIso (homologyMap v i) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
  obtain ⟨g, hg⟩ := (chainComplexToDerived_map hY hY' W).1 (D.map f ≫ inv (D.map v))
  obtain ⟨H⟩ := (chainComplexToDerived_map hY hY' T).2 (g ≫ v) f (by
    rw [Functor.map_comp, hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  obtain ⟨W', u, π, h₁, h₂, h₃, ⟨H'⟩, h₄⟩ := exists_homotopy_comp_isIso_f hY hY' hW hW' g k
    (fun i hi ↦ by
      have := hf i hi
      rw [← H.homologyMap_eq, homologyMap_comp] at this
      exact IsIso.of_isIso_comp_right _ (homologyMap v i))
    (hk.of_iso (asIso (homologyMap v (k + 1))))
  have hu : IsIso (D.map u) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A _).2 (quasiIso_cochainComplex_map u)
  obtain ⟨v', hv''⟩ := (chainComplexToDerived_map h₁ h₂ Y).1 (inv (D.map u))
  refine ⟨W', v', π, h₁, h₂, ?_, (chainComplexToDerived_map h₁ h₂ T).2 _ _ ?_, h₄⟩
  · have : IsIso (DerivedCategory.Q.map ((E).functor.map v')) := by
      change IsIso (D.map v')
      rw [hv'']
      infer_instance
    have := (DerivedCategory.isIso_Q_map_iff_quasiIso A _).1 this
    exact quasiIso_of_cochainComplex_map v'
  · rw [Functor.map_comp, Functor.map_comp, hv'', IsIso.inv_comp_eq, ← Category.assoc,
      ← Functor.map_comp, chainComplexToDerived_map_eq_of_homotopy H', hg, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]

end Tower

section Limit

variable {B : Type*} [Category* B] [Preadditive B]

/-- Let the `k`-th map of a tower of complexes be an isomorphism in the degrees up to `k`. Then
there is a complex over the tower whose map to the `k`-th term is an isomorphism in the degrees up
to `k`, for all `k`. -/
theorem exists_isIso_f_of_tower (W : ℕ → ChainComplex B ℤ) (π : ∀ k, W (k + 1) ⟶ W k)
    (hπ : ∀ (k : ℕ) (i : ℤ), i ≤ k → IsIso ((π k).f i)) :
    ∃ (X : ChainComplex B ℤ) (ρ : ∀ k, X ⟶ W k), (∀ k, ρ (k + 1) ≫ π k = ρ k) ∧
      ∀ (k : ℕ) (i : ℤ), i ≤ k → IsIso ((ρ k).f i) := by
  let F : ℕᵒᵖ ⥤ ChainComplex B ℤ := Functor.ofOpSequence π
  let G (i : ℤ) : ℕᵒᵖ ⥤ B := F ⋙ HomologicalComplex.eval B _ i
  have key (i : ℤ) (k : ℕ) (hk : i ≤ k) (d : ℕ) :
      IsIso ((G i).map (homOfLE (Nat.le_add_right k d)).op) := by
    induction d with
    | zero =>
      rw [show (homOfLE (Nat.le_add_right k 0)).op = 𝟙 _ from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id]
      infer_instance
    | succ d ih =>
      rw [show (homOfLE (Nat.le_add_right k (d + 1))).op = (homOfLE (Nat.le_add_right (k + d) 1)).op
        ≫ (homOfLE (Nat.le_add_right k d)).op from Subsingleton.elim _ _, Functor.map_comp]
      have : IsIso ((G i).map (homOfLE (Nat.le_add_right (k + d) 1)).op) := by
        have := hπ (k + d) i (by push_cast; lia)
        rwa [← Functor.ofOpSequence_map_homOfLE_succ π (k + d)] at this
      infer_instance
  have hc (i : ℤ) (k : ℕ) (hk : i ≤ k) : (G i).IsEventuallyConstantTo (.op k) := by
    intro j f
    induction j using Opposite.rec with | _ l
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f.unop)
    have := key i k hk d
    rwa [show f = (homOfLE (Nat.le_add_right k d)).op from Subsingleton.elim _ _]
  have hl (i : ℤ) : HasLimit (F ⋙ HomologicalComplex.eval B _ i) :=
    (hc i i.toNat (Int.self_le_toNat i)).hasLimit
  refine ⟨limit F, fun k ↦ limit.π F (.op k), fun k ↦ ?_, fun k i hk ↦ ?_⟩
  · have := limit.w F (homOfLE (Nat.le_add_right k 1)).op
    rwa [Functor.ofOpSequence_map_homOfLE_succ] at this
  · exact (hc i k hk).isIso_π_of_isLimit
      (isLimitOfPreserves (HomologicalComplex.eval B _ i) (limit.isLimit F))

end Limit

/-- A chain map that is an isomorphism in the degrees up to `i + 1` is an isomorphism on homology in
degree `i`. -/
private theorem isIso_homologyMap_of_isIso_f {K L : ChainComplex A ℤ} (f : K ⟶ L) (i : ℤ)
    (hf : ∀ j ≤ i + 1, IsIso (f.f j)) : IsIso (homologyMap f i) := by
  rw [← quasiIsoAt_iff_isIso_homologyMap,
    quasiIsoAt_iff' _ (i + 1) i (i - 1) (by simp) (by simp)]
  let φ := (shortComplexFunctor' A (ComplexShape.down ℤ) (i + 1) i (i - 1)).map f
  have : IsIso φ.τ₁ := hf _ le_rfl
  have : IsIso φ.τ₂ := hf _ (by lia)
  have : IsIso φ.τ₃ := hf _ (by lia)
  exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono φ

/-- **Limits of towers of truncations.** Let `T k` be bounded below complexes of projective objects
with chain maps `f k : T (k + 1) ⟶ T k`. Let `f k` be an isomorphism on homology in the degrees up
to `k`, and let the homology of `T k` vanish in degree `k + 1`. Then there is a bounded below
complex `X` of projective objects with chain maps `g k : X ⟶ T k` that commute with the maps `f k`
up to homotopy, and `g k` is an isomorphism on homology in the degrees up to `k`. -/
theorem exists_isIso_homologyMap_of_tower [EnoughProjectives A] (T : ℕ → ChainComplex A ℤ)
    (hT : ∀ k n, Projective ((T k).X n)) (hT' : ∀ k, boundedBelow A (T k))
    (f : ∀ k, T (k + 1) ⟶ T k)
    (hf : ∀ (k : ℕ) (i : ℤ), i ≤ k → IsIso (homologyMap (f k) i))
    (hk : ∀ k : ℕ, IsZero ((T k).homology (k + 1))) :
    ∃ (X : ChainComplex A ℤ) (g : ∀ k, X ⟶ T k), (∀ n, Projective (X.X n)) ∧ boundedBelow A X ∧
      (∀ k, Nonempty (Homotopy (g (k + 1) ≫ f k) (g k))) ∧
        ∀ (k : ℕ) (i : ℤ), i ≤ k → IsIso (homologyMap (g k) i) := by
  -- The strict models of the terms.
  let S (k : ℕ) := { W : Σ W : ChainComplex A ℤ, W ⟶ T k //
    (∀ n, Projective (W.1.X n)) ∧ boundedBelow A W.1 ∧ QuasiIso W.2 }
  have next (k : ℕ) (W : S k) : ∃ (W' : S (k + 1)) (π : W'.1.1 ⟶ W.1.1),
      Nonempty (Homotopy (W'.1.2 ≫ f k) (π ≫ W.1.2)) ∧ ∀ i : ℤ, i ≤ k → IsIso (π.f i) := by
    obtain ⟨⟨W, v⟩, hW, hW', _⟩ := W
    obtain ⟨W', v', π, h₁, h₂, h₃, h₄, h₅⟩ :=
      exists_tower_step (hT (k + 1)) (hT' (k + 1)) hW hW' (f k) v k (hf k) (hk k)
    exact ⟨⟨⟨W', v'⟩, h₁, h₂, h₃⟩, π, h₄, h₅⟩
  choose nx π h₁ h₂ using next
  let W (k : ℕ) : S k := Nat.rec ⟨⟨T 0, 𝟙 _⟩, hT 0, hT' 0, inferInstance⟩ (fun k W ↦ nx k W) k
  obtain ⟨X, ρ, hρ, hρ'⟩ := exists_isIso_f_of_tower (fun k ↦ (W k).1.1) (fun k ↦ π k (W k))
    fun k ↦ h₂ k (W k)
  have h₃ (k : ℕ) : Nonempty (Homotopy ((ρ (k + 1) ≫ (W (k + 1)).1.2) ≫ f k)
      (ρ k ≫ (W k).1.2)) := by
    obtain ⟨H⟩ := h₁ k (W k)
    refine ⟨(Homotopy.ofEq (Category.assoc _ _ _)).trans ((H.compLeft (ρ (k + 1))).trans
      (Homotopy.ofEq ?_))⟩
    rw [← Category.assoc]
    exact congrArg (· ≫ _) (hρ k)
  refine ⟨X, fun k ↦ ρ k ≫ (W k).1.2, fun n ↦ ?_, ?_, h₃, fun k i hi ↦ ?_⟩
  · have := hρ' n.toNat n (Int.self_le_toNat n)
    exact Projective.of_iso (asIso ((ρ n.toNat).f n)).symm ((W n.toNat).2.1 n)
  · obtain ⟨a, ha⟩ := (boundedBelow_iff _).1 (W 0).2.2.1
    refine (boundedBelow_iff X).2 ⟨min a 0, fun i hi ↦ ?_⟩
    have := hρ' 0 i (hi.le.trans (min_le_right _ _))
    exact (ha i (hi.trans_le (min_le_left _ _))).of_iso (asIso ((ρ 0).f i))
  · obtain ⟨H⟩ := h₃ k
    rw [← H.homologyMap_eq, homologyMap_comp, homologyMap_comp]
    have := hf k i hi
    have := (W (k + 1)).2.2.2
    have : IsIso (homologyMap (W (k + 1)).1.2 i) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
    have := isIso_homologyMap_of_isIso_f (ρ (k + 1)) i fun j hj ↦
      hρ' (k + 1) j (by push_cast; lia)
    infer_instance

end HigherAlgebra.Homology
