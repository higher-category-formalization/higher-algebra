module

public import HigherAlgebra.ColoredOperad.OperatorSection

/-!
# Commutative monoid objects as sections

Let `C` be a symmetric monoidal category. A commutative monoid object `M` of `C` gives a section of
the projection from the category of operators of `C` to finite pointed sets. All values of the
section are `M`, and the component of the morphism over `α` at `j` is the iterated multiplication
along the ordered fiber of `α` over `j`. This is a functor `commMonSections C`.

* The functor is fully faithful for natural transformations over the identity
  (`existsUnique_commMonSections_map_eq`). By naturality, such a transformation has the same
  component `f` everywhere, and the maps to `⟨1⟩` from `⟨0⟩` and `⟨2⟩` show that `f` is a map of
  monoid objects.
* A section whose comparison maps are isomorphisms is isomorphic over the identity to the section of
  its underlying commutative monoid object (`exists_iso_commMonSections`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonObj

universe w v u

namespace HigherAlgebra

open ListTensor FinitePointed

namespace ColoredOperad

open Operators

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

namespace OperatorSection

variable {s t : OperatorSection.{w} C}

/-! ### Maps of sections -/

/-- A natural transformation over the identity, given by maps of the values of two sections. -/
@[simps]
noncomputable def homMk (φ : ∀ S i, s.obj S i ⟶ t.obj S i)
    (h : ∀ {S T : FinitePointed.{w}} (α : S ⟶ T) (j), s.map α j ≫ φ T j =
      listTensorMap (φ S) (fiberList α j) ≫ t.map α j) : s.toFunctor ⟶ t.toFunctor where
  app S := ofFamily (φ S)
  naturality {S T} α :=
    (ofTensor_comp_ofFamily (A := of _ S (s.obj S)) α (s.map α) (φ T)).trans
      ((congrArg (ofTensor (A := of _ S (s.obj S)) (B := of _ T (t.obj T)) α) (funext (h α))).trans
        (ofFamily_comp_ofTensor (B := of _ T (t.obj T)) (φ S) α (t.map α)).symm)

/-- Every natural transformation over the identity is given by maps of the values. -/
theorem exists_homMk_eq (θ : s.toFunctor ⟶ t.toFunctor)
    (hθ : ∀ S, (ofSymmetricMonoidal.{w} C).projection.map (θ.app S) = 𝟙 S) :
    ∃ φ h, homMk (s := s) (t := t) φ h = θ := by
  choose φ hφ using fun S ↦ exists_ofFamily_eq (θ.app S) (hθ S)
  refine ⟨φ, fun {S T} α j ↦ ?_, NatTrans.ext (funext hφ)⟩
  have h := θ.naturality α
  rw [← hφ, ← hφ] at h
  exact congrFun (ofTensor_injective (A := of _ S (s.obj S)) (B := of _ T (t.obj T)) α
    ((ofTensor_comp_ofFamily (A := of _ S (s.obj S)) α (s.map α) (φ T)).symm.trans
      (h.trans (ofFamily_comp_ofTensor (B := of _ T (t.obj T)) (φ S) α (t.map α))))) j

/-- A natural transformation is an isomorphism if the maps of the values are isomorphisms. -/
theorem isIso_homMk (φ : ∀ S i, s.obj S i ⟶ t.obj S i) (h) [∀ S i, IsIso (φ S i)] :
    IsIso (homMk (s := s) (t := t) φ h) := by
  have (S : FinitePointed.{w}) : IsIso ((homMk (s := s) (t := t) φ h).app S) :=
    (isIso_ofFamily_iff (φ S)).2 inferInstance
  exact NatIso.isIso_of_isIso_app _

/-- The section of a commutative monoid object. -/
@[simps]
noncomputable def ofCommMon (M : CommMon C) : OperatorSection.{w} C where
  obj _ _ := M.X
  map α j := iteratedMul η[M.X] μ[M.X] (fiberList α j)
  ofTensor_map_id S := by
    rw [← ofFamily_id]
    refine congrArg (ofTensor (A := of _ S fun _ ↦ M.X) (B := of _ S fun _ ↦ M.X) (𝟙 S))
      (funext fun j ↦ ?_)
    rw [Category.comp_id, ← iteratedMul_singleton (MonObj.mul_one M.X) j, permute_iteratedMul]
  ofTensor_map_comp {S T U} α β := by
    refine Eq.trans (congrArg (ofTensor (A := of _ S fun _ ↦ M.X)
      (B := of _ U fun _ ↦ M.X) (α ≫ β)) (funext fun k ↦ ?_))
      (ofTensor_comp (A := of _ S _) (B := of _ T _) (D := of _ U _) α _ β _).symm
    exact ((permute _ _ _ _ _ ≫= join_iteratedMul M _ _).trans (permute_iteratedMul M _ _)).symm

end OperatorSection

open OperatorSection

variable (C) in
/-- The functor from commutative monoid objects to sections of the projection. -/
@[simps]
noncomputable def commMonSections :
    CommMon C ⥤ (FinitePointed.{w} ⥤ (ofSymmetricMonoidal.{w} C).Operators) where
  obj M := (ofCommMon M).toFunctor
  map {M N} f := homMk (s := ofCommMon M) (t := ofCommMon N) (fun _ _ ↦ f.hom.hom) fun _ _ ↦
    (listTensorMap_iteratedMul f.hom.hom (IsMonHom.one_hom _) (IsMonHom.mul_hom _) _).symm
  map_id _ := NatTrans.ext (funext fun _ ↦ ofFamily_id)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ (ofFamily_comp _ _).symm)

/-- The functor `commMonSections` takes values in the sections of the projection. -/
theorem commMonSections_comp_projection :
    commMonSections.{w} C ⋙ (Functor.whiskeringRight _ _ _).obj
      (ofSymmetricMonoidal.{w} C).projection = (Functor.const _).obj (𝟭 _) :=
  rfl

variable {M N : CommMon C}

/-- A family of maps that is compatible with all iterated multiplications along ordered fibers is
constant, and its value is a map of monoid objects. -/
private theorem exists_hom_of_family
    (φ : ∀ S : FinitePointed.{w}, ULift.{w} (Fin S.arity) → (M.X ⟶ N.X))
    (h : ∀ {S T : FinitePointed.{w}} (α : S ⟶ T) (j : ULift.{w} (Fin T.arity)),
      iteratedMul η[M.X] μ[M.X] (fiberList α j) ≫ φ T j =
        listTensorMap (X := fun _ ↦ M.X) (Y := fun _ ↦ N.X) (φ S) (fiberList α j) ≫
          iteratedMul η[N.X] μ[N.X] (fiberList α j)) :
    ∃ f : M ⟶ N, ∀ S i, φ S i = f.hom.hom := by
  let f : M.X ⟶ N.X := φ (FinitePointed.obj 1) ⟨0⟩
  have hl {S : FinitePointed.{w}} (l : List (ULift.{w} (Fin S.arity))) (hl : l.Nodup) :
      iteratedMul η[M.X] μ[M.X] l ≫ f =
        listTensorMap (X := fun _ ↦ M.X) (Y := fun _ ↦ N.X) (φ S) l ≫
          iteratedMul η[N.X] μ[N.X] l := by
    have hp := perm_fiberList_indicator hl
    have hn := nodup_fiberList (indicator l) ⟨0⟩
    rw [← permute_iteratedMul M hp hn, ← permute_iteratedMul N hp hn, ← permute_naturality_assoc,
      Category.assoc, h (indicator l) ⟨0⟩]
  have hM := MonObj.mul_one M.X
  have hN := MonObj.mul_one N.X
  have hf (S : FinitePointed.{w}) (i) : φ S i = f := by
    have h₁ := hl [i] (List.nodup_singleton i)
    rw [iteratedMul_singleton hM, iteratedMul_singleton hN] at h₁
    have h₂ : (ρ_ M.X).hom ≫ f = φ S i ▷ 𝟙_ C ≫ (ρ_ N.X).hom := by
      rw [← tensorHom_id]
      exact h₁
    rw [rightUnitor_naturality] at h₂
    exact ((cancel_epi _).1 h₂).symm
  have h₀ : η[M.X] ≫ f = η[N.X] :=
    (hl (S := FinitePointed.obj 0) [] List.nodup_nil).trans (Category.id_comp _)
  have h₂ : μ[M.X] ≫ f = (f ⊗ₘ f) ≫ μ[N.X] := by
    have h₂ : (M.X ◁ (M.X ◁ η[M.X] ≫ μ[M.X]) ≫ μ[M.X]) ≫ f =
        (f ⊗ₘ f ⊗ₘ 𝟙 (𝟙_ C)) ≫ N.X ◁ (N.X ◁ η[N.X] ≫ μ[N.X]) ≫ μ[N.X] := by
      have := hl (S := FinitePointed.obj 2) [⟨0⟩, ⟨1⟩] (by simp)
      rwa [funext (hf (FinitePointed.obj 2))] at this
    rw [hM, hN, tensorHom_id, tensorHom_comp_whiskerLeft_assoc, rightUnitor_naturality,
      ← whiskerLeft_comp_tensorHom_assoc, Category.assoc] at h₂
    exact (cancel_epi _).1 h₂
  exact ⟨CommMon.homMk (.mk' f h₀ h₂), hf⟩

/-- A natural transformation over the identity between the sections of commutative monoid objects
comes from a unique map of commutative monoid objects. -/
theorem existsUnique_commMonSections_map_eq
    (θ : (commMonSections.{w} C).obj M ⟶ (commMonSections.{w} C).obj N)
    (hθ : ∀ S, (ofSymmetricMonoidal.{w} C).projection.map (θ.app S) = 𝟙 S) :
    ∃! f : M ⟶ N, (commMonSections.{w} C).map f = θ := by
  obtain ⟨φ, h, rfl⟩ := exists_homMk_eq (s := ofCommMon M) (t := ofCommMon N) θ hθ
  obtain ⟨f, hf⟩ := exists_hom_of_family (M := M) (N := N) φ h
  refine ⟨f, NatTrans.ext (funext fun S ↦ congrArg ofFamily (funext fun i ↦ (hf S i).symm)),
    fun g hg ↦ CommMon.hom_ext _ _ ?_⟩
  exact (congrFun (ofFamily_injective
    (congrArg (fun t ↦ t.app (FinitePointed.obj.{w} 1)) hg)) ⟨0⟩).trans (hf _ _)

/-- A section whose comparison maps are isomorphisms is isomorphic over the identity to the section
of its underlying commutative monoid object. -/
theorem exists_iso_commMonSections (s : OperatorSection.{w} C) [∀ S i, IsIso (s.comparison S i)] :
    ∃ e : s.toFunctor ≅ (commMonSections.{w} C).obj s.toCommMon,
      ∀ S, (ofSymmetricMonoidal.{w} C).projection.map (e.hom.app S) = 𝟙 S := by
  let θ := homMk (s := s) (t := ofCommMon s.toCommMon) s.comparison fun α j ↦
    (s.map_comparison α j).trans (s.mul_eq_iteratedMul _ _)
  have : IsIso θ :=
    @isIso_homMk _ _ _ _ s (ofCommMon s.toCommMon) s.comparison _ ‹_›
  exact ⟨@asIso _ _ _ _ θ this, fun _ ↦ rfl⟩

end ColoredOperad

end HigherAlgebra
