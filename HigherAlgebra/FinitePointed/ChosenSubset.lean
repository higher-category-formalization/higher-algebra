module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.NerveCartesianFibrations

/-!
# Finite pointed sets with a chosen subset

Higher Algebra, Notation 2.4.1.2 and Remark 2.4.1.3, pp. 283–284. An arrow into
`(Y, T)` over a pointed map `f : X ⟶ Y` exists from `(X, S)` exactly when
the inverse image of `T` lies in `S`. The fiber over `X` therefore has the
reverse inclusion order. Construction 2.4.1.4 uses the projection, and
Proposition 2.4.1.5 restricts along the section selecting all inputs.
-/

@[expose] public section

open CategoryTheory HigherToposTheory

universe u

namespace HigherAlgebra.FinitePointed

/-- An object of Γ× consists of a finite pointed set and a subset of its ordinary elements. -/
def ChosenSubset : Type u := Σ X : FinitePointed.{u}, Set (ULift.{u} (Fin X.arity))

namespace ChosenSubset

/-- Equip `X` with the given set of ordinary inputs. -/
def mk (X : FinitePointed.{u}) (S : Set (ULift.{u} (Fin X.arity))) : ChosenSubset.{u} :=
  ⟨X, S⟩

instance : SmallCategory ChosenSubset.{u} :=
  { Hom := fun A B ↦ {f : A.1 ⟶ B.1 // ∀ x y, f.toFun (some x) = some y → y ∈ B.2 → x ∈ A.2}
    id := fun A ↦ ⟨𝟙 A.1, fun _ _ h hy ↦ (Option.some.inj h).symm ▸ hy⟩
    comp := fun f g ↦ ⟨f.1 ≫ g.1, by
      intro x z h hz
      change g.1.toFun (f.1.toFun (some x)) = some z at h
      cases he : f.1.toFun (some x) with
      | none =>
        rw [he, show g.1.toFun none = none from g.1.map_point] at h
        contradiction
      | some y =>
        rw [he] at h
        exact f.2 x y he (g.2 y z h hz)⟩
    id_comp := fun f ↦ Subtype.ext (Category.id_comp f.1)
    comp_id := fun f ↦ Subtype.ext (Category.comp_id f.1)
    assoc := fun f g h ↦ Subtype.ext (Category.assoc f.1 g.1 h.1) }

/-- The projection forgets the subset and keeps the underlying pointed map. -/
def projection : ChosenSubset.{u} ⥤ FinitePointed.{u} := { obj := fun A ↦ A.1, map := fun f ↦ f.1 }

/-- Transport a chosen subset against a pointed map. Inputs sent to the basepoint are excluded. -/
def inverseImage {X : FinitePointed.{u}} (B : ChosenSubset.{u}) (f : X ⟶ B.1) : ChosenSubset.{u} :=
  mk X {x | ∃ y ∈ B.2, f.toFun (some x) = some y}

/-- The arrow over `f` whose source carries exactly the inverse image of the chosen subset. -/
def lift {X : FinitePointed.{u}} (B : ChosenSubset.{u}) (f : X ⟶ B.1) : inverseImage B f ⟶ B :=
  ⟨f, fun _ y h hy ↦ ⟨y, hy, h⟩⟩

/-- An arrow over `g ≫ f` already satisfies the subset condition for the map over `g` into
the inverse image. Its underlying map determines the factorization uniquely. -/
theorem lift_isStronglyCartesian {X : FinitePointed.{u}} (B : ChosenSubset.{u}) (f : X ⟶ B.1) :
    projection.IsStronglyCartesian f (lift B f) where
  toIsHomLift := .map (lift B f)
  universal_property' := by
    intro A g ψ hψ
    have eq : g ≫ f = ψ.1 :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ projection A B (g ≫ f) ψ hψ
    let χ : A ⟶ inverseImage B f := ⟨g, by
      intro x y hx hy
      obtain ⟨z, hz, he⟩ := hy
      apply ψ.2 x z _ hz
      rw [← eq]
      change f.toFun (g.toFun (some x)) = some z
      exact (congrArg f.toFun hx).trans he⟩
    refine ⟨χ, ⟨.map χ, Subtype.ext eq⟩, ?_⟩
    intro δ hδ
    apply Subtype.ext
    exact (@IsHomLift.eq_of_isHomLift _ _ _ _ projection A (inverseImage B f) g δ hδ.1).symm

/-- The inverse-image lifts make the projection a Grothendieck fibration. -/
theorem isFibered : projection.{u}.IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun B _ f ↦
    ⟨inverseImage B f, lift B f, lift_isStronglyCartesian B f⟩

/-- The section of Remark 2.4.1.3. It selects all ordinary inputs, including the empty family. -/
def allInputs : FinitePointed.{u} ⥤ ChosenSubset.{u} where
  obj X := mk X Set.univ
  map f := ⟨f, fun _ _ _ _ ↦ Set.mem_univ _⟩

/-- The projection from Γ× has Cartesian nerve, by HTT Remark 2.4.2.2. -/
theorem isCartesianFibration : IsCartesianFibration (nerveMap projection.{u}) :=
  (isCartesianFibration_nerveMap_iff_isFibered projection).2 isFibered

/-- The specified lifts and both fibration assertions of Notation 2.4.1.2. -/
theorem fibration :
    (∀ (B : ChosenSubset.{u}) (X : FinitePointed.{u}) (f : X ⟶ B.1),
      ∃ φ : inverseImage B f ⟶ B, projection.map φ = f ∧ projection.IsStronglyCartesian f φ) ∧
      projection.{u}.IsFibered ∧ IsCartesianFibration (nerveMap projection.{u}) :=
  ⟨fun B _ f ↦ ⟨lift B f, rfl, lift_isStronglyCartesian B f⟩, isFibered, isCartesianFibration⟩

/-- Forgetting the full subset recovers the original pointed map on the nose. -/
theorem allInputs_projection : allInputs.{u} ⋙ projection = 𝟭 _ := rfl

/-- The same composite is the identity on every simplex of the nerve. -/
theorem nerveMap_allInputs_projection :
    nerveMap allInputs.{u} ≫ nerveMap projection = 𝟙 FinitePointed.nerve.{u} := rfl

/-- The all-inputs functor witnesses both section equations in Remark 2.4.1.3. -/
theorem sectionEquations :
    ∃ s : FinitePointed.{u} ⥤ ChosenSubset.{u}, (∀ X, s.obj X = mk X Set.univ) ∧
      s ⋙ projection = 𝟭 _ ∧ nerveMap s ≫ nerveMap projection = 𝟙 FinitePointed.nerve.{u} :=
  ⟨allInputs, fun _ ↦ rfl, allInputs_projection, nerveMap_allInputs_projection⟩

end ChosenSubset

end HigherAlgebra.FinitePointed
