module

public import HigherAlgebra.Pointed.CofiberSequences
public import HigherAlgebra.Pointed.SuspensionGroup
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherAlgebra.Pointed.CofiberChoices
import HigherAlgebra.Quasicategories.ArrowsToFinal
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Suspension functors

Let `C` be a pointed quasicategory in which every arrow has a cofiber. Evaluation at the vertex 00
is a trivial Kan fibration from the suspension squares to `C`. So suspension squares can be chosen
functorially, and any two such choices are homotopic. A choice `σ` gives a suspension functor
`suspension σ : C ⟶ C`.

The proof first chooses the arrows from the objects to zero objects, and then the cofibers of these
arrows.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open HigherAlgebra.Limits
open HigherAlgebra.Quasicategories (exists_extension_of_isFinal)
open LeanFormalizations.Quasicategories (IsZero IsPointed IsFinal
  exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

/-- The full simplicial subset of squares on the suspension squares. -/
@[expose] def suspensionSquares (C : SSet.{u}) :
    ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).Subcomplex :=
  HigherToposTheory.fullSubcategory _ fun q =>
    ∃ X S, IsSuspensionSquare X S (SSet.HomotopyCategory.objEquiv q)

variable {C : SSet.{u}}

/-- A family of squares consists of suspension squares if its vertices are suspension squares. -/
theorem range_le_suspensionSquares {K : SSet.{u}} (σ : K ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (h : ∀ x : K _⦋0⦌, ∃ X S, IsSuspensionSquare X S (σ.app _ x)) :
    SSet.Subcomplex.range σ ≤ suspensionSquares C :=
  range_le_fullSubcategory_of_vertices _ _ h

/-- The vertices of `suspensionSquares C` are the suspension squares. -/
theorem isSuspensionSquare_of_mem (q : (suspensionSquares C : SSet.{u}) _⦋0⦌) :
    IsSuspensionSquare ((evalAtVertex (squareShapeVertex 0 0) C).app _ q.1)
      ((evalAtVertex (squareShapeVertex 1 1) C).app _ q.1) q.1 := by
  obtain ⟨X, S, h⟩ := (mem_fullSubcategory_obj_zero _ _).1 q.2
  have h₀ := h.zero_zero
  have h₁ := h.one_one
  subst h₀ h₁
  exact h

/-- Suspension squares are the cofiber sequences whose vertex at 10 is a zero object. -/
theorem isSuspensionSquare_iff {X S : C _⦋0⦌} {q : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌} :
    IsSuspensionSquare X S q ↔ IsCofiberSequence ((SSet.functionSpaceVertexEquiv _ C).symm q) ∧
      IsZero C ((evalAtVertex (squareShapeVertex 1 0) C).app _ q) ∧
      (evalAtVertex (squareShapeVertex 0 0) C).app _ q = X ∧
      (evalAtVertex (squareShapeVertex 1 1) C).app _ q = S := by
  obtain ⟨σ, rfl⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective q
  rw [IsCofiberSequence, Equiv.symm_apply_apply, ← evalAtVertex_app_functionSpaceVertexEquiv]
  exact ⟨fun ⟨⟨h₀, h₁, h, h'⟩, hp⟩ => ⟨⟨h', by rwa [Equiv.symm_apply_apply] at hp⟩, h, h₀, h₁⟩,
    fun ⟨⟨h', hp⟩, h, h₀, h₁⟩ => ⟨⟨h₀, h₁, h, h'⟩, by rwa [Equiv.symm_apply_apply]⟩⟩

variable [C.Quasicategory]

/-- In a pointed quasicategory where every arrow has a cofiber, evaluation at the vertex 00 is a
trivial Kan fibration from the suspension squares. -/
theorem trivialKanFibrations_suspensionSquares (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f) :
    trivialKanFibrations ((suspensionSquares C).ι ≫ evalAtVertex (squareShapeVertex 0 0) C) := by
  have ev (j : Fin 2) : (pre SSet.ι₀).app C ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm j) C =
      evalAtVertex (squareShapeVertex j 0) C := by
    rw [pre_app_comp_evalAtVertex]
    rfl
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms]
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {f b} sq => ?_⟩
  let q := f ≫ (suspensionSquares C).ι
  have hq (x : A _⦋0⦌) := isSuspensionSquare_iff.1 (isSuspensionSquare_of_mem (f.app _ x))
  obtain ⟨z, hz⟩ := hC
  obtain ⟨a, ha, ha₀, ha₁⟩ := exists_extension_of_isFinal hz.2 i (q ≫ (pre SSet.ι₀).app C) b
    (by rw [Category.assoc, ev, Category.assoc, sq.w]) fun x => by
      rw [Category.assoc, ev]
      exact (hq x).2.1.2
  let c : A ⟶ (cofiberSequences C : SSet.{u}) := SSet.Subcomplex.lift q
    (range_le_fullSubcategory_of_vertices _ _ fun x => (hq x).1)
  have hc : c ≫ (cofiberSequences C).ι = q := SSet.Subcomplex.lift_ι _ _
  have ht := trivialKanFibrations_topEdge ⟨z, hz⟩ h
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms] at ht
  have sq' : CommSq c i (topEdge C) a := ⟨by rw [topEdge, reassoc_of% hc, ha]⟩
  obtain ⟨l, hl, hl'⟩ := ((ht i hi).sq_hasLift sq').exists_lift
  have hl₁ (j : Fin 2) : (l ≫ (cofiberSequences C).ι) ≫ evalAtVertex (squareShapeVertex j 0) C =
      a ≫ evalAtVertex (SSet.stdSimplex.obj₀Equiv.symm j) C := by
    rw [← ev, ← hl', topEdge]
    simp only [Category.assoc]
  let m : B ⟶ (suspensionSquares C : SSet.{u}) := SSet.Subcomplex.lift
    (l ≫ (cofiberSequences C).ι) (range_le_suspensionSquares _ fun x =>
      ⟨_, _, isSuspensionSquare_iff.2 ⟨(mem_fullSubcategory_obj_zero _ _).1 (l.app _ x).2,
        isZero_of_isFinal hz ((ConcreteCategory.congr_hom (NatTrans.congr_app (hl₁ 1) (op ⦋0⦌)) x) ▸
          ha₁ x), rfl, rfl⟩⟩)
  have hm : m ≫ (suspensionSquares C).ι = l ≫ (cofiberSequences C).ι := SSet.Subcomplex.lift_ι _ _
  refine ⟨⟨m, ?_, ?_⟩⟩
  · rw [← cancel_mono (suspensionSquares C).ι, Category.assoc, hm, reassoc_of% hl, hc]
  · rw [reassoc_of% hm, ← Category.assoc, hl₁, ha₀]

omit [C.Quasicategory] in
/-- A functorial choice of suspension squares: the square of `x` is a suspension square with `x` at
the vertex 00. -/
structure IsSuspensionSection (σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) : Prop where
  comp_evalAtVertex_zero_zero : σ ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C
  isSuspensionSquare (x : C _⦋0⦌) :
    IsSuspensionSquare x ((σ ≫ evalAtVertex (squareShapeVertex 1 1) C).app _ x) (σ.app _ x)

omit [C.Quasicategory] in
/-- The definition of a functorial choice in terms of the squares as maps to `C`. -/
theorem isSuspensionSection_iff {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} :
    IsSuspensionSection σ ↔ σ ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌, let τ := (SSet.functionSpaceVertexEquiv _ C).symm (σ.app (op ⦋0⦌) x)
        IsZero C (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
          IsZero C (τ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare τ := by
  have ev (x : C _⦋0⦌) (v) : ((SSet.functionSpaceVertexEquiv _ C).symm (σ.app (op ⦋0⦌) x)).app
      (op ⦋0⦌) v = (evalAtVertex v C).app _ (σ.app _ x) := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  simp only [ev]
  exact ⟨fun h => ⟨h.1, fun x => ⟨(h.2 x).one_zero, (h.2 x).zero_one, (h.2 x).isPushoutSquare⟩⟩,
    fun h => ⟨h.1, fun x => ⟨⟨ConcreteCategory.congr_hom (NatTrans.congr_app h.1 (op ⦋0⦌)) x, rfl,
      (h.2 x).1, (h.2 x).2.1⟩, (h.2 x).2.2⟩⟩⟩

/-- The suspension functor of a functorial choice of suspension squares: the vertex 11. -/
@[expose] noncomputable def suspension (σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) : C ⟶ C :=
  σ ≫ evalAtVertex (squareShapeVertex 1 1) C

/-- In a pointed quasicategory where every arrow has a cofiber, suspension squares can be chosen
functorially. -/
theorem exists_isSuspensionSection (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f) :
    ∃ σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C, IsSuspensionSection σ := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_suspensionSquares hC h)
  rw [← Category.assoc] at hs
  refine ⟨s ≫ (suspensionSquares C).ι, hs, fun x => ?_⟩
  have h := isSuspensionSquare_of_mem (s.app _ x)
  have hx : (evalAtVertex (squareShapeVertex 0 0) C).app _ (s.app _ x).1 = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) x
  rw [hx] at h
  exact h

/-- Any two functorial choices of suspension squares are homotopic. -/
theorem IsSuspensionSection.areHomotopic (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f)
    {σ τ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hσ : IsSuspensionSection σ)
    (hτ : IsSuspensionSection τ) : AreHomotopic σ τ := by
  have := quasicategory_ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C
  have : (suspensionSquares C : SSet.{u}).Quasicategory := by
    unfold suspensionSquares
    infer_instance
  let p := (suspensionSquares C).ι ≫ evalAtVertex (squareShapeVertex 0 0) C
  have hp : SSet.categoricalEquivalences p := SSet.categoricalEquivalence_of_rlp_monomorphisms (by
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_suspensionSquares hC h)
  obtain ⟨r, hr, -⟩ := (SSet.categoricalEquivalences_iff_exists_inverse p).1 hp
  have hr := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr
  -- Both choices are lifts of the identity along the equivalence `p`.
  have key {ρ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hρ : IsSuspensionSection ρ) :
      AreHomotopic (r ≫ (suspensionSquares C).ι) ρ := by
    let l := SSet.Subcomplex.lift ρ (range_le_suspensionSquares ρ fun x =>
      ⟨_, _, hρ.isSuspensionSquare x⟩)
    have hl : l ≫ (suspensionSquares C).ι = ρ := SSet.Subcomplex.lift_ι _ _
    have hlp : l ≫ p = 𝟙 C := by
      rw [← Category.assoc, hl, hρ.comp_evalAtVertex_zero_zero]
    have := (hr.comp_left l).comp_right (suspensionSquares C).ι
    rwa [← Category.assoc l, hlp, Category.id_comp, Category.comp_id, hl] at this
  exact (key hσ).symm.trans (key hτ)

namespace IsSuspensionSection

variable {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

/-- A morphism `φ : x ⟶ y` of the homotopy category gives a map from the chosen square of `x` to the
chosen square of `y`. Its value at 11 is the suspension of `φ`. -/
theorem hasSquareMap (hσ : IsSuspensionSection σ) {x y : C _⦋0⦌}
    (φ : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    HasSquareMap (σ.app _ x) (σ.app _ y) φ
      ((SSet.mapHomotopyCategory (suspension σ)).map φ) := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  exact ⟨e.map σ, e, e.map (suspension σ),
    ConcreteCategory.congr_hom (NatTrans.congr_app hσ.comp_evalAtVertex_zero_zero (op ⦋1⦌)) e.edge,
    rfl, rfl, (SSet.mapHomotopyCategory_map_homMk _ _).symm⟩

end IsSuspensionSection

end HigherAlgebra.Pointed
