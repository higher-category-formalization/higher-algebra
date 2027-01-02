module

public import HigherAlgebra.Quasicategory.OvercategoryBaseChange
public import HigherAlgebra.Topology.LittleCubesWreathOvercategory.SingularRestriction
public import HigherAlgebra.Topology.LittleCubesWreathOvercategory.TopPresheafOver
public import HigherToposTheory.Chapter1.OrdinalThickeningEquivalence
public import HigherToposTheory.Chapter2.NervePointSlicePostcomposition
public import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import all HigherAlgebra.Topology.LittleCubesWreathOvercategory.TopPresheafOver
import HigherToposTheory.Chapter1.TopologicalEquivalenceCore
import HigherToposTheory.Chapter2.CartesianOvercategories

/-!
# Restricted representable presheaves

A wide restriction of a CGWH-enriched category and compatible subspaces of
arrows to an apex define a topological presheaf. The total space has a
natural comparison to the ambient slice at that apex.
-/

@[expose] public section

noncomputable section

open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace HigherAlgebra.Topology

local notation "CG" => CompactlyGeneratedWeakHausdorff

variable {C : TopologicalCategory.{u, u}}

/-- A wide restriction of a topological category specified by its subspaces of arrows. -/
structure WideRestriction (C : TopologicalCategory.{u, u}) where
  arrows : ∀ A B : C, Set (A ⟶[CG] B).obj
  id_mem : ∀ (A : C) (x : (𝟙_ CG).obj), cgUnderlyingMap (eId CG A) x ∈ arrows A A
  comp_mem : ∀ (A B D : C) (f : (A ⟶[CG] B).obj) (g : (B ⟶[CG] D).obj),
    f ∈ arrows A B → g ∈ arrows B D → cgUnderlyingMap (eComp CG A B D) (f, g) ∈ arrows A D

namespace WideRestriction

variable (R : WideRestriction C)

/-- Restricted CGWH mapping space between `A` and `B`. -/
abbrev hom (A B : C) : CG := cgSubspace (A ⟶[CG] B) (R.arrows A B)

/-- Inclusion of the restricted mapping space into the ambient mapping space. -/
abbrev incl (A B : C) : hom R A B ⟶ (A ⟶[CG] B) := cgSubspaceInclusion _ _

/-- Lift a CGWH morphism into a subspace `s ⊆ Y` from pointwise membership. -/
def lift {X Y : CG} {s : Set Y.obj} (f : X ⟶ Y)
    (hf : ∀ p, cgUnderlyingMap f p ∈ s) : X ⟶ cgSubspace Y s :=
  (cgSubspaceHomEquiv X Y s).symm
    ⟨fun p ↦ ⟨cgUnderlyingMap f p, hf p⟩, (cgUnderlyingMap f).continuous.codRestrict hf⟩

/-- Enriched identity morphism in the wide restriction `R`. -/
def rid (A : C) : 𝟙_ CG ⟶ hom R A A := lift (eId CG A) (R.id_mem A)

/-- Enriched composition morphism in the wide restriction `R`. -/
def rcomp (A B D : C) : hom R A B ⊗ hom R B D ⟶ hom R A D :=
  lift ((incl R A B ⊗ₘ incl R B D) ≫ eComp CG A B D) (by
    intro p
    erw [cgUnderlyingMap_comp, cgUnderlyingMap_tensorHom]
    exact R.comp_mem A B D p.1.val p.2.val p.1.property p.2.property)

private instance (A B : C) : Mono (incl R A B) where
  right_cancellation _ _ h := cgHom_ext fun a ↦ Subtype.ext
    (congrArg (fun k ↦ cgUnderlyingMap k a) h)

@[reassoc] private theorem rid_incl (A : C) : rid R A ≫ incl R A A = eId CG A :=
  cgHom_ext fun _ ↦ rfl

@[reassoc] private theorem rcomp_incl (A B D : C) :
    rcomp R A B D ≫ incl R A D = (incl R A B ⊗ₘ incl R B D) ≫ eComp CG A B D :=
  cgHom_ext fun _ ↦ rfl

/-- The wide topological subcategory with the specified arrow spaces. -/
def category : TopologicalCategory.{u, u} where
  Obj := C.Obj
  enrichment :=
    { Hom := hom R
      id := rid R
      comp := rcomp R
      id_comp := fun x y ↦ by
        apply (cancel_mono (incl R x y)).mp
        rw [Category.assoc, Category.assoc, rcomp_incl, Category.id_comp,
          ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, rid_incl,
          tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc,
          e_id_comp, Category.comp_id]
      comp_id := fun x y ↦ by
        apply (cancel_mono (incl R x y)).mp
        rw [Category.assoc, Category.assoc, rcomp_incl, Category.id_comp,
          ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, rid_incl,
          tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc,
          e_comp_id, Category.comp_id]
      assoc := fun w x y z ↦ by
        apply (cancel_mono (incl R w z)).mp
        rw [Category.assoc, Category.assoc, Category.assoc, rcomp_incl, rcomp_incl]
        rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.id_comp,
          rcomp_incl, rcomp_incl]
        have hleft := (tensorHom_comp_tensorHom
          (incl R w x ⊗ₘ incl R x y) (incl R y z) (eComp CG w x y) (𝟙 (y ⟶[CG] z))).symm
        have hright := (tensorHom_comp_tensorHom
          (incl R w x) (incl R x y ⊗ₘ incl R y z) (𝟙 (w ⟶[CG] x)) (eComp CG x y z)).symm
        rw [Category.comp_id, tensorHom_id] at hleft
        rw [Category.comp_id, id_tensorHom] at hright
        rw [hleft, hright, Category.assoc, Category.assoc, ← associator_inv_naturality_assoc, e_assoc] }

/-- Inclusion of the selected arrow spaces. -/
def inclusion : category R ⟶ C where
  obj x := x
  map x y := incl R x y
  map_id x := by exact rid_incl R x
  map_comp x y z := by exact rcomp_incl R x y z


@[reassoc] private theorem lift_incl {X Y : CG} {s : Set Y.obj} (f : X ⟶ Y)
    (hf : ∀ p, cgUnderlyingMap f p ∈ s) :
    lift f hf ≫ cgSubspaceInclusion Y s = f := cgHom_ext fun _ ↦ rfl

private theorem subspace_hom_ext {X Y : CG} {s : Set Y.obj} {f g : X ⟶ cgSubspace Y s}
    (h : f ≫ cgSubspaceInclusion Y s = g ≫ cgSubspaceInclusion Y s) : f = g :=
  cgHom_ext fun a ↦ Subtype.ext (congrArg (fun k ↦ cgUnderlyingMap k a) h)

/-- Functor between wide topological restrictions induced by an arrow-preserving enriched functor. -/
def map {D : TopologicalCategory.{u, u}} (S : WideRestriction D) (Φ : C ⟶ D)
    (h : ∀ (A B : C) (f : (A ⟶[CG] B).obj),
      f ∈ R.arrows A B → cgUnderlyingMap (Φ.map A B) f ∈ S.arrows (Φ.obj A) (Φ.obj B)) :
    category R ⟶ category S where
  obj A := Φ.obj A
  map A B := lift (incl R A B ≫ Φ.map A B) fun f ↦ h A B f.val f.property
  map_id A := by
    change C.Obj at A
    apply subspace_hom_ext
    change (rid R A ≫ lift _ _) ≫ incl S _ _ = rid S _ ≫ incl S _ _
    erw [Category.assoc, lift_incl, ← Category.assoc, rid_incl, Φ.map_id, rid_incl]
  map_comp A B D := by
    change C.Obj at A B D
    apply subspace_hom_ext
    change (rcomp R A B D ≫ lift _ _) ≫ incl S _ _ =
      ((lift _ _ ⊗ₘ lift _ _) ≫ rcomp S _ _ _) ≫ incl S _ _
    erw [Category.assoc, Category.assoc, lift_incl, rcomp_incl, ← Category.assoc,
      rcomp_incl, Category.assoc, Φ.map_comp]
    slice_rhs 1 2 => erw [tensorHom_comp_tensorHom, lift_incl, lift_incl]
    erw [tensorHom_comp_tensorHom_assoc]
    rfl

variable (Z : C) (values : ∀ A : C, Set (A ⟶[CG] Z).obj)
  (precomp : ∀ (A B : C) (f : (A ⟶[CG] B).obj) (g : (B ⟶[CG] Z).obj),
    f ∈ R.arrows A B → g ∈ values B → cgUnderlyingMap (eComp CG A B Z) (f, g) ∈ values A)

/-- Selected subspace of morphisms `A ⟶ Z` forming the value of the restricted representable at `A`. -/
abbrev valSpace (A : C) : CG := cgSubspace (A ⟶[CG] Z) (values A)

/-- Inclusion of `valSpace Z values A` into the ambient mapping space `A ⟶[CG] Z`. -/
def valInclusion (A : C) : valSpace Z values A ⟶ (A ⟶[CG] Z) :=
  cgSubspaceInclusion _ _

/-- Precomposition action of `hom R A B` on the restricted mapping spaces into `Z`. -/
def action (A B : C) :
    hom R A B ⊗ valSpace Z values B ⟶ valSpace Z values A :=
  lift ((incl R A B ⊗ₘ valInclusion Z values B) ≫ eComp CG A B Z) (by
    intro p
    erw [cgUnderlyingMap_comp, cgUnderlyingMap_tensorHom]
    exact precomp A B p.1.val p.2.val p.1.property p.2.property)

@[reassoc] private theorem action_incl (A B : C) :
    action R Z values precomp A B ≫ valInclusion Z values A =
      (incl R A B ⊗ₘ valInclusion Z values B) ≫ eComp CG A B Z :=
  cgHom_ext fun _ ↦ rfl

/-- A subpresheaf of the represented topological mapping spaces, on the wide restriction. -/
def restrictedRepresentable : TopPresheaf (category R) where
  obj := fun A ↦ valSpace (C := C) Z values A
  act := action R Z values precomp
  id_act A := by
    change C.Obj at A
    apply subspace_hom_ext
    change (λ_ _).inv ≫ rid R A ▷ _ ≫ action R Z values precomp A A ≫ valInclusion Z values A =
      𝟙 _ ≫ valInclusion Z values A
    rw [action_incl, Category.id_comp,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, rid_incl,
      tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc,
      e_id_comp, Category.comp_id]
  comp_act A B D := by
    change C.Obj at A B D
    apply subspace_hom_ext
    change (α_ _ _ _).inv ≫ rcomp R A B D ▷ _ ≫ action R Z values precomp A D ≫
        valInclusion Z values A = _ ◁ action R Z values precomp B D ≫
        action R Z values precomp A B ≫ valInclusion Z values A
    rw [action_incl, action_incl]
    rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.id_comp,
      rcomp_incl, action_incl]
    have hleft := (tensorHom_comp_tensorHom
      (incl R A B ⊗ₘ incl R B D) (valInclusion Z values D) (eComp CG A B D)
      (𝟙 (D ⟶[CG] Z))).symm
    have hright := (tensorHom_comp_tensorHom
      (incl R A B) (incl R B D ⊗ₘ valInclusion Z values D) (𝟙 (A ⟶[CG] B))
      (eComp CG B D Z)).symm
    rw [Category.comp_id, tensorHom_id] at hleft
    rw [Category.comp_id, id_tensorHom] at hright
    rw [hleft, hright, Category.assoc, Category.assoc, ← associator_inv_naturality_assoc, e_assoc]

/-- Map of restricted representable topological presheaves induced by an enriched functor `Φ`. -/
def restrictedRepresentableMap {D : TopologicalCategory.{u, u}} (S : WideRestriction D)
    (Φ : C ⟶ D)
    (h : ∀ (A B : C) (f : (A ⟶[CG] B).obj),
      f ∈ R.arrows A B → cgUnderlyingMap (Φ.map A B) f ∈ S.arrows (Φ.obj A) (Φ.obj B))
    (w : ∀ B : D, Set (B ⟶[CG] Φ.obj Z).obj)
    (hw : ∀ (A B : D) (f : (A ⟶[CG] B).obj) (g : (B ⟶[CG] Φ.obj Z).obj),
      f ∈ S.arrows A B → g ∈ w B → cgUnderlyingMap (eComp CG A B (Φ.obj Z)) (f, g) ∈ w A)
    (H : ∀ (A : C) (f : (A ⟶[CG] Z).obj),
      f ∈ values A → cgUnderlyingMap (Φ.map A Z) f ∈ w (Φ.obj A)) :
    TopPresheafMap (map R S Φ h) (restrictedRepresentable R Z values precomp)
      (restrictedRepresentable S (Φ.obj Z) w hw) where
  app A := lift (valInclusion Z values A ≫ Φ.map A Z) fun f ↦ H A f.val f.property
  naturality A B := by
    change C.Obj at A B
    apply subspace_hom_ext
    change (action R Z values precomp A B ≫ lift _ _) ≫ valInclusion (Φ.obj Z) w (Φ.obj A) =
      ((lift _ _ ⊗ₘ lift _ _) ≫ action S (Φ.obj Z) w hw (Φ.obj A) (Φ.obj B)) ≫
        valInclusion (Φ.obj Z) w (Φ.obj A)
    erw [Category.assoc, Category.assoc, lift_incl, action_incl, ← Category.assoc,
      action_incl, Category.assoc, Φ.map_comp]
    slice_rhs 1 2 => erw [tensorHom_comp_tensorHom, lift_incl, lift_incl]
    erw [tensorHom_comp_tensorHom_assoc]
    rfl

open HigherAlgebra.Topology
  (ConeCat coneApex coneIncl coneNone coneSome emptyCG overConeApex overOfPresheaf topNerveMap_vertex
    topNerveVertex)
open Limits

/-- Initial morphism out of the empty CGWH space `emptyCG`. -/
def emptyElim (X : CG) : emptyCG.{u} ⟶ X :=
  cgHom ⟨PEmpty.elim, by
    refine continuous_def.2 fun s _ ↦ ?_
    have h : (fun t : (emptyCG.{u}).obj ↦ PEmpty.elim t) ⁻¹' s = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ↦ PEmpty.elim t
    rw [h]
    exact isOpen_empty⟩

/-- Evaluate the formal cone apex at the representing object, preserving the actual restricted
mapping spaces on its incoming arrows. -/
def evaluation : ConeCat (category R) (restrictedRepresentable R Z values precomp) ⟶ C where
  obj x := x.elim Z (fun a ↦ a)
  map x y := match x, y with
    | some A, some B => incl R A B
    | some A, none => valInclusion Z values A
    | none, none => eId CG Z
    | none, some B => emptyElim _
  map_id
    | some A => by exact rid_incl R A
    | none => Category.id_comp _
  map_comp
    | some A, some B, some D => by exact rcomp_incl R A B D
    | some A, some B, none => by exact action_incl R Z values precomp A B
    | some A, none, none => by
      change C.Obj at A
      change (ρ_ (valSpace Z values A)).hom ≫ valInclusion Z values A =
        (valInclusion Z values A ⊗ₘ eId CG Z) ≫ eComp CG (C := C) A Z Z
      rw [tensorHom_def, Category.assoc, ← Iso.eq_inv_comp, ← rightUnitor_inv_naturality_assoc,
        e_comp_id, Category.comp_id]
    | none, none, none => by
      change (λ_ (𝟙_ CG)).hom ≫ eId CG Z = (eId CG Z ⊗ₘ eId CG Z) ≫ eComp CG (C := C) Z Z Z
      rw [tensorHom_def', Category.assoc, ← Iso.eq_inv_comp, ← leftUnitor_inv_naturality_assoc,
        e_id_comp, Category.comp_id]
    | some _, none, some _ => cgHom_ext fun p ↦ PEmpty.elim p.2
    | none, some _, _ => cgHom_ext fun p ↦ PEmpty.elim p.1
    | none, none, some _ => cgHom_ext fun p ↦ PEmpty.elim p.2

/-- Restricting `evaluation` along the cone base inclusion recovers `WideRestriction.inclusion`. -/
theorem evaluation_inclusion :
    coneIncl (category R) (restrictedRepresentable R Z values precomp) ≫
      evaluation R Z values precomp = inclusion R :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun A B ↦ by
    change (𝟙 _ ≫ incl R A B) ≫ eqToHom rfl = incl R A B
    rw [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Each mapping-space component of `evaluation` is a monomorphism in CGWH spaces. -/
theorem evaluation_map_mono (A B : ConeCat (category R) (restrictedRepresentable R Z values precomp)) :
    Mono ((evaluation R Z values precomp).map A B) := by
  constructor
  intro _ f g h
  apply cgHom_ext
  intro p
  cases A <;> cases B
  · exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
  · exact PEmpty.elim (cgUnderlyingMap f p)
  · exact Subtype.ext (congrArg (fun k ↦ cgUnderlyingMap k p) h)
  · exact Subtype.ext (congrArg (fun k ↦ cgUnderlyingMap k p) h)

/-- Vertex map `Δ[0] ⟶ topologicalNerve C` selecting the representing object `Z`. -/
abbrev evaluatedPoint : (Δ[0] : SSet.{u}) ⟶ topologicalNerve C :=
  SSet.const (topNerveVertex C Z)

/-- Vertex map `Δ[0] ⟶ topologicalNerve (ConeCat ...)` selecting the formal cone apex. -/
def conePoint : (Δ[0] : SSet.{u}) ⟶
    topologicalNerve (ConeCat (category R) (restrictedRepresentable R Z values precomp)) :=
  SSet.const (coneApex (category R) (restrictedRepresentable R Z values precomp))

/-- `evaluation` sends the formal cone apex to `evaluatedPoint Z`. -/
theorem evaluation_conePoint :
    conePoint R Z values precomp ≫ topologicalNerveMap (evaluation R Z values precomp) =
      evaluatedPoint Z := by
  rw [conePoint, SSet.const_comp]
  exact congrArg SSet.const (topNerveMap_vertex (evaluation R Z values precomp)
    (coneNone (category R) (restrictedRepresentable R Z values precomp)))

/-- The comparison from the total space of the restricted representable to the actual point slice. -/
def totalToSlice :
    (overOfPresheaf (category R) (restrictedRepresentable R Z values precomp)).left ⟶
      simplicialOvercategory (evaluatedPoint Z) :=
  pullback.fst _ _ ≫ HigherAlgebra.Quasicategory.overcategoryMap
    (evaluation_conePoint R Z values precomp)

private theorem overcategoryMap_projection {K A B : SSet.{u}} {p : K ⟶ A} {q : K ⟶ B}
    {f : A ⟶ B} (h : p ≫ f = q) :
    HigherAlgebra.Quasicategory.overcategoryMap h ≫ simplicialOvercategoryProjection q =
      simplicialOvercategoryProjection p ≫ f := by
  subst q
  rw [HigherAlgebra.Quasicategory.overcategoryMap_eq_postcomp,
    simplicialOvercategoryPostcomp_projection]

/-- Base projection compatibility for `totalToSlice` over `topologicalNerveMap (inclusion R)`. -/
theorem totalToSlice_projection :
    totalToSlice R Z values precomp ≫ simplicialOvercategoryProjection (evaluatedPoint Z) =
      (overOfPresheaf (category R) (restrictedRepresentable R Z values precomp)).hom ≫
        topologicalNerveMap (inclusion R) := by
  let F := restrictedRepresentable R Z values precomp
  let K := topologicalNerveMap (evaluation R Z values precomp)
  let j := topologicalNerveMap (coneIncl (category R) F)
  let π := simplicialOvercategoryProjection (conePoint R Z values precomp)
  have hBase : j ≫ K = topologicalNerveMap (inclusion R) := by
    change topologicalNerveFunctor.map (coneIncl (category R) F) ≫
      topologicalNerveFunctor.map (evaluation R Z values precomp) = _
    rw [← topologicalNerveFunctor.map_comp, evaluation_inclusion]
    rfl
  change (pullback.fst π j ≫ HigherAlgebra.Quasicategory.overcategoryMap
      (evaluation_conePoint R Z values precomp)) ≫ _ = _
  rw [Category.assoc, overcategoryMap_projection, ← Category.assoc, pullback.condition,
    Category.assoc, hBase]
  rfl

/-- Naturality of `evaluation` with respect to `restrictedRepresentableMap`. -/
theorem evaluation_natural {D : TopologicalCategory.{u, u}} (S : WideRestriction D)
    (Φ : C ⟶ D)
    (h : ∀ (A B : C) (f : (A ⟶[CG] B).obj),
      f ∈ R.arrows A B → cgUnderlyingMap (Φ.map A B) f ∈ S.arrows (Φ.obj A) (Φ.obj B))
    (w : ∀ B : D, Set (B ⟶[CG] Φ.obj Z).obj)
    (hw : ∀ (A B : D) (f : (A ⟶[CG] B).obj) (g : (B ⟶[CG] Φ.obj Z).obj),
      f ∈ S.arrows A B → g ∈ w B → cgUnderlyingMap (eComp CG A B (Φ.obj Z)) (f, g) ∈ w A)
    (H : ∀ (A : C) (f : (A ⟶[CG] Z).obj),
      f ∈ values A → cgUnderlyingMap (Φ.map A Z) f ∈ w (Φ.obj A)) :
    coneMap (restrictedRepresentableMap R Z values precomp S Φ h w hw H) ≫
        evaluation S (Φ.obj Z) w hw =
      evaluation R Z values precomp ≫ Φ := by
  refine EnrichedFunctor.ext _ (fun x ↦ ?_) (fun a b ↦ ?_)
  · cases x <;> rfl
  · cases a with
    | none =>
      cases b with
      | none =>
        change (𝟙 _ ≫ eId CG (Φ.obj Z)) ≫ eqToHom rfl = eId CG Z ≫ Φ.map Z Z
        rw [eqToHom_refl, Category.comp_id, Category.id_comp, Φ.map_id]
      | some b =>
        apply cgHom_ext
        intro x
        exact PEmpty.elim x
    | some a =>
      cases b with
      | none =>
        change (lift _ _ ≫ valInclusion (Φ.obj Z) w (Φ.obj a)) ≫ eqToHom rfl =
          valInclusion Z values a ≫ Φ.map a Z
        erw [eqToHom_refl, Category.comp_id, lift_incl]
      | some b =>
        change (lift _ _ ≫ incl S (Φ.obj a) (Φ.obj b)) ≫ eqToHom rfl =
          incl R a b ≫ Φ.map a b
        erw [eqToHom_refl, Category.comp_id, lift_incl]

private theorem coneMap_toOver_eq_overcategoryMap
    {C D : TopologicalCategory.{u, u}} {Φ : C ⟶ D}
    {F : TopPresheaf C} {G : TopPresheaf D} (τ : TopPresheafMap Φ F G) :
    overConeApexMap τ = HigherAlgebra.Quasicategory.overcategoryMap
      (show (SSet.const (coneApex C F) : (Δ[0] : SSet.{u}) ⟶ _) ≫
          topologicalNerveMap (coneMap τ) = (SSet.const (coneApex D G) : (Δ[0] : SSet.{u}) ⟶ _) from
        (SSet.const_comp _ _).trans
          (congrArg SSet.const (topNerveMap_vertex (coneMap τ) (coneNone C F)))) := by
  unfold overConeApexMap
  let f := topologicalNerveMap (coneMap τ)
  let r : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat C F) := SSet.const (coneApex C F)
  have haux : ∀ (r' : (Δ[0] : SSet.{u}) ⟶ topologicalNerve (ConeCat D G)) (h : r ≫ f = r'),
      simplicialOvercategoryPostcomp r f ≫ (eqToIso (congrArg simplicialOvercategory h)).hom =
        HigherAlgebra.Quasicategory.overcategoryMap h := by
    rintro _ rfl
    rw [eqToIso_refl, Iso.refl_hom, Category.comp_id,
      HigherAlgebra.Quasicategory.overcategoryMap_eq_postcomp]
  exact haux _ _

private theorem overcategoryMap_congr {K X Y : SSet.{u}} {p : K ⟶ X} {q : K ⟶ Y}
    {f g : X ⟶ Y} (e : f = g) {hf : p ≫ f = q} {hg : p ≫ g = q} :
    HigherAlgebra.Quasicategory.overcategoryMap hf = HigherAlgebra.Quasicategory.overcategoryMap hg := by
  subst g
  rfl

/-- The comparison with the ambient slices preserves the prescribed postcomposition map. -/
theorem totalToSlice_natural {D : TopologicalCategory.{u, u}} (S : WideRestriction D)
    (Φ : C ⟶ D)
    (h : ∀ (A B : C) (f : (A ⟶[CG] B).obj),
      f ∈ R.arrows A B → cgUnderlyingMap (Φ.map A B) f ∈ S.arrows (Φ.obj A) (Φ.obj B))
    (w : ∀ B : D, Set (B ⟶[CG] Φ.obj Z).obj)
    (hw : ∀ (A B : D) (f : (A ⟶[CG] B).obj) (g : (B ⟶[CG] Φ.obj Z).obj),
      f ∈ S.arrows A B → g ∈ w B → cgUnderlyingMap (eComp CG A B (Φ.obj Z)) (f, g) ∈ w A)
    (H : ∀ (A : C) (f : (A ⟶[CG] Z).obj),
      f ∈ values A → cgUnderlyingMap (Φ.map A Z) f ∈ w (Φ.obj A)) :
    overOfPresheafMap (restrictedRepresentableMap R Z values precomp S Φ h w hw H) ≫
        totalToSlice S (Φ.obj Z) w hw =
      totalToSlice R Z values precomp ≫
        HigherAlgebra.Quasicategory.overcategoryMap
          ((SSet.const_comp (topNerveVertex C Z) (topologicalNerveMap Φ)).trans
            (congrArg SSet.const (topNerveMap_vertex Φ Z))) := by
  let τ := restrictedRepresentableMap R Z values precomp S Φ h w hw H
  have hEval :
      topologicalNerveMap (coneMap τ) ≫ topologicalNerveMap (evaluation S (Φ.obj Z) w hw) =
        topologicalNerveMap (evaluation R Z values precomp) ≫ topologicalNerveMap Φ := by
    change topologicalNerveFunctor.map (coneMap τ) ≫
        topologicalNerveFunctor.map (evaluation S (Φ.obj Z) w hw) =
      topologicalNerveFunctor.map (evaluation R Z values precomp) ≫ topologicalNerveFunctor.map Φ
    rw [← topologicalNerveFunctor.map_comp, ← topologicalNerveFunctor.map_comp,
      evaluation_natural R Z values precomp S Φ h w hw H]
  unfold totalToSlice
  change overOfPresheafMap τ ≫ _ = _
  rw [← Category.assoc, overOfPresheafMap, pullback.lift_fst, Category.assoc, Category.assoc,
    coneMap_toOver_eq_overcategoryMap]
  apply congrArg (pullback.fst _ _ ≫ ·)
  exact (HigherAlgebra.Quasicategory.overcategoryMap_comp _ _).trans
    ((overcategoryMap_congr hEval).trans
      (HigherAlgebra.Quasicategory.overcategoryMap_comp _ _).symm)

end WideRestriction

end HigherAlgebra.Topology

end
end

universe u

namespace HigherAlgebra.Topology

noncomputable section
open WideRestriction
  (category inclusion map restrictedRepresentable restrictedRepresentableMap
    evaluation evaluation_inclusion evaluation_map_mono evaluation_conePoint
    totalToSlice totalToSlice_projection evaluation_natural totalToSlice_natural)

section SubspaceHomLifting

open CategoryTheory HigherAlgebra.Topology HigherToposTheory SSet

noncomputable section

variable {Y : SSet.{u}} {X : CompactlyGeneratedWeakHausdorff.{u}}

private def singularIncl (s : Set X.obj) : cgSingular.obj (cgSubspace X s) ⟶ cgSingular.obj X :=
  cgSingular.map (cgSubspaceInclusion X s)

private def liftSingularHom (s : Set X.obj) (f : Y ⟶ cgSingular.obj X)
    (h : Subcomplex.range f ≤ Subcomplex.range (singularIncl s)) :
    Y ⟶ cgSingular.obj (cgSubspace X s) :=
  let : Mono (singularIncl s) := mono_cgSingular_subspaceInclusion s
  Subcomplex.lift f h ≫ (asIso (Subcomplex.toRange (singularIncl s))).inv

private theorem liftSingularHom_fac (s : Set X.obj) (f : Y ⟶ cgSingular.obj X)
    (h : Subcomplex.range f ≤ Subcomplex.range (singularIncl s)) :
    liftSingularHom s f h ≫ singularIncl s = f := by
  let : Mono (singularIncl s) := mono_cgSingular_subspaceInclusion s
  let i := Subcomplex.toRange (singularIncl s)
  let u := (Subcomplex.range (singularIncl s)).ι
  have hi : i ≫ u = singularIncl s := Subcomplex.toRange_ι _
  let g := Subcomplex.lift f h
  change (g ≫ (asIso i).inv) ≫ singularIncl s = _
  calc
    _ = (g ≫ (asIso i).inv) ≫ (i ≫ u) := congrArg ((g ≫ (asIso i).inv) ≫ ·) hi.symm
    _ = f := by
      rw [Category.assoc]
      change g ≫ (asIso i).inv ≫ (asIso i).hom ≫ u = _
      rw [Iso.inv_hom_id_assoc]
      exact Subcomplex.lift_ι f h

end

end SubspaceHomLifting

section ForwardConeLifting

open CategoryTheory EnrichedCategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Topology
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial

noncomputable section

local notation "CG" => CompactlyGeneratedWeakHausdorff

private abbrev coneOrdinal (n : ℕ) := SimplicialThickening (ULift.{u} (Fin (n + 2)))
private abbrev coneTip (n : ℕ) : coneOrdinal.{u} n := ⟨⟨Fin.last (n + 1)⟩⟩

variable {C : TopologicalCategory.{u, u}} (R : WideRestriction C)
  (Z : C) (V : ∀ A : C, Set (A ⟶[CG] Z).obj)
  (pre : ∀ (A B : C) (f : (A ⟶[CG] B).obj) (g : (B ⟶[CG] Z).obj),
    f ∈ R.arrows A B → g ∈ V B → cgUnderlyingMap (eComp CG A B Z) (f, g) ∈ V A)

private abbrev restrictedCone := ConeCat (category R) (restrictedRepresentable R Z V pre)
private abbrev singEvaluation :=
  cgSingularEnrichmentFunctor.{u}.map (evaluation R Z V pre)

variable {n : ℕ} (σ : EnrichedFunctor SSet.{u} (coneOrdinal.{u} n) (cgSingularEnrichmentFunctor.obj C))
  (hTip : σ.obj (coneTip n) = (show cgSingularEnrichmentFunctor.obj C from Z))

private def assignedObject (a : coneOrdinal.{u} n) :
    cgSingularEnrichmentFunctor.obj (restrictedCone R Z V pre) :=
  if a.as = (coneTip n).as then coneNone (category R) (restrictedRepresentable R Z V pre)
  else coneSome (category R) (restrictedRepresentable R Z V pre) (show (category R).Obj from σ.obj a)

private theorem tip_eq {n : ℕ} {a : coneOrdinal.{u} n} (h : a.as = (coneTip n).as) :
    a = coneTip n := by
  cases a
  exact congrArg SimplicialThickening.mk h

include hTip in
private theorem assignedObject_eval (a : coneOrdinal.{u} n) :
    (singEvaluation R Z V pre).obj (assignedObject R Z V pre σ a) = σ.obj a := by
  unfold assignedObject
  by_cases ha : a.as = (coneTip n).as
  · erw [ite_eq_left ha]
    exact hTip.symm.trans (congrArg σ.obj (tip_eq ha)).symm
  · erw [ite_eq_right ha]
    rfl

private abbrev assignedHom (a b : coneOrdinal.{u} n) :=
  homMap (singEvaluation R Z V pre)
    (assignedObject_eval R Z V pre σ hTip a) (assignedObject_eval R Z V pre σ hTip b)

private theorem assignedHom_mono (a b : coneOrdinal.{u} n) :
    Mono (assignedHom R Z V pre σ hTip a b) := by
  let f := (evaluation R Z V pre).map (assignedObject R Z V pre σ a)
    (assignedObject R Z V pre σ b)
  let : Mono f := evaluation_map_mono R Z V pre _ _
  have hinj : Function.Injective (cgUnderlyingMap f) := by
    intro x y h
    let fx : 𝟙_ CG ⟶ _ := cgHom (ContinuousMap.const _ x)
    let fy : 𝟙_ CG ⟶ _ := cgHom (ContinuousMap.const _ y)
    have heq : fx ≫ f = fy ≫ f := cgHom_ext fun _ ↦ h
    exact congrArg (fun g ↦ cgUnderlyingMap g PUnit.unit) ((cancel_mono f).1 heq)
  let : Mono (cgSingular.map f) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro x y h
    apply HigherAlgebra.SimplicialCategory.singEval_ext
    intro t
    apply hinj
    exact (HigherAlgebra.SimplicialCategory.singEval_map f x t).symm.trans
      ((congrArg (fun z ↦ HigherAlgebra.SimplicialCategory.singEval z t) h).trans
        (HigherAlgebra.SimplicialCategory.singEval_map f y t))
  let He := congrArg₂
    (fun x y : cgSingularEnrichmentFunctor.obj C ↦ x ⟶[SSet.{u}] y)
    (assignedObject_eval R Z V pre σ hTip a) (assignedObject_eval R Z V pre σ hTip b)
  change Mono (cgSingular.map f ≫ eqToHom He)
  constructor
  intro _ x y h
  apply (cancel_mono (cgSingular.map f)).1
  apply (cancel_mono (eqToHom He)).1
  exact (Category.assoc x (cgSingular.map f) (eqToHom He)).trans
    (h.trans (Category.assoc y (cgSingular.map f) (eqToHom He)).symm)

private theorem exists_exactConeLift
    (hf : ∀ (a b : coneOrdinal.{u} n), a ≠ coneTip n →
      ∃ q : (a ⟶[SSet.{u}] b) ⟶
          (assignedObject R Z V pre σ a ⟶[SSet.{u}] assignedObject R Z V pre σ b),
        q ≫ assignedHom R Z V pre σ hTip a b = σ.map a b) :
    ∃ L : EnrichedFunctor SSet.{u} (coneOrdinal.{u} n)
        (cgSingularEnrichmentFunctor.obj (restrictedCone R Z V pre)),
      L.obj = assignedObject R Z V pre σ ∧
        L.comp SSet.{u} (singEvaluation R Z V pre) = σ := by
  have hAll (a b : coneOrdinal.{u} n) :
      ∃ q : (a ⟶[SSet.{u}] b) ⟶
          (assignedObject R Z V pre σ a ⟶[SSet.{u}] assignedObject R Z V pre σ b),
        q ≫ assignedHom R Z V pre σ hTip a b = σ.map a b := by
    by_cases ha : a = coneTip n
    · subst a
      by_cases hb : b = coneTip n
      · subst b
        let L := assignedObject R Z V pre σ (coneTip n)
        refine ⟨inv (eId SSet.{u} (coneTip n)) ≫ eId SSet.{u} L, ?_⟩
        apply (cancel_epi (eId SSet.{u} (coneTip n))).1
        rw [← Category.assoc, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp,
          homMap_id_transport, σ.map_id]
      · let i := simplicialThickening_isInitial_of_lt (coneTip n) b
          (lt_of_le_of_ne (show b.as ≤ (coneTip n).as from Fin.le_last b.as.down) (fun h ↦ hb (tip_eq h)))
        exact ⟨i.to _, i.hom_ext _ _⟩
    · exact hf a b ha
  choose maps hMaps using hAll
  let B := EnrichedCat.of SSet.{u} (coneOrdinal.{u} n)
  let L : B ⟶ cgSingularEnrichmentFunctor.obj (restrictedCone R Z V pre) :=
    liftEnrichedSimplex (singEvaluation R Z V pre) σ (assignedObject R Z V pre σ)
      (assignedObject_eval R Z V pre σ hTip) maps hMaps
      (assignedHom_mono R Z V pre σ hTip)
  exact ⟨L, rfl, liftEnrichedSimplex_fac _ _ _ _ _ _ _⟩

private theorem hasLift_transported
    {B D : SmallSimplicialCategory.{u}} (e : B ⟶ D) {x y x' y' : B}
    (hx : x = x') (hy : y = y') {a b : D} (ha : e.obj x = a) (hb : e.obj y = b)
    {S : SSet.{u}} (m : S ⟶ (x' ⟶[SSet.{u}] y')) (f : S ⟶ (a ⟶[SSet.{u}] b))
    (hm : m ≫ e.map x' y' = f ≫ eqToHom
      (show (a ⟶[SSet.{u}] b) = (e.obj x' ⟶[SSet.{u}] e.obj y') by rw [← ha, ← hb, hx, hy])) :
    ∃ q : S ⟶ (x ⟶[SSet.{u}] y), q ≫ homMap e ha hb = f := by
  subst x'
  subst y'
  subst a
  subst b
  refine ⟨m, ?_⟩
  change m ≫ e.map x y ≫ eqToHom rfl = f
  simpa only [eqToHom_refl, Category.comp_id] using hm

private theorem assignedObject_old (a : coneOrdinal.{u} n) (ha : a ≠ coneTip n) :
    assignedObject R Z V pre σ a =
      coneSome (category R) (restrictedRepresentable R Z V pre) (show (category R).Obj from σ.obj a) :=
  ite_eq_right fun h ↦ ha (tip_eq h)

private theorem assignedObject_tip :
    assignedObject R Z V pre σ (coneTip n) =
      coneNone (category R) (restrictedRepresentable R Z V pre) :=
  ite_eq_left rfl

private abbrev baseArrowInclusion (A B : C) :=
  cgSingular.map (cgSubspaceInclusion (A ⟶[CG] B) (R.arrows A B))

private abbrev coneArrowInclusion (A : C) :=
  cgSingular.map (cgSubspaceInclusion (A ⟶[CG] Z) (V A))

private theorem exists_exactConeLift_of_ranges
    (hBase : ∀ (a b : coneOrdinal.{u} n), a ≠ coneTip n → b ≠ coneTip n →
      Subcomplex.range (σ.map a b) ≤
        Subcomplex.range (baseArrowInclusion R (σ.obj a) (σ.obj b)))
    (hCone : ∀ (a : coneOrdinal.{u} n), a ≠ coneTip n →
      Subcomplex.range
          (σ.map a (coneTip n) ≫ eqToHom
            (congrArg (fun b : cgSingularEnrichmentFunctor.obj C ↦ σ.obj a ⟶[SSet.{u}] b) hTip)) ≤
        Subcomplex.range (coneArrowInclusion Z V (σ.obj a))) :
    ∃ L : EnrichedFunctor SSet.{u} (coneOrdinal.{u} n)
        (cgSingularEnrichmentFunctor.obj (restrictedCone R Z V pre)),
      L.obj = assignedObject R Z V pre σ ∧
        L.comp SSet.{u} (singEvaluation R Z V pre) = σ := by
  apply exists_exactConeLift R Z V pre σ hTip
  intro a b ha
  by_cases hb : b = coneTip n
  · subst b
    let f := σ.map a (coneTip n) ≫ eqToHom
      (congrArg (fun b : cgSingularEnrichmentFunctor.obj C ↦ σ.obj a ⟶[SSet.{u}] b) hTip)
    let m := liftSingularHom (V (σ.obj a)) f (hCone a ha)
    exact hasLift_transported (singEvaluation R Z V pre)
      (assignedObject_old R Z V pre σ a ha) (assignedObject_tip R Z V pre σ)
      (assignedObject_eval R Z V pre σ hTip a) (assignedObject_eval R Z V pre σ hTip (coneTip n))
      m (σ.map a (coneTip n)) (liftSingularHom_fac _ _ _)
  · let m := liftSingularHom (R.arrows (σ.obj a) (σ.obj b)) (σ.map a b) (hBase a b ha hb)
    apply hasLift_transported (singEvaluation R Z V pre)
      (assignedObject_old R Z V pre σ a ha) (assignedObject_old R Z V pre σ b hb)
      (assignedObject_eval R Z V pre σ hTip a) (assignedObject_eval R Z V pre σ hTip b)
      m (σ.map a b)
    exact (liftSingularHom_fac _ _ _).trans (Category.comp_id _).symm

end

end ForwardConeLifting

section TotalToSliceCharacterization

open CategoryTheory EnrichedCategory HigherAlgebra.Topology HigherAlgebra.Quasicategory
  HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.SimplicialCategory (simplexBasepoint singEval singEval_map)
open scoped Simplicial

noncomputable section

local notation "CG" => CompactlyGeneratedWeakHausdorff

private abbrev oldFaceIncl (n : ℕ) : thickenedSimplex.{u} n ⟶ ordinal.{u} n :=
  SimplicialThickening.functor (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom.uliftMap

private abbrev evaluatedApexPoint (C : TopologicalCategory.{u, u}) (Z : C) :
    (Δ[0] : SSet.{u}) ⟶ topologicalNerve C :=
  SSet.const (topNerveVertex C Z)

variable {C : TopologicalCategory.{u, u}} (R : WideRestriction C)
  (Z : C) (V : ∀ A : C, Set (A ⟶[CG] Z).obj)
  (pre : ∀ (A B : C) (f : (A ⟶[CG] B).obj) (g : (B ⟶[CG] Z).obj),
    f ∈ R.arrows A B → g ∈ V B → cgUnderlyingMap (eComp CG A B Z) (f, g) ∈ V A)

private abbrev restrictedPsh := restrictedRepresentable R Z V pre
private abbrev restrictedConeCat := ConeCat (category R) (restrictedPsh R Z V pre)
private abbrev restrictedConeIncl := coneIncl (category R) (restrictedPsh R Z V pre)
private abbrev restrictedConeApex := coneNone (category R) (restrictedPsh R Z V pre)
private abbrev restrictedTotal := (overOfPresheaf (category R) (restrictedPsh R Z V pre)).left

private theorem exists_totalLift_of_cone {n : ℕ}
    (s : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory (evaluatedApexPoint C Z))
    (L : ordinal.{u} n ⟶ Sing (restrictedConeCat R Z V pre))
    (hApex : L.obj (tip n) =
      (show Sing (restrictedConeCat R Z V pre) from restrictedConeApex R Z V pre))
    (hOld : ∀ a : thickenedSimplex.{u} n, ∃ A : Sing (category R),
      (cgSingularEnrichmentFunctor.map (restrictedConeIncl R Z V pre)).obj A =
        L.obj ((oldFaceIncl n).obj a))
    (hEval : L ≫ cgSingularEnrichmentFunctor.map (evaluation R Z V pre) = chart s) :
    ∃ p : (Δ[n] : SSet.{u}) ⟶ restrictedTotal R Z V pre, p ≫ totalToSlice R Z V pre = s := by
  obtain ⟨c, hc⟩ := exists_chart (restrictedConeApex R Z V pre) n L hApex
  have hOld' : ∀ a : thickenedSimplex.{u} n, ∃ A : Sing (category R),
      (cgSingularEnrichmentFunctor.map (restrictedConeIncl R Z V pre)).obj A =
        (oldFaceIncl n ≫ L).obj a := hOld
  obtain ⟨M, hM⟩ := liftConePrefix (category R) (restrictedPsh R Z V pre) (oldFaceIncl n ≫ L) hOld'
  let m : (Δ[n] : SSet.{u}) ⟶ topologicalNerve (category R) := SSet.yonedaEquiv.symm M
  have hf : c ≫ simplicialOvercategoryProjection _ =
      m ≫ topologicalNerveMap (restrictedConeIncl R Z V pre) := by
    apply SSet.yonedaEquiv.injective
    erw [chart_base, hc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hM.symm
  let p : (Δ[n] : SSet.{u}) ⟶ restrictedTotal R Z V pre := pullback.lift c m hf
  refine ⟨p, ?_⟩
  change p ≫ pullback.fst _ _ ≫ overcategoryMap (evaluation_conePoint R Z V pre) = s
  unfold p
  erw [← Category.assoc, pullback.lift_fst]
  apply chart_injective
  erw [chart_map, hc]
  exact hEval

theorem exists_totalLift_of_ranges {n : ℕ}
    (s : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory (evaluatedApexPoint C Z))
    (hBase : ∀ (a b : ordinal.{u} n), a ≠ tip n → b ≠ tip n →
      Subcomplex.range ((chart s).map a b) ≤ Subcomplex.range (cgSingular.map
        (cgSubspaceInclusion _ (R.arrows ((chart s).obj a) ((chart s).obj b)))))
    (hCone : ∀ (a : ordinal.{u} n), a ≠ tip n →
      Subcomplex.range ((chart s).map a (tip n) ≫ eqToHom
        (congrArg (fun b : Sing C ↦ (chart s).obj a ⟶[SSet.{u}] b) (chart_last Z n s))) ≤
      Subcomplex.range (cgSingular.map (cgSubspaceInclusion _ (V ((chart s).obj a))))) :
    ∃ p : (Δ[n] : SSet.{u}) ⟶ restrictedTotal R Z V pre, p ≫ totalToSlice R Z V pre = s := by
  obtain ⟨L, hL, hEval⟩ := exists_exactConeLift_of_ranges R Z V pre
    (chart s) (chart_last Z n s) hBase hCone
  apply exists_totalLift_of_cone R Z V pre s L _ _ hEval
  · exact (congrFun hL _).trans (assignedObject_tip R Z V pre (chart s))
  · intro a
    let b := (SimplicialThickening.functor
      (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom.uliftMap).obj a
    have h := assignedObject_old R Z V pre (chart s) b (prefix_ne_tip a)
    exact ⟨(chart s).obj b, ((congrFun hL b).trans h).symm⟩

private abbrev coneSliceProj := pullback.fst
    (simplicialOvercategoryProjection
      (SSet.const (coneApex (category R) (restrictedPsh R Z V pre)) :
        (Δ[0] : SSet.{u}) ⟶ topologicalNerve (restrictedConeCat R Z V pre)))
    (topologicalNerveMap (restrictedConeIncl R Z V pre))

private abbrev coneBaseProj := pullback.snd
    (simplicialOvercategoryProjection
      (SSet.const (coneApex (category R) (restrictedPsh R Z V pre)) :
        (Δ[0] : SSet.{u}) ⟶ topologicalNerve (restrictedConeCat R Z V pre)))
    (topologicalNerveMap (restrictedConeIncl R Z V pre))

variable {n : ℕ} (p : (Δ[n] : SSet.{u}) ⟶ restrictedTotal R Z V pre)

private abbrev totalChart := chart (Z := restrictedConeApex R Z V pre) (p ≫ coneSliceProj R Z V pre)

theorem totalChart_apex :
    (totalChart R Z V pre p).obj (tip n) =
      (show Sing (restrictedConeCat R Z V pre) from restrictedConeApex R Z V pre) :=
  chart_last (restrictedConeApex R Z V pre) n _

private theorem totalChart_oldFace :
    oldFaceIncl n ≫ totalChart R Z V pre p = SSet.yonedaEquiv (p ≫ coneBaseProj R Z V pre) ≫
      cgSingularEnrichmentFunctor.map (restrictedConeIncl R Z V pre) := by
  have hc : (p ≫ coneSliceProj R Z V pre) ≫ simplicialOvercategoryProjection _ =
      (p ≫ coneBaseProj R Z V pre) ≫ topologicalNerveMap (restrictedConeIncl R Z V pre) :=
    (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) pullback.condition).trans
      (Category.assoc _ _ _).symm)
  have h := congrArg (fun m : (Δ[n] : SSet.{u}) ⟶ topologicalNerve (restrictedConeCat R Z V pre) ↦
    SSet.yonedaEquiv m) hc
  erw [chart_base, SSet.yonedaEquiv_comp] at h
  exact h

theorem totalChart_old (a : ordinal.{u} n) (ha : a ≠ tip n) :
    ∃ A : category R,
      coneSome (category R) (restrictedPsh R Z V pre) A = (totalChart R Z V pre p).obj a := by
  obtain ⟨b, rfl⟩ := exists_prefixObj ha
  let M : thickenedSimplex.{u} n ⟶ Sing (category R) :=
    SSet.yonedaEquiv (p ≫ coneBaseProj R Z V pre)
  exact ⟨M.obj b, (congrArg
    (fun H : thickenedSimplex.{u} n ⟶ Sing (restrictedConeCat R Z V pre) ↦ H.obj b)
    (totalChart_oldFace R Z V pre p)).symm⟩

theorem totalChart_eval :
    totalChart R Z V pre p ≫ cgSingularEnrichmentFunctor.map (evaluation R Z V pre) =
      chart (p ≫ totalToSlice R Z V pre) := by
  have h := chart_map (evaluation_conePoint R Z V pre) (p ≫ coneSliceProj R Z V pre)
  exact h.symm.trans (congrArg (fun s ↦ chart (Z := Z) s) (Category.assoc _ _ _))

private theorem eval_singular_mono (a b : Sing (restrictedConeCat R Z V pre)) :
    Mono ((cgSingularEnrichmentFunctor.map (evaluation R Z V pre)).map a b) := by
  let f := (evaluation R Z V pre).map a b
  let : Mono f := evaluation_map_mono R Z V pre _ _
  have hinj : Function.Injective (cgUnderlyingMap f) := by
    intro x y h
    let fx : 𝟙_ CG ⟶ _ := cgHom (ContinuousMap.const _ x)
    let fy : 𝟙_ CG ⟶ _ := cgHom (ContinuousMap.const _ y)
    have heq : fx ≫ f = fy ≫ f := cgHom_ext fun _ ↦ h
    exact congrArg (fun g ↦ cgUnderlyingMap g PUnit.unit) ((cancel_mono f).1 heq)
  change Mono (cgSingular.map f)
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y h
  apply HigherAlgebra.SimplicialCategory.singEval_ext
  intro t
  apply hinj
  exact (HigherAlgebra.SimplicialCategory.singEval_map f x t).symm.trans
    ((congrArg (fun z ↦ HigherAlgebra.SimplicialCategory.singEval z t) h).trans
      (HigherAlgebra.SimplicialCategory.singEval_map f y t))

private theorem old_eval_obj_injective {a b : Sing (restrictedConeCat R Z V pre)}
    (ha : ∃ A : category R, coneSome (category R) (restrictedPsh R Z V pre) A = a)
    (hb : ∃ B : category R, coneSome (category R) (restrictedPsh R Z V pre) B = b)
    (h : (evaluation R Z V pre).obj a = (evaluation R Z V pre).obj b) : a = b := by
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨B, rfl⟩ := hb
  exact congrArg (coneSome (category R) (restrictedPsh R Z V pre)) h

private theorem totalToSlice_injective_hom
    {q : (Δ[n] : SSet.{u}) ⟶ restrictedTotal R Z V pre}
    (h : p ≫ totalToSlice R Z V pre = q ≫ totalToSlice R Z V pre) :
    p = q := by
  have hEval := (totalChart_eval R Z V pre p).trans
    ((congrArg (fun s ↦ chart (Z := Z) s) h).trans (totalChart_eval R Z V pre q).symm)
  have hObj : (totalChart R Z V pre p).obj = (totalChart R Z V pre q).obj := by
    funext a
    by_cases ha : a = tip n
    · subst a
      exact (totalChart_apex R Z V pre p).trans (totalChart_apex R Z V pre q).symm
    · apply old_eval_obj_injective R Z V pre (totalChart_old R Z V pre p a ha)
        (totalChart_old R Z V pre q a ha)
      exact congrArg (fun H : ordinal.{u} n ⟶ Sing C ↦ H.obj a) hEval
  have hL := enrichedComp_inj_of_obj_eq _ (eval_singular_mono R Z V pre) hObj hEval
  have hf : p ≫ coneSliceProj R Z V pre = q ≫ coneSliceProj R Z V pre := chart_injective hL
  apply pullback.hom_ext hf
  let M : thickenedSimplex.{u} n ⟶ Sing (category R) :=
    SSet.yonedaEquiv (p ≫ coneBaseProj R Z V pre)
  let N : thickenedSimplex.{u} n ⟶ Sing (category R) :=
    SSet.yonedaEquiv (q ≫ coneBaseProj R Z V pre)
  have hMN : M ≫ cgSingularEnrichmentFunctor.map (restrictedConeIncl R Z V pre) =
      N ≫ cgSingularEnrichmentFunctor.map (restrictedConeIncl R Z V pre) :=
    (totalChart_oldFace R Z V pre p).symm.trans
      ((congrArg (oldFaceIncl n ≫ ·) hL).trans (totalChart_oldFace R Z V pre q))
  have hMObj : M.obj = N.obj := by
    funext x
    exact Option.some.inj (congrArg
      (fun H : thickenedSimplex.{u} n ⟶ Sing (restrictedConeCat R Z V pre) ↦ H.obj x) hMN)
  apply SSet.yonedaEquiv.injective
  apply enrichedComp_inj_of_obj_eq _ _ hMObj hMN
  intro a b
  erw [singConeIncl_map_id]
  constructor
  intro _ x y hxy
  exact (Category.comp_id x).symm.trans (hxy.trans (Category.comp_id y))

theorem mono_totalToSlice : Mono (totalToSlice R Z V pre) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  rw [mono_iff_injective]
  intro x y h
  apply SSet.yonedaEquiv.symm.injective
  apply totalToSlice_injective_hom
  exact (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm h).trans
    (SSet.yonedaEquiv_symm_comp _ _).symm)

theorem evaluation_mem_base {p q : Sing (restrictedConeCat R Z V pre)}
    (hp : ∃ A : category R, coneSome (category R) (restrictedPsh R Z V pre) A = p)
    (hq : ∃ B : category R, coneSome (category R) (restrictedPsh R Z V pre) B = q)
    (x : (p ⟶[SSet.{u}] q) _⦋0⦌) :
    cgUnderlyingMap ((evaluation R Z V pre).map p q) (singEval x (simplexBasepoint ⦋0⦌)) ∈
      R.arrows ((evaluation R Z V pre).obj p) ((evaluation R Z V pre).obj q) := by
  obtain ⟨A, rfl⟩ := hp
  obtain ⟨B, rfl⟩ := hq
  exact (singEval x (simplexBasepoint ⦋0⦌)).property

theorem evaluation_mem_apex {p : Sing (restrictedConeCat R Z V pre)}
    (hp : ∃ A : category R, coneSome (category R) (restrictedPsh R Z V pre) A = p)
    (x : (p ⟶[SSet.{u}]
      (show Sing (restrictedConeCat R Z V pre) from restrictedConeApex R Z V pre)) _⦋0⦌) :
    cgUnderlyingMap ((evaluation R Z V pre).map p (restrictedConeApex R Z V pre))
      (singEval x (simplexBasepoint ⦋0⦌)) ∈ V ((evaluation R Z V pre).obj p) := by
  obtain ⟨A, rfl⟩ := hp
  exact (singEval x (simplexBasepoint ⦋0⦌)).property

end

end TotalToSliceCharacterization

end

end HigherAlgebra.Topology
