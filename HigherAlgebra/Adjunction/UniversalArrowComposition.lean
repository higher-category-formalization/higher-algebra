module

public import HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
public import LeanFormalizations.Quasicategories.CoherentMappingSpaceTransport
-- The proofs use the description of universal arrows by composition in the homotopy category
-- enriched over spaces. Its lemmas are private in the following three files.
import all HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
import HigherAlgebra.Quasicategories.MappingSpaceEquivalences
import HigherAlgebra.Quasicategory.GeometricHomotopyMappingSpaces

/-!
# Composition of universal arrows

Let `g : D ⟶ C` be a functor of quasicategories. We consider arrows `u : x ⟶ g y` that are universal
with respect to one object `z` of `D`: composition with `u` is an equivalence from the maps
`y ⟶ z` to the maps `x ⟶ g z`. If `u : x ⟶ g y` is such an arrow with respect to `g' z`, then an
arrow `v : y ⟶ g' w` is universal with respect to `z` if and only if the composite `x ⟶ g (g' w)` is
(`isUniversalArrowAt_comp_iff`). Universality does not change under equivalences.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory hiding rightMappingSpaceMap rightMappingSpace rightMappingSpace_kanComplex
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Adjunction

local notation "preHom" => eHomWhiskerRight SimplicialGeometricHomotopyCategory

variable {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]

/-- The arrow `u : x ⟶ g y` is universal with respect to the object `z`: composition with `u` is an
equivalence from the maps `y ⟶ z` to the maps `x ⟶ g z`. -/
@[expose] def IsUniversalArrowAt (g : D ⟶ C) {x : C _⦋0⦌} {y : D _⦋0⦌}
    (u : Edge x (g.app (op ⦋0⦌) y)) (z : D _⦋0⦌) : Prop :=
  letI : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  IsIso (toKanHomotopyCategory.map (UniversalMappingMap g x y z u))

/-- An arrow is universal if and only if it is universal with respect to all objects. -/
theorem isUniversalArrow_iff_forall_isUniversalArrowAt {g : D ⟶ C} {x : C _⦋0⦌} {y : D _⦋0⦌}
    {u : Edge x (g.app (op ⦋0⦌) y)} :
    IsUniversalArrow g x y u ↔ ∀ z, IsUniversalArrowAt g u z :=
  Iff.rfl

private theorem isUniversalArrowAt_iff {g : D ⟶ C} {x : C _⦋0⦌} {y : D _⦋0⦌}
    {u : Edge x (g.app (op ⦋0⦌) y)} {z : D _⦋0⦌} : IsUniversalArrowAt g u z ↔
      IsIso (homotopyHomMap g (x := y) (y := z) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge u)
          (SimplicialMap.homotopyEnrichmentVertex C (g.app (op ⦋0⦌) z))) :=
  isIso_universalMappingMap_iff_geometric g x y z u

/-- Let `u : x ⟶ g y` be universal with respect to `g' z`. An arrow `v : y ⟶ g' w` is universal with
respect to `z` if and only if the composite `t` of `u` and `g v` is. -/
theorem isUniversalArrowAt_comp_iff {g : D ⟶ C} {g' : E ⟶ D} {x : C _⦋0⦌} {y : D _⦋0⦌}
    {w z : E _⦋0⦌} {u : Edge x (g.app (op ⦋0⦌) y)} {v : Edge y (g'.app (op ⦋0⦌) w)}
    {t : Edge x ((g' ≫ g).app (op ⦋0⦌) w)}
    (hu : IsUniversalArrowAt g u (g'.app (op ⦋0⦌) z)) (τ : Edge.CompStruct u (v.map g) t) :
    IsUniversalArrowAt (g' ≫ g) t z ↔ IsUniversalArrowAt g' v z := by
  rw [isUniversalArrowAt_iff] at hu ⊢
  rw [isUniversalArrowAt_iff]
  have hm := homotopyHomMap_comp g' g (g' ≫ g) rfl (x := w) (y := z) rfl rfl rfl rfl rfl rfl
  have hp := Quasicategory.homotopyHomPrecompose_map g v (g'.app (op ⦋0⦌) z)
  have hc := Quasicategory.homotopyHomPrecompose_comp τ (g.app (op ⦋0⦌) (g'.app (op ⦋0⦌) z))
  have h : homotopyHomMap (g' ≫ g) (x := w) (y := z) rfl rfl ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge t)
        (SimplicialMap.homotopyEnrichmentVertex C ((g' ≫ g).app (op ⦋0⦌) z)) =
      (homotopyHomMap g' (x := w) (y := z) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge v)
          (SimplicialMap.homotopyEnrichmentVertex D (g'.app (op ⦋0⦌) z))) ≫
      homotopyHomMap g (x := y) (y := g'.app (op ⦋0⦌) z) rfl rfl ≫
        homotopyHomPrecompose (homotopyEnrichmentEdge u)
          (SimplicialMap.homotopyEnrichmentVertex C (g.app (op ⦋0⦌) (g'.app (op ⦋0⦌) z))) := by
    rw [Category.assoc, reassoc_of% hp]
    refine (congrArg₂ (· ≫ ·) hm.symm hc.symm).trans ?_
    simp only [Category.assoc]
  rw [h]
  exact isIso_comp_right_iff _ _

/-- An equivalence `u : x ⟶ g y` is universal with respect to `z` if and only if `g` is an
equivalence from the maps `y ⟶ z` to the maps `g y ⟶ g z`. -/
theorem isUniversalArrowAt_iff_of_isIso {g : D ⟶ C} {x : C _⦋0⦌} {y z : D _⦋0⦌}
    {u : Edge x (g.app (op ⦋0⦌) y)} (hu : IsIso (homMk u)) :
    IsUniversalArrowAt g u z ↔ HasSimplicialHomotopyInverse (rightMappingSpaceMap g y z) := by
  have := rightMappingSpace_kanComplex y z
  have := rightMappingSpace_kanComplex (g.app (op ⦋0⦌) y) (g.app (op ⦋0⦌) z)
  have := (isIso_eEdge_iff u).2 hu
  have := isIso_preHom (eEdge u) (eVertex C (g.app (op ⦋0⦌) z))
  rw [isUniversalArrowAt_iff, ← Quasicategory.isIso_toSimplicialGeometricHomotopyCategory_map_iff,
    ← isIso_comp_right_iff _ (rightMappingSpaceHomotopyIso _ _).hom,
    rightMappingSpaceHomotopyIso_naturality]
  refine Iff.trans ?_ (isIso_comp_left_iff (rightMappingSpaceHomotopyIso y z).hom _).symm
  exact isIso_comp_right_iff _ (preHom (eEdge u) (eVertex C (g.app (op ⦋0⦌) z)))

/-- A variant of `isUniversalArrowAt_comp_iff` for a functor `k` that is equal to `g' ≫ g`. -/
theorem isUniversalArrowAt_iff_of_compStruct {g : D ⟶ C} {g' : E ⟶ D} {k : E ⟶ C}
    (hk : g' ≫ g = k) {x : C _⦋0⦌} {y : D _⦋0⦌}
    {w z : E _⦋0⦌} {u : Edge x (g.app (op ⦋0⦌) y)} {v : Edge y (g'.app (op ⦋0⦌) w)}
    {t : Edge x (k.app (op ⦋0⦌) w)} {t' : Edge x (g.app (op ⦋0⦌) (g'.app (op ⦋0⦌) w))}
    (ht : t.edge = t'.edge)
    (hu : IsUniversalArrowAt g u (g'.app (op ⦋0⦌) z)) (τ : Edge.CompStruct u (v.map g) t') :
    IsUniversalArrowAt k t z ↔ IsUniversalArrowAt g' v z := by
  subst hk
  obtain rfl : t = t' := Edge.ext ht
  exact isUniversalArrowAt_comp_iff hu τ

private theorem hasSimplicialHomotopyInverse_id (y z : D _⦋0⦌) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap (𝟙 D) y z) :=
  Quasicategories.hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isIso _ _ _

/-- Universality passes to a functor that is fully faithful on the mapping space in question. -/
theorem IsUniversalArrowAt.comp_fullyFaithful {g : D ⟶ C} {g' : E ⟶ D} {k : E ⟶ C}
    (hk : g' ≫ g = k) {x : C _⦋0⦌} {w z : E _⦋0⦌} {u : Edge x (g.app (op ⦋0⦌) (g'.app (op ⦋0⦌) w))}
    {t : Edge x (k.app (op ⦋0⦌) w)} (ht : t.edge = u.edge)
    (hg' : HasSimplicialHomotopyInverse (rightMappingSpaceMap g' w z))
    (hu : IsUniversalArrowAt g u (g'.app (op ⦋0⦌) z)) : IsUniversalArrowAt k t z := by
  have hi : IsIso (homMk (Edge.id (g'.app (op ⦋0⦌) w))) := by
    rw [HomotopyCategory.homMk_id]
    infer_instance
  have τ : Edge.CompStruct u ((Edge.id (g'.app (op ⦋0⦌) w)).map g) u := by
    rw [Edge.map_id]
    exact Edge.CompStruct.compId u
  exact (isUniversalArrowAt_iff_of_compStruct hk ht hu τ).2
    ((isUniversalArrowAt_iff_of_isIso hi).2 hg')

/-- Universality does not change under equivalences of the target. -/
theorem IsUniversalArrowAt.of_target {g : D ⟶ C} {x : C _⦋0⦌} {y y' z : D _⦋0⦌}
    {u : Edge x (g.app (op ⦋0⦌) y)} {v : Edge y y'} {t : Edge x (g.app (op ⦋0⦌) y')}
    (τ : Edge.CompStruct u (v.map g) t) (hv : IsIso (homMk v))
    (hu : IsUniversalArrowAt g u z) : IsUniversalArrowAt g t z :=
  (isUniversalArrowAt_iff_of_compStruct (g' := 𝟙 D) (Category.id_comp g) (v := v) (w := y')
    rfl hu τ).2 ((isUniversalArrowAt_iff_of_isIso (g := 𝟙 D) hv).2
      (hasSimplicialHomotopyInverse_id _ _))

/-- Universality does not change under equivalences of the source. -/
theorem isUniversalArrowAt_iff_of_source {g : D ⟶ C} {x x' : C _⦋0⦌} {y z : D _⦋0⦌}
    {u : Edge x (g.app (op ⦋0⦌) y)} {e : Edge x' x} {t : Edge x' (g.app (op ⦋0⦌) y)}
    (τ : Edge.CompStruct e u t) (he : IsIso (homMk e)) :
    IsUniversalArrowAt g t z ↔ IsUniversalArrowAt g u z :=
  isUniversalArrowAt_iff_of_compStruct (g := 𝟙 C) (Category.comp_id g) (u := e) (v := u) rfl
    ((isUniversalArrowAt_iff_of_isIso (g := 𝟙 C) he).2 (hasSimplicialHomotopyInverse_id _ _)) τ

end HigherAlgebra.Adjunction
