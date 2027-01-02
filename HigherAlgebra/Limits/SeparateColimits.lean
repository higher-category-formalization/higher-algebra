module

public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
public import HigherToposTheory.Chapter5.FreeCocompletionExistence
public import HigherToposTheory.Chapter5.ProductAdjunctions
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter7.CoproductHomotopyDimension
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Functors on a product and the variables on which they depend

Let `e : ∏ᶜ Y ⟶ A` be a functor from a product of quasicategories. We consider the
functors `h : A ⟶ Z` such that `e ≫ h` preserves `𝒦`-indexed colimits in each variable of a set `I`
and is constant in the other variables (`PreservesColimitsInVariables`). We say that `h` depends on
`I`. Such functors can be paired by a functor that preserves colimits separately in two variables if
the two sets of variables are disjoint
(`PreservesColimitsInVariables.lift_comp`).

Let `T : A ⟶ B` be a functor and let `e' : ∏ᶜ Y' ⟶ B` be an equivalence. If the coordinates of `T`
depend on disjoint sets of variables that cover all variables, then composition with `T` preserves
the functors that preserve colimits separately in each variable
(`carriesToColimits_of_preservesColimitsInVariables`).
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.IndAmbient
open HigherToposTheory.ColimitPreservingBifunctors
  (PreservesColimitsSeparatelyIndexedBy sliceLeft sliceRight)
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff uliftJoinStdIso)
open scoped Simplicial

universe u

namespace HigherAlgebra.Limits

variable {𝒦 : ObjectProperty SSet.{u}} {J : Type u} {Y : J → SSet.{u}} {A Z Z' : SSet.{u}}

/-! ### Dependence on a set of variables -/

/-- The functor `e ≫ h` preserves `𝒦`-indexed colimits in each variable of `I`, and it is constant
in each other variable. -/
def PreservesColimitsInVariables (𝒦 : ObjectProperty SSet.{u}) (e : ∏ᶜ Y ⟶ A) (I : Set J)
    (h : A ⟶ Z) : Prop :=
  ∀ (s : J) (x : ∀ j, (Y j) _⦋0⦌),
    (s ∈ I → PreservesColimitsIndexedBy 𝒦 (factorInclusion x s ≫ e ≫ h)) ∧
    (s ∉ I → ∃ z : Z _⦋0⦌, AreHomotopic (factorInclusion x s ≫ e ≫ h) (SSet.const z))

/-- The functor `e ≫ h` is the projection to the factor `s`, up to an equivalence. -/
def IsCoordinate (e : ∏ᶜ Y ⟶ A) (s : J) (h : A ⟶ Z) : Prop :=
  ∃ w : Y s ⟶ Z, categoricalEquivalences w ∧ AreHomotopic (e ≫ h) (Pi.π Y s ≫ w)

variable {e : ∏ᶜ Y ⟶ A} {I I' : Set J} {h h' : A ⟶ Z}

/-- Dependence on a set of variables is invariant under homotopy. -/
theorem PreservesColimitsInVariables.of_areHomotopic [Z.Quasicategory]
    (hh : PreservesColimitsInVariables 𝒦 e I h) (H : AreHomotopic h h') :
    PreservesColimitsInVariables 𝒦 e I h' := fun s x ↦ by
  have H' := (H.comp_left e).comp_left (factorInclusion x s)
  exact ⟨fun hs ↦ ((hh s x).1 hs).of_areHomotopic H',
    fun hs ↦ ((hh s x).2 hs).imp fun _ hz ↦ H'.symm.trans hz⟩

/-- Composition with a functor that preserves colimits keeps the dependence on the variables. -/
theorem PreservesColimitsInVariables.comp_right (hh : PreservesColimitsInVariables 𝒦 e I h)
    {g : Z ⟶ Z'} (hg : PreservesColimitsIndexedBy 𝒦 g) :
    PreservesColimitsInVariables 𝒦 e I (h ≫ g) := fun s x ↦
  ⟨fun hs ↦ by simpa only [Category.assoc] using ((hh s x).1 hs).comp hg, fun hs ↦ by
    obtain ⟨z, hz⟩ := (hh s x).2 hs
    exact ⟨_, by simpa only [Category.assoc, SSet.const_comp] using hz.comp_right g⟩⟩

/-- A constant functor depends on no variable. -/
theorem PreservesColimitsInVariables.of_const {z : Z _⦋0⦌} (H : AreHomotopic h (SSet.const z)) :
    PreservesColimitsInVariables 𝒦 e ∅ h := fun s x ↦ ⟨fun hs ↦ hs.elim, fun _ ↦
  ⟨z, by simpa only [Category.assoc, SSet.comp_const] using H.comp_left (factorInclusion x s ≫ e)⟩⟩

/-- The coordinate at `s` depends only on the variable `s`. -/
theorem IsCoordinate.preservesColimitsInVariables [∀ j, (Y j).Quasicategory]
    [Z.Quasicategory] {s : J} (hh : IsCoordinate e s h) : PreservesColimitsInVariables 𝒦 e {s} h :=
  fun t x ↦ by
  obtain ⟨w, hw, H⟩ := hh
  have H := H.comp_left (factorInclusion x t)
  refine ⟨?_, fun ht ↦ ?_⟩
  · rintro rfl
    rw [factorInclusion_π_self_assoc] at H
    exact (PreservesColimitsIndexedBy.of_categoricalEquivalences 𝒦 hw).of_areHomotopic H.symm
  · rw [← Category.assoc _ _ w, factorInclusion_π_of_ne x ht, SSet.const_comp] at H
    exact ⟨_, H⟩

/-- A pair of functors that depend on disjoint sets of variables, composed with a functor that
preserves colimits separately in both variables, depends on the union. -/
theorem PreservesColimitsInVariables.lift_comp {B B' : SSet.{u}} [B.Quasicategory]
    [B'.Quasicategory] [Z.Quasicategory] {f : A ⟶ B} {f' : A ⟶ B'}
    (hf : PreservesColimitsInVariables 𝒦 e I f)
    (hf' : PreservesColimitsInVariables 𝒦 e I' f') (hI : Disjoint I I') {m : B ⊗ B' ⟶ Z}
    (hm : PreservesColimitsSeparatelyIndexedBy 𝒦 m) :
    PreservesColimitsInVariables 𝒦 e (I ∪ I') (lift f f' ≫ m) := fun s x ↦ by
  let i := factorInclusion x s ≫ e
  have key {g : Y s ⟶ B} {g' : Y s ⟶ B'} (H : AreHomotopic (i ≫ f) g)
      (H' : AreHomotopic (i ≫ f') g') :
      AreHomotopic (factorInclusion x s ≫ e ≫ lift f f' ≫ m) (lift g g' ≫ m) := by
    simpa only [i, comp_lift_assoc, Category.assoc] using (H.lift H').comp_right m
  have left {g : Y s ⟶ B} (b : B' _⦋0⦌) : lift g (SSet.const b) ≫ m = g ≫ sliceLeft m b := by
    rw [sliceLeft, comp_lift_assoc, Category.comp_id, SSet.comp_const]
  have right {g : Y s ⟶ B'} (b : B _⦋0⦌) : lift (SSet.const b) g ≫ m = g ≫ sliceRight m b := by
    rw [sliceRight, comp_lift_assoc, Category.comp_id, SSet.comp_const]
  have assoc {V : SSet.{u}} (g : A ⟶ V) : factorInclusion x s ≫ e ≫ g = i ≫ g :=
    (Category.assoc _ _ _).symm
  have hs₁ := hf s x
  have hs₂ := hf' s x
  rw [assoc] at hs₁ hs₂
  refine ⟨?_, fun hs ↦ ?_⟩
  · rintro (hs | hs)
    · obtain ⟨b, hb⟩ := hs₂.2 (Set.disjoint_left.1 hI hs)
      refine ((hs₁.1 hs).comp (hm.1 b)).of_areHomotopic ?_
      rw [← left]
      exact (key (.refl _) hb).symm
    · obtain ⟨b, hb⟩ := hs₁.2 (Set.disjoint_right.1 hI hs)
      refine ((hs₂.1 hs).comp (hm.2 b)).of_areHomotopic ?_
      rw [← right]
      exact (key hb (.refl _)).symm
  · obtain ⟨b, hb⟩ := hs₁.2 fun h ↦ hs (.inl h)
    obtain ⟨b', hb'⟩ := hs₂.2 fun h ↦ hs (.inr h)
    refine ⟨(sliceLeft m b').app _ b, ?_⟩
    rw [← SSet.const_comp, ← left]
    exact key hb hb'

/-! ### Diagrams in one variable -/

/-- The collection of the `K i`-indexed colimit diagrams in one variable of the product, composed
with `e`. For a finite product with arbitrary relations on the factors, see
`finProductDiagramCollection`. -/
noncomputable def separateColimitDiagrams {ι : Type u} (K : ι → SSet.{u}) (e : ∏ᶜ Y ⟶ A) :
    DiagramCollection A :=
  ⋃ a : (i : ι) × (s : J) × (∀ j, (Y j) _⦋0⦌) ×
      { c : simplicialRightCone (K i) ⟶ Y s // IsColimitDiagram c },
    {⟨K a.1, a.2.2.2.1 ≫ factorInclusion a.2.2.1 a.2.1 ≫ e⟩}

instance {ι : Type u} (K : ι → SSet.{u}) (e : ∏ᶜ Y ⟶ A) :
    Small.{u} (separateColimitDiagrams K e) := small_iUnion _

/-- The shapes of the diagrams in one variable are the simplicial sets `K i`. -/
theorem exists_eq_of_mem_separateColimitDiagrams {ι : Type u} {K : ι → SSet.{u}} {e : ∏ᶜ Y ⟶ A}
    {d : Σ S : SSet.{u}, simplicialRightCone S ⟶ A} (hd : d ∈ separateColimitDiagrams K e) :
    ∃ i, d.1 = K i := by
  obtain ⟨a, rfl⟩ := Set.mem_iUnion.1 hd
  exact ⟨a.1, rfl⟩

/-- A functor carries `separateColimitDiagrams K e` to colimit diagrams if and only if its composite
with `e` preserves colimits separately in each variable. -/
theorem carriesToColimits_separateColimitDiagrams_iff {ι : Type u} {K : ι → SSet.{u}}
    {e : ∏ᶜ Y ⟶ A} {F : A ⟶ Z} : CarriesToColimits (separateColimitDiagrams K e) F ↔
      ∀ (s : J) (x : ∀ j, (Y j) _⦋0⦌),
        PreservesColimitsIndexedBy (fun S ↦ ∃ i, S = K i) (factorInclusion x s ≫ e ≫ F) := by
  have assoc {i : ι} {s : J} (x) (c : simplicialRightCone (K i) ⟶ Y s) :
      (c ≫ factorInclusion x s ≫ e) ≫ F = c ≫ factorInclusion x s ≫ e ≫ F := by
    simp only [Category.assoc]
  constructor
  · rintro H s x _ ⟨i, rfl⟩ c hc
    have h := H (c ≫ factorInclusion x s ≫ e) (Set.mem_iUnion.2 ⟨⟨i, s, x, c, hc⟩, rfl⟩)
    exact (congrArg IsColimitDiagram (assoc x c)).mp h
  · intro H S p hp
    obtain ⟨⟨i, s, x, c, hc⟩, hp⟩ := Set.mem_iUnion.1 hp
    obtain ⟨rfl, hp⟩ := Sigma.mk.inj (Set.mem_singleton_iff.1 hp)
    obtain rfl := eq_of_heq hp
    exact (congrArg IsColimitDiagram (assoc x c)).mpr (H s x ⟨i, rfl⟩ c hc)

/-! ### Stability -/

private theorem liftCone_comp {K B B' : SSet.{u}} (c : simplicialRightCone K ⟶ B) (f : B ⟶ B') :
    liftCone.{u, u + 1} c ≫ (SSet.uliftFunctor.{u + 1, u}).map f =
      liftCone.{u, u + 1} (c ≫ f) := by
  change ((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ _) ≫ _ =
    (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ _
  rw [Category.assoc]
  exact congrArg (_ ≫ ·) ((SSet.uliftFunctor.{u + 1, u}).map_comp c f).symm

/-- Let `e' : ∏ᶜ Y' ⟶ B` be an equivalence. Suppose that the coordinates of the functor `T : A ⟶ B`
depend on sets of variables `D t`, and that every variable belongs to exactly one of these sets.
Then composition with `T` preserves the functors that carry the diagrams in one variable to colimit
diagrams. -/
theorem carriesToColimits_of_preservesColimitsInVariables {ι : Type u} {K : ι → SSet.{u}}
    {J' : Type u} {Y' : J' → SSet.{u}} [∀ j, (Y' j).Quasicategory] {B : SSet.{u}}
    [B.Quasicategory] {e' : ∏ᶜ Y' ⟶ B} (he' : categoricalEquivalences e') {T : A ⟶ B}
    (D : J' → Set J)
    (hT : ∀ t, ∃ (V : SSet.{u}) (_ : V.Quasicategory) (v : B ⟶ V), IsCoordinate e' t v ∧
      PreservesColimitsInVariables (fun S ↦ ∃ i, S = K i) e (D t) (T ≫ v))
    (hD : ∀ s, ∃ t, s ∈ D t ∧ ∀ t', t' ≠ t → s ∉ D t') {E : SSet.{u + 1}} [E.Quasicategory]
    {F : (SSet.uliftFunctor.{u + 1, u}).obj B ⟶ E}
    (hF : CarriesToColimits (universeLiftDiagrams.{u, u + 1} (separateColimitDiagrams K e')) F) :
    CarriesToColimits (universeLiftDiagrams.{u, u + 1} (separateColimitDiagrams K e))
      ((SSet.uliftFunctor.{u + 1, u}).map T ≫ F) := by
  have : (∏ᶜ Y').Quasicategory := quasicategory_pi_of_factors fun _ ↦ inferInstance
  have : ((SSet.uliftFunctor.{u + 1, u}).obj B).Quasicategory :=
    (quasicategory_ulift_iff B).2 inferInstance
  obtain ⟨r, -, hr⟩ := PresheafToposCotensors.exists_homotopyInverse he'
  have hT' (t) : PreservesColimitsInVariables (fun S ↦ ∃ i, S = K i) e (D t)
      (T ≫ r ≫ Pi.π Y' t) := by
    obtain ⟨V, _, v, ⟨w, hw, H⟩, hv⟩ := hT t
    obtain ⟨w', h, h'⟩ := (categoricalEquivalences_iff_exists_inverse w).1 hw
    have hw' := (categoricalEquivalences_iff_exists_inverse w').2 ⟨w, h', h⟩
    have hww' := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h
    refine (hv.comp_right
      (.of_categoricalEquivalences _ hw')).of_areHomotopic ?_
    have h₁ := ((hr.symm.comp_left T).comp_right v).comp_right w'
    have h₂ := ((H.comp_left r).comp_left T).comp_right w'
    have h₃ := hww'.comp_left (T ≫ r ≫ Pi.π Y' t)
    simp only [Category.assoc, Category.comp_id] at h₁ h₂ h₃ ⊢
    exact h₁.trans (h₂.trans h₃)
  rintro S p ⟨⟨S₀, p₀⟩, hp₀, hp⟩
  obtain ⟨⟨i, s, x, c, hc⟩, hp₀⟩ := Set.mem_iUnion.1 hp₀
  cases hp₀
  cases hp
  obtain ⟨t, ht, ht'⟩ := hD s
  choose y hy using fun t' ↦ show ∃ y : (Y' t') _⦋0⦌, t' ≠ t → AreHomotopic
      (factorInclusion x s ≫ e ≫ T ≫ r ≫ Pi.π Y' t') (SSet.const y) by
    by_cases h : t' = t
    · exact ⟨(factorInclusion x s ≫ e ≫ T ≫ r ≫ Pi.π Y' t').app _ (x s), fun h' ↦ (h' h).elim⟩
    · exact ((hT' t' s x).2 (ht' t' h)).imp fun _ h _ ↦ h
  let g : Y s ⟶ Y' t := factorInclusion x s ≫ e ≫ T ≫ r ≫ Pi.π Y' t
  have hg : AreHomotopic (factorInclusion x s ≫ e ≫ T ≫ r) (g ≫ factorInclusion y t) := by
    refine (areHomotopic_pi_iff fun _ ↦ inferInstance).2 fun t' ↦ ?_
    by_cases h : t' = t
    · subst h
      simpa only [Category.assoc, factorInclusion_π_self, Category.comp_id] using .refl _
    · simpa only [Category.assoc, factorInclusion_π_of_ne y (Ne.symm h), SSet.comp_const] using
        hy t' h
  have H : AreHomotopic ((c ≫ factorInclusion x s ≫ e) ≫ T)
      ((c ≫ g) ≫ factorInclusion y t ≫ e') := by
    have h₁ := hr.symm.comp_left (c ≫ factorInclusion x s ≫ e ≫ T)
    have h₂ := (hg.comp_left c).comp_right e'
    simp only [Category.assoc, Category.comp_id] at h₁ h₂ ⊢
    exact h₁.trans h₂
  have H' := (H.uliftFunctor_map.comp_left
    (uliftJoinStdIso.{u, u + 1} (K i) ⦋0⦌).inv).comp_right F
  refine (congrArg IsColimitDiagram ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ F) (liftCone_comp _ _)))).mpr ((isColimitDiagram_iff_of_areHomotopic H').2 ?_)
  exact hF _ ⟨_, Set.mem_iUnion.2 ⟨⟨i, t, y, c ≫ g, (hT' t s x).1 ht ⟨i, rfl⟩ c hc⟩, rfl⟩, rfl⟩

end HigherAlgebra.Limits
