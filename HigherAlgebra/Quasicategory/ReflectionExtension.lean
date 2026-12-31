module

public import HigherAlgebra.Quasicategory.DiscreteCommaLimits
public import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherAlgebra.Limits.ProductCones
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherAlgebra.Quasicategory.MapsOverHomotopy
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction

/-!
# Extension of functors along reflections

Let `B` be a quasicategory with a class `T` of objects such that every object of `B` has a
reflection in `T`. Then a functor on the full subcategory of these objects extends to a functor on
`B` that sends the reflections to equivalences, and the extension is unique up to a contractible
choice. We state this for families of functors with parameters in a simplicial set.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (IsCocartesianEdge IsEquivalenceEdge fullSubcategory simplicialLeftConePoint)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram OutsideVertex)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

private theorem quasicategory_terminal : (⊤_ SSet.{u}).Quasicategory := by
  rw [SSet.quasicategory_iff_categoricalFibrations_terminal_from,
    Subsingleton.elim (terminal.from (⊤_ SSet.{u})) (𝟙 _)]
  exact MorphismProperty.rlp_of_isIso _ _

private theorem eq_vertex_terminal (x y : (⊤_ SSet.{u}) _⦋0⦌) : x = y :=
  SSet.yonedaEquiv.symm.injective (Subsingleton.elim _ _)

variable {B D A K L : SSet.{u}} [B.Quasicategory] [D.Quasicategory]
  {T : ObjectProperty B.HomotopyCategory}

/-- An edge is coCartesian for the map to the point if and only if it is an equivalence. -/
theorem isCocartesianEdge_terminal_iff (e : (Δ[1] : SSet.{u}) ⟶ D) :
    IsCocartesianEdge (terminal.from D) e ↔ IsEquivalenceEdge e := by
  have := quasicategory_terminal.{u}
  let f : Edge _ _ := Edge.mk' (SSet.yonedaEquiv e)
  have hf : SSet.yonedaEquiv.symm f.edge = e := Equiv.symm_apply_apply _ _
  rw [← hf]
  constructor
  · intro h
    refine (isEquivalenceEdge_edge_iff f).2 ((HigherToposTheory.isIso_homMk_iff_nonempty_invStruct
      f).2 (nonempty_invStruct_of_isCocartesianEdge (p := terminal.from D) f h ?_))
    have (x y : (⊤_ SSet.{u}) _⦋0⦌) (g : Edge x y) : Nonempty g.InvStruct := by
      obtain rfl := eq_vertex_terminal x y
      obtain rfl : g = Edge.id x := Edge.ext
        (SSet.yonedaEquiv.symm.injective (Subsingleton.elim _ _))
      exact ⟨Edge.InvStruct.invStructId x⟩
    exact this _ _ _
  · intro h
    have := (isEquivalenceEdge_edge_iff f).1 h
    exact isCocartesianEdge_of_isIso_homMk _ f

omit [B.Quasicategory] in
private theorem computesRightKanExtensions_of_reflections
    {e : OutsideVertex T → ((Δ[1] : SSet.{u}) ⟶ B)}
    (he : ∀ x, IsLeftAnodyneFamily T x.val fun _ : PUnit.{u + 1} ↦ e x) :
    ComputesRightKanExtensions T (terminal.from D) (terminal.from B) (terminal.from D)
      (I := fun _ ↦ PUnit.{u + 1}) fun x _ ↦ e x where
  isLeftAnodyneFamily := he
  isRelativeLimitDiagram x c hx hc hq := by
    rw [HigherToposTheory.isRelativeLimitDiagram_terminal_iff]
    obtain ⟨y, z, f, hf, hc', -⟩ := exists_edges_discreteCone c
    refine (isProductDiagram_iff_exhibitsProduct hf hc').2 (ExhibitsProduct.unique_iff.2 ?_)
    have h := (isCocartesianEdge_terminal_iff _).1 (hq PUnit.unit)
    rw [hc'] at h
    exact (isEquivalenceEdge_edge_iff _).1 h
  exists_edges x z hz :=
    ⟨z PUnit.unit, fun _ ↦ SSet.const (z PUnit.unit), eq_vertex_terminal _ _, fun _ ↦
      ⟨SSet.comp_const _ _, SSet.comp_const _ _, Subsingleton.elim _ _,
        (isCocartesianEdge_terminal_iff _).2
          (HigherToposTheory.UniversalToposSheafMorphisms.isEquivalenceEdge_const _)⟩⟩

/-- **Extension along reflections.** Let `e x` be a reflection in `T` of every object `x` without
the property `T`, and let `σ : A ⟶ B` identify `A` with the full subcategory of the objects with the
property `T`. A family of functors `A ⟶ D` extends to a family of functors `B ⟶ D` that sends the
reflections to equivalences, and the extension can be prescribed on a part of the parameters. -/
theorem exists_extension_of_reflections {e : OutsideVertex T → ((Δ[1] : SSet.{u}) ⟶ B)}
    (he : ∀ x, IsLeftAnodyneFamily T x.val fun _ : PUnit.{u + 1} ↦ e x)
    (φ : A ≅ (fullSubcategory B T : SSet.{u})) (i : K ⟶ L) [Mono i] (a : B ⊗ K ⟶ D)
    (b : A ⊗ L ⟶ D) (h : (φ.hom ≫ (fullSubcategory B T).ι) ▷ K ≫ a = A ◁ i ≫ b)
    (ha : ∀ (k : K _⦋0⦌) (x), IsEquivalenceEdge (e x ≫ lift (𝟙 B) (SSet.const k) ≫ a)) :
    ∃ c : B ⊗ L ⟶ D, B ◁ i ≫ c = a ∧ (φ.hom ≫ (fullSubcategory B T).ι) ▷ L ≫ c = b ∧
      ∀ (l : L _⦋0⦌) (x), IsEquivalenceEdge (e x ≫ lift (𝟙 B) (SSet.const l) ≫ c) := by
  have : InnerFibration (terminal.from D) := inferInstance
  have := quasicategory_terminal.{u}
  have hp : categoricalFibrations (terminal.from D) :=
    (SSet.quasicategory_iff_categoricalFibrations_terminal_from
      D).1 inferInstance
  let Q (F : B ⟶ D) : Prop := ∀ x, IsEquivalenceEdge (e x ≫ F)
  obtain ⟨R, hR, hR'⟩ := (computesRightKanExtensions_of_reflections (D := D)
    he).exists_trivialKanFibrations hp (Q := Q) fun F _ ↦
      ⟨fun hF x _ ↦ (isCocartesianEdge_terminal_iff _).2 (hF x),
        fun hF x ↦ (isCocartesianEdge_terminal_iff _).1 (hF x PUnit.unit)⟩
  obtain ⟨a', ha'⟩ := (exists_comp_mapsOverInclusion_iff (a := terminal.from B)
    (p := terminal.from D) (Q := Q) a).2 ⟨Subsingleton.elim _ _, fun t x ↦ ha t x⟩
  obtain ⟨b', hb'⟩ := (exists_comp_overMappingSpace_fst_iff
    (a := (fullSubcategory B T).ι ≫ terminal.from B) (p := terminal.from D)
    (φ.inv ▷ L ≫ b)).2 (Subsingleton.elim _ _)
  let ι := (fullSubcategory B T).ι
  have h' : ι ▷ K ≫ a = (fullSubcategory B T : SSet.{u}) ◁ i ≫ φ.inv ▷ L ≫ b := by
    rw [← cancel_epi (φ.hom ▷ K), ← comp_whiskerRight_assoc, h, whisker_exchange_assoc,
      hom_inv_whiskerRight_assoc]
  have sq : CommSq a' i R b' := ⟨by
    apply overMappingSpace_hom_ext
    refine (Category.assoc _ _ _).trans ((congrArg (a' ≫ ·) hR).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) hb')).symm
    rw [reassoc_of% ha', curry_pre_app, ← curry_natural_left, h']⟩
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms] at hR'
  have := (hR' i (MorphismProperty.monomorphisms.infer_property i)).sq_hasLift sq
  obtain ⟨c, hc⟩ : ∃ c : B ⊗ L ⟶ D, curry c = sq.lift ≫ mapsOverInclusion _ _ Q :=
    ⟨uncurry _, curry_uncurry _⟩
  refine ⟨c, ?_, ?_, fun l x ↦ ?_⟩
  · apply curry_injective
    rw [curry_natural_left, hc, ← Category.assoc, sq.fac_left, ha']
  · have hc' : ι ▷ L ≫ c = φ.inv ▷ L ≫ b := by
      apply curry_injective
      rw [← curry_pre_app, hc, Category.assoc]
      refine (congrArg (sq.lift ≫ ·) hR.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
      rw [sq.fac_right]
      exact hb'
    rw [comp_whiskerRight, Category.assoc, hc', hom_inv_whiskerRight_assoc]
  · exact ((exists_comp_mapsOverInclusion_iff (a := terminal.from B)
      (p := terminal.from D) (Q := Q) c).1 ⟨sq.lift, hc.symm⟩).2 l x

end HigherAlgebra.Quasicategory
