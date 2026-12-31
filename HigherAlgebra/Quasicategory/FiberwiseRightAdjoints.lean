module

public import HigherAlgebra.Quasicategory.UniversalMapsOver
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.PresentableFibrations
import HigherAlgebra.Localization.LocalizationUnits
import HigherAlgebra.Quasicategory.CartesianFamilies
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherAlgebra.Quasicategory.MapsOver
import HigherAlgebra.Quasicategory.RelativeProduct
import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.LeftAdjointableReflections

/-!
# Maps between Cartesian fibrations that are right adjoints on the fibers

Let `q : E ⟶ S` and `p : X ⟶ S` be Cartesian fibrations. We consider the maps `g : E ⟶ X` over `S`
that preserve Cartesian edges and have a left adjoint on the fiber over each vertex of `S`. These
maps are closed under composition. If `S` is a quasicategory, then the property is also invariant
under equivalence of maps over `S`. The reason is that a homotopy over `S` whose components are
equivalences restricts to a homotopy on each fiber.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.PresentableFibrations (strictFiber)
open HigherToposTheory.SliceClassification (IsCartesianHom homEdge isCartesianHom_homMk_iff
  isCartesianHom_of_isIso)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {E X Y S : SSet.{u}}

/-- The map on the fibers over a vertex `s` given by a map over `S`. -/
noncomputable abbrev mapOnFibers {q : E ⟶ S} {p : X ⟶ S} {g : E ⟶ X} (w : g ≫ p = q) (s : S _⦋0⦌) :
    strictFiber q s ⟶ strictFiber p s :=
  baseChangeMap w (SSet.const s)

/-- A map over `S` is a fiberwise right adjoint if it preserves Cartesian edges and has a left
adjoint on the fiber over each vertex of `S`. -/
@[expose] def IsFiberwiseRightAdjoint (q : E ⟶ S) (p : X ⟶ S) (g : E ⟶ X) : Prop :=
  ∃ w : g ≫ p = q,
    (∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCartesianEdge q e → IsCartesianEdge p (e ≫ g)) ∧
      ∀ s : S _⦋0⦌, ∃ L : strictFiber p s ⟶ strictFiber q s,
        IsQuasicategoryLeftAdjoint L (mapOnFibers w s)

variable {q : E ⟶ S} {p : X ⟶ S} {r : Y ⟶ S}

/-- For a map over `S`, the condition that it lies over `S` can be omitted. -/
theorem isFiberwiseRightAdjoint_iff {g : E ⟶ X} (w : g ≫ p = q) :
    IsFiberwiseRightAdjoint q p g ↔
      (∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCartesianEdge q e → IsCartesianEdge p (e ≫ g)) ∧
        ∀ s : S _⦋0⦌, ∃ L : strictFiber p s ⟶ strictFiber q s,
          IsQuasicategoryLeftAdjoint L (mapOnFibers w s) :=
  ⟨fun h ↦ h.choose_spec, fun h ↦ ⟨w, h⟩⟩

/-- A description of the simplicial set of the fiberwise right adjoints that omits the condition
that a map lies over `S`. -/
theorem mapsOverSubcomplex_isFiberwiseRightAdjoint_eq (q : E ⟶ S) (p : X ⟶ S) :
    mapsOverSubcomplex q p (IsFiberwiseRightAdjoint q p) =
      fullSubcategory (overMappingSpace (Over.mk q) (Over.mk p)) fun F ↦
        let g := overMappingSpaceVertexEquiv (Over.mk q) (Over.mk p) (HomotopyCategory.objEquiv F)
        (∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCartesianEdge q e → IsCartesianEdge p (e ≫ g.left)) ∧
          ∀ s : S _⦋0⦌, ∃ L : strictFiber p s ⟶ strictFiber q s,
            IsQuasicategoryLeftAdjoint L (mapOnFibers (p := p) (q := q) (Over.w g) s) :=
  congrArg (fullSubcategory _) (funext fun _ ↦ propext (isFiberwiseRightAdjoint_iff _))

/-- The map on the fibers of a composite. -/
theorem mapOnFibers_comp {f : E ⟶ X} {g : X ⟶ Y} (hf : f ≫ p = q) (hg : g ≫ r = p)
    (h : (f ≫ g) ≫ r = q) (s : S _⦋0⦌) :
    mapOnFibers hf s ≫ mapOnFibers hg s = mapOnFibers h s := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, baseChangeMap_fst, reassoc_of% (baseChangeMap_fst hf (SSet.const s)),
    baseChangeMap_fst]

/-- Fiberwise right adjoints are closed under composition. -/
theorem IsFiberwiseRightAdjoint.comp {f : E ⟶ X} {g : X ⟶ Y} (hf : IsFiberwiseRightAdjoint q p f)
    (hg : IsFiberwiseRightAdjoint p r g) : IsFiberwiseRightAdjoint q r (f ≫ g) := by
  obtain ⟨w, hfc, hfa⟩ := hf
  obtain ⟨w', hgc, hga⟩ := hg
  have h : (f ≫ g) ≫ r = q := by rw [Category.assoc, w', w]
  refine ⟨h, fun e he ↦ ?_, fun s ↦ ?_⟩
  · rw [← Category.assoc]
    exact hgc _ (hfc e he)
  · obtain ⟨L, hL⟩ := hfa s
    obtain ⟨L', hL'⟩ := hga s
    rw [← mapOnFibers_comp w w' h]
    exact ⟨_, isQuasicategoryLeftAdjoint_comp L' L _ _ hL' hL⟩

/-- Equivalent edges of the total space of an inner fibration are Cartesian together. -/
theorem isCartesianEdge_of_areHomotopic [X.Quasicategory] [S.Quasicategory] [InnerFibration p]
    {e e' : (Δ[1] : SSet.{u}) ⟶ X} (h : AreHomotopic e e') (he : IsCartesianEdge p e) :
    IsCartesianEdge p e' := by
  obtain ⟨θ⟩ := h.nonempty_mapHomotopyCategory_iso
  let i : SSet.Edge (X := (Δ[1] : SSet.{u})) _ _ := SSet.Edge.mk' (SSet.yonedaEquiv (𝟙 _))
  have key (f : (Δ[1] : SSet.{u}) ⟶ X) :
      IsCartesianHom p ((SSet.mapHomotopyCategory f).map (homMk i)) ↔ IsCartesianEdge p f := by
    refine (isCartesianHom_homMk_iff (i.map f)).trans (iff_of_eq (congrArg _ ?_))
    rw [Equiv.symm_apply_eq, SSet.Edge.map_edge, SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp,
      Category.id_comp]
  rw [← key] at he ⊢
  have hθ (x) : IsIso (θ.inv.app x) := inferInstance
  have h₁ := (IsCartesianHom.comp_iff (φ := θ.inv.app (mk _)) he).2 (isCartesianHom_of_isIso (hθ _))
  have h₂ := (congrArg (IsCartesianHom p (v := e'.app _ _) (w := e.app _ _))
    (θ.inv.naturality (homMk i))).mpr h₁
  exact (IsCartesianHom.comp_iff (isCartesianHom_of_isIso (hθ _))).1 h₂

/-- An equivalence is a Cartesian edge. -/
private theorem isCartesianEdge_of_isEquivalenceEdge [X.Quasicategory] [S.Quasicategory]
    [InnerFibration p] {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsEquivalenceEdge e) :
    IsCartesianEdge p e := by
  obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  let d := Edge.mk' e
  exact isCartesianEdge_of_invStruct (e := d) p ((isIso_homMk_iff_nonempty_invStruct d).1
    ((EdgeClass.isEquivalenceEdge_edge_iff d).1 he))

/-- Constant edges are Cartesian. -/
private theorem isCartesianEdge_const [X.Quasicategory] [S.Quasicategory] [InnerFibration p]
    (x : X _⦋0⦌) : IsCartesianEdge p (SSet.const x) := by
  exact isCartesianEdge_of_isEquivalenceEdge
    (UniversalToposSheafMorphisms.isEquivalenceEdge_const x)

private theorem areHomotopic_baseChangeMap_aux [X.Quasicategory] [S.Quasicategory]
    (hp : IsCartesianFibration p) {f g : E ⟶ X} (hf : f ≫ p = q) (hg : g ≫ p = q)
    {H : E ⊗ Δ[1] ⟶ X} (hH : H ≫ p = fst _ _ ≫ q) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g)
    (hi : ∀ x, IsEquivalenceEdge (lift (SSet.const x) (𝟙 _) ≫ H)) (b : (Δ[1] : SSet.{u}) ⟶ S)
    (s : S _⦋0⦌) (hs : b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = s) (hb : b = SSet.const s) :
    AreHomotopic (mapOnFibers hf s) (mapOnFibers hg s) := by
  have := hp.innerFibration
  let j : strictFiber q s ⟶ E := pullback.fst _ _
  have hj : j ≫ q = SSet.const s := by
    rw [pullback.condition, SSet.comp_const]
  have h₂ : snd (strictFiber q s) Δ[1] ≫ b = SSet.const s := by rw [hb, SSet.comp_const]
  subst hs
  refine areHomotopic_of_cartesianFamilies hp (g := b) (h := (j ▷ Δ[1]) ≫ H)
    (h' := fst _ _ ≫ j ≫ g) ?_ ?_ ?_ (fun x ↦ ?_) (fun x ↦ ?_) ?_ ?_
  · rw [Category.assoc, hH, whiskerRight_fst_assoc, hj, SSet.comp_const, h₂]
  · rw [Category.assoc, Category.assoc, hg, hj, SSet.comp_const, h₂]
  · rw [ι₁_comp_assoc, h₁, ι₁_fst_assoc]
  · rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact isCartesianEdge_of_isEquivalenceEdge (hi _)
  · rw [lift_fst_assoc, SSet.const_comp]
    exact isCartesianEdge_const _
  · rw [ι₀_comp_assoc, h₀, baseChangeMap_fst]
  · rw [ι₀_fst_assoc, baseChangeMap_fst]

/-- A homotopy over `S` whose components are equivalences restricts to an equivalence between the
maps on the fibers. -/
theorem areHomotopic_baseChangeMap_of_homotopy [X.Quasicategory] [S.Quasicategory]
    (hp : IsCartesianFibration p) {f g : E ⟶ X} (hf : f ≫ p = q) (hg : g ≫ p = q)
    {H : E ⊗ Δ[1] ⟶ X} (hH : H ≫ p = fst _ _ ≫ q) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g)
    (hi : ∀ x, IsEquivalenceEdge (lift (SSet.const x) (𝟙 _) ≫ H)) (s : S _⦋0⦌) :
    AreHomotopic (mapOnFibers hf s) (mapOnFibers hg s) :=
  areHomotopic_baseChangeMap_aux hp hf hg hH h₀ h₁ hi (SSet.const s) s (by simp) rfl

/-- The property of being a fiberwise right adjoint is invariant under homotopies over `S` whose
components are equivalences. -/
theorem IsFiberwiseRightAdjoint.of_homotopy [X.Quasicategory] [S.Quasicategory]
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) {f g : E ⟶ X}
    (hf : IsFiberwiseRightAdjoint q p f) {H : E ⊗ Δ[1] ⟶ X} (hH : H ≫ p = fst _ _ ≫ q)
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g)
    (hi : ∀ x, IsEquivalenceEdge (lift (SSet.const x) (𝟙 _) ≫ H)) :
    IsFiberwiseRightAdjoint q p g := by
  have := hp.innerFibration
  have := hq.innerFibration
  obtain ⟨w, hc, ha⟩ := hf
  have w' : g ≫ p = q := by rw [← h₁, Category.assoc, hH, ι₁_fst_assoc]
  refine ⟨w', fun e he ↦ ?_, fun s ↦ ?_⟩
  · refine isCartesianEdge_of_areHomotopic ?_ (hc e he)
    exact (areHomotopic_of_pointwise_isIso H h₀ h₁ hi).comp_left e
  · have h := areHomotopic_baseChangeMap_of_homotopy hp w w' hH h₀ h₁ hi s
    have := quasicategory_strictFiber (p := p) s
    have := quasicategory_strictFiber (p := q) s
    obtain ⟨L, hL⟩ := ha s
    exact ⟨L, (h.isQuasicategoryLeftAdjoint_iff_right L).1 hL⟩

/-- The property of being a fiberwise right adjoint is invariant under equivalence of maps
over `S`. -/
theorem isClosedUnderIsomorphisms_isFiberwiseRightAdjoint [X.Quasicategory] [S.Quasicategory]
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) :
    ObjectProperty.IsClosedUnderIsomorphisms
      fun F : (overMappingSpace (Over.mk q) (Over.mk p)).HomotopyCategory ↦
        IsFiberwiseRightAdjoint q p
          (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left where
  of_iso {F G} i hF := by
    have := hp.innerFibration
    have : InnerFibration (Over.mk p).hom := ‹InnerFibration p›
    have : (Over.mk p).left.Quasicategory := ‹X.Quasicategory›
    have : (overMappingSpace (Over.mk q) (Over.mk p)).Quasicategory :=
      PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _
    obtain ⟨H, hH, hi⟩ := exists_homotopy_of_iso (F := HomotopyCategory.objEquiv F)
      (G := HomotopyCategory.objEquiv G) i
    exact hF.of_homotopy hp hq hH H.h₀ H.h₁ fun x ↦
      (Localization.isEquivalenceEdge_iff_homEdge H x).2 (hi x)

/-! ### Equivalences over the base -/

/-- A map over `S` between Cartesian fibrations that preserves Cartesian edges is an equivalence if
it is an equivalence on the fiber over each vertex of `S`. This is
`categoricalEquivalence_of_cartesianFibration_vertexFibers`, stated for a map with any proof that it
lies over `S` and for the class `categoricalEquivalences`. -/
theorem categoricalEquivalences_of_mapOnFibers {g : E ⟶ X} (w : g ≫ p = q)
    (hq : IsCartesianFibration q) (hp : IsCartesianFibration p)
    (hc : ∀ e, IsCartesianEdge q e → IsCartesianEdge p (e ≫ g))
    (hf : ∀ s, SSet.categoricalEquivalences (mapOnFibers w s)) :
    SSet.categoricalEquivalences g := by
  subst w
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    (categoricalEquivalence_of_cartesianFibration_vertexFibers g p hq hp hc
      fun s ↦ (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 (hf s))

/-- Let `g` be a trivial Kan fibration over `S`. An edge of its source is Cartesian if its image is
Cartesian. -/
theorem isCartesianEdge_of_rlp_monomorphisms {g : E ⟶ X}
    (hg : (MorphismProperty.monomorphisms SSet.{u}).rlp g) (w : g ≫ p = q)
    {e : (Δ[1] : SSet.{u}) ⟶ E} (he : IsCartesianEdge p (e ≫ g)) : IsCartesianEdge q e := by
  subst w
  refine isCartesianEdge_comp g p e ?_ he
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n a b sq _
  have := hg (horn _ (Fin.last (0 + n + 2))).ι (MorphismProperty.monomorphisms.infer_property _)
  infer_instance

end HigherAlgebra.Quasicategory
