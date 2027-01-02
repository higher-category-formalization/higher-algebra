module

public import HigherAlgebra.Operad.CommutativeAlgebraOperads.ActiveMappingSpaces
public import HigherAlgebra.Operad.OperadMap
public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherAlgebra.Operad.AlgebraCore
import HigherAlgebra.Operad.Cartesian.ProductObjects
import HigherAlgebra.Operad.CommutativeAlgebraCoproducts.CoherentEdges
import HigherAlgebra.Operad.DirectSum
import HigherAlgebra.Operad.Generalized.RightFibrations
-- The private theorem `exists_inert_active_factorization` of this module is used.
import all HigherAlgebra.Operad.InertActiveFactorization
-- The private theorem `homotopyHomPostcompose_map` of this module is used.
import all HigherAlgebra.Quasicategory.GeometricHomotopyMappingSpaces
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherAlgebra.Quasicategory.NerveFiberMap
import HigherAlgebra.SimplicialSet.DisjointUnion
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

/-!
# Recognition of equivalences of ∞-operads

Let `F : X ⟶ Y` be a map of ∞-operads that restricts to an equivalence between the fibers over
`⟨1⟩`. Then `F` is an equivalence as soon as it induces equivalences on the spaces of active maps
with target over `⟨1⟩` (`isCategoricalEquivalence_of_multimorphisms`). Indeed, by the Segal
conditions every object of `Y` is equivalent to an object in the image of `F`, and the spaces of
maps over a morphism `f` are products of spaces of maps with target over `⟨1⟩`. The latter are
spaces of active maps, because every morphism of finite pointed sets is an inert morphism followed
by an active one.

If `X` and `Y` both have an action of the smash product, then spaces of active maps are products of
mapping spaces of the fibers over `⟨1⟩`, and so the condition on active maps holds
(`IsSmashAction.isCategoricalEquivalence`). The map `F` need not be compatible with the actions.
-/

public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory Limits MonoidalCategory
  Opposite SSet
open HigherToposTheory (homotopyEnrichmentEdge homotopyHomMap homotopyHomPrecompose
  toSimplicialGeometricHomotopyCategory)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence homotopyEnrichmentVertex
  isCategoricalEquivalence_iff_categoricalEquivalences)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpaceMap rightMappingSpaceVertexEquiv rightMappingSpace_kanComplex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.CommutativeAlgebraOperads

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "V" => homotopyEnrichmentVertex

/-! ### Mapping spaces -/

/-- Each vertex of a mapping space lies over exactly one morphism. -/
private theorem existsUnique_edgeOver {Z : SSet.{u}} {r : Z ⟶ FinitePointed.nerve.{u}}
    {a b : Z _⦋0⦌} {M N : FinitePointed.{u}} (ha : r.app (op ⦋0⦌) a = ComposableArrows.mk₀ M)
    (hb : r.app (op ⦋0⦌) b = ComposableArrows.mk₀ N) (e : Edge a b) :
    ∃! f : M ⟶ N, EdgeOver r e f :=
  (exists_edgeOver e ha hb).elim fun f hf ↦ ⟨f, hf, fun _ hg ↦ EdgeOver.unique hg hf⟩

section

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}
  {q : Y ⟶ FinitePointed.nerve.{u}} {F : X ⟶ Y}

private theorem homMk_map {x y z : X _⦋0⦌} {e : Edge x y} {d : Edge y z} {c : Edge x z} (F : X ⟶ Y)
    (h : homMk e ≫ homMk d = homMk c) : homMk (e.map F) ≫ homMk (d.map F) = homMk (c.map F) :=
  nonempty_compStruct_iff.1 ⟨(nonempty_compStruct_iff.2 h).some.map F⟩

variable (p q F) in
/-- The map `F` over `N(Fin∗)` induces an equivalence from the space of maps `x ⟶ y` over `f` to the
space of maps `F(x) ⟶ F(y)` over `f`. -/
def IsEquivalenceOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
  ∃ l : (mappingSpaceOver p x y f : SSet.{u}) ⟶
      (mappingSpaceOver q (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) f : SSet.{u}),
    l ≫ (mappingSpaceOver q _ _ f).ι = (mappingSpaceOver p x y f).ι ≫ rightMappingSpaceMap F x y ∧
      HasSimplicialHomotopyInverse l

private theorem exists_part (hF : F ≫ q = p) (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
    ∃ l : (mappingSpaceOver p x y f : SSet.{u}) ⟶
        (mappingSpaceOver q (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) f : SSet.{u}),
      l ≫ (mappingSpaceOver q _ _ f).ι =
          (mappingSpaceOver p x y f).ι ≫ rightMappingSpaceMap F x y ∧
        RestrictsTo ((Q).map l) (homotopyHomMap F (x := x) (y := y) rfl rfl) :=
  exists_restrictsTo_map F fun _ he ↦ EdgeOver.map_of_comp_eq hF he

/-- In the homotopy category of spaces, the condition `IsEquivalenceOver` says that the map of parts
given by `F` is an isomorphism. -/
theorem isEquivalenceOver_iff (hF : F ≫ q = p) {x y : X _⦋0⦌} {M N : FinitePointed.{u}} {f : M ⟶ N}
    {θ : (Q).obj (mappingSpaceOver p x y f : SSet.{u}) ⟶
      (Q).obj (mappingSpaceOver q (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) f : SSet.{u})}
    (hθ : RestrictsTo θ (homotopyHomMap F (x := x) (y := y) rfl rfl)) :
    IsEquivalenceOver p q F x y f ↔ IsIso θ := by
  refine ⟨fun ⟨l, hl, hl'⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [← (restrictsTo_map F hl).unique hθ]
    exact (isIso_toSimplicialGeometricHomotopyCategory_map_iff _).2 hl'
  · obtain ⟨l, hl, hl'⟩ := exists_part hF x y f
    rw [← hl'.unique hθ] at h
    exact ⟨l, hl, (isIso_toSimplicialGeometricHomotopyCategory_map_iff _).1 h⟩

variable (hF : IsOperadMap p q F)

include hF

/-- Equivalences on spaces of maps with target over `⟨1⟩` follow from equivalences on spaces of
active maps. -/
private theorem isEquivalenceOver_one (hp : IsInfinityOperad p) {y : X _⦋0⦌}
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1))
    (h : ∀ (M : FinitePointed.{u}) (x : X _⦋0⦌), p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M →
      IsEquivalenceOver p q F x y (allToOne M)) {M : FinitePointed.{u}} {x : X _⦋0⦌}
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M) (f : M ⟶ FinitePointed.obj 1) :
    IsEquivalenceOver p q F x y f := by
  obtain ⟨K, i, a, hi, ha, hia⟩ := exists_inert_active_factorization f
  obtain rfl := (preimage_none_eq_iff a).1 ha
  obtain ⟨z, e, he⟩ := hp.1 _ _ i hi x hx
  have he' := hF.isCocartesianLift hi he
  have hy' : q.app (op ⦋0⦌) (F.app (op ⦋0⦌) y) = ComposableArrows.mk₀ (FinitePointed.obj 1) :=
    (ConcreteCategory.congr_hom (congr_app hF.1 (op ⦋0⦌)) y).trans hy
  obtain ⟨t, ht⟩ := exists_restrictsTo_precompose y he.1 hia
  obtain ⟨t', ht'⟩ := exists_restrictsTo_precompose (F.app (op ⦋0⦌) y) he'.1 hia
  have := isIso_of_restrictsTo_precompose he hia hy ht
  have := isIso_of_restrictsTo_precompose he' hia hy' ht'
  obtain ⟨l, -, hl⟩ := exists_part hF.1 z y (allToOne K)
  obtain ⟨l', -, hl'⟩ := exists_part hF.1 x y f
  have := (isEquivalenceOver_iff hF.1 hl).1 (h K z he.1.target)
  have H : t ≫ (Q).map l' = (Q).map l ≫ t' := (ht.comp hl').unique (by
    rw [homotopyHomPrecompose_map]; exact hl.comp ht')
  have : IsIso (t ≫ (Q).map l') := by rw [H]; infer_instance
  exact (isEquivalenceOver_iff hF.1 hl').2 (IsIso.of_isIso_comp_left t _)

/-- Equivalences on spaces of maps follow from equivalences on spaces of maps with target over
`⟨1⟩`. -/
private theorem isEquivalenceOver_of_one (hp : IsInfinityOperad p) (hq : IsInfinityOperad q)
    {M N : FinitePointed.{u}} {x y : X _⦋0⦌} (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) (f : M ⟶ N)
    (h : ∀ (z : X _⦋0⦌), p.app (op ⦋0⦌) z = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      ∀ g : M ⟶ FinitePointed.obj 1, IsEquivalenceOver p q F x z g) :
    IsEquivalenceOver p q F x y f := by
  have hv {z : X _⦋0⦌} {K : FinitePointed.{u}} (hz : p.app (op ⦋0⦌) z = ComposableArrows.mk₀ K) :
      q.app (op ⦋0⦌) (F.app (op ⦋0⦌) z) = ComposableArrows.mk₀ K :=
    (ConcreteCategory.congr_hom (congr_app hF.1 (op ⦋0⦌)) z).trans hz
  choose z r hr using fun i ↦ hp.1 N _ (ρ N i) (isInert_ρ N i) y hy
  have hr' (i) := hF.isCocartesianLift (isInert_ρ N i) (hr i)
  obtain ⟨l, -, hl⟩ := exists_part hF.1 x y f
  choose l' _ hl' using fun i ↦ exists_part hF.1 x (z i) (f ≫ ρ N i)
  refine (isEquivalenceOver_iff hF.1 hl).2 <|
    (isHomotopyProduct_of_isMappingSpaceProduct (hp.2.1 M N f x y hx hy z r hr)
      fun i ↦ (hr i).1).isIso
    (isHomotopyProduct_of_isMappingSpaceProduct (hq.2.1 M N f _ _ (hv hx) (hv hy) _ _ hr')
      fun i ↦ (hr' i).1) (c := fun i ↦ (Q).map (l' i))
    (fun i ↦ (isEquivalenceOver_iff hF.1 (hl' i)).1 (h (z i) (hr i).1.target _)) fun i ↦ ?_
  refine (hl.comp (restrictsTo_postcompose _ (hr' i).1 rfl)).unique ?_
  rw [homotopyHomPostcompose_map]
  exact (restrictsTo_postcompose _ (hr i).1 rfl).comp (hl' i)

omit [X.Quasicategory] [Y.Quasicategory] in
/-- A map of ∞-operads is a homotopy equivalence on mapping spaces if it is one on all spaces of
maps over a morphism of finite pointed sets. -/
private theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap {M N : FinitePointed.{u}}
    {x y : X _⦋0⦌} (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N)
    (h : ∀ f : M ⟶ N, IsEquivalenceOver p q F x y f) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap F x y) := by
  have hv {z : X _⦋0⦌} {K : FinitePointed.{u}} (hz : p.app (op ⦋0⦌) z = ComposableArrows.mk₀ K) :
      q.app (op ⦋0⦌) (F.app (op ⦋0⦌) z) = ComposableArrows.mk₀ K :=
    (ConcreteCategory.congr_hom (congr_app hF.1 (op ⦋0⦌)) z).trans hz
  choose l hl hl' using h
  exact SimplicialSet.hasSimplicialHomotopyInverse_of_parts (fun _ _ _ ↦ edgeOver_iff_of_edge)
    (fun _ _ _ ↦ edgeOver_iff_of_edge) (fun s ↦ existsUnique_edgeOver hx hy _)
    (fun s ↦ existsUnique_edgeOver (hv hx) (hv hy) _) hl hl'

/-- A map of ∞-operads is essentially surjective if every object of the target over `⟨1⟩` is
equivalent, over the identity of `⟨1⟩`, to the image of an object over `⟨1⟩`. -/
private theorem essSurj_of_one (hp : IsInfinityOperad p) (hq : IsInfinityOperad q)
    (hobj : ∀ z : Y _⦋0⦌, q.app (op ⦋0⦌) z = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      ∃ (a : X _⦋0⦌) (e : Edge (F.app (op ⦋0⦌) a) z),
        p.app (op ⦋0⦌) a = ComposableArrows.mk₀ (FinitePointed.obj 1) ∧
          EdgeOver q e (𝟙 (FinitePointed.obj 1)) ∧ Nonempty e.InvStruct) :
    (mapHomotopyCategory F).EssSurj := by
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  refine ⟨fun W ↦ ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, HomotopyCategory.mk y = W := ⟨HomotopyCategory.objEquiv W, rfl⟩
  obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective (q.app (op ⦋0⦌) y)
  obtain ⟨z, r, hz, hr⟩ := hq.1.exists_isDirectSum hN
  choose a e ha he he' using fun i ↦ hobj (z i) (hz i)
  obtain ⟨x, s, hx, hs⟩ := hp.2.2 N a ha
  choose c hc using fun i ↦ exists_compStruct ((s i).map F) (e i)
  have hs' (i) := hF.isCocartesianLift (isInert_ρ N i) (hs i)
  have hsum : IsDirectSum q z (F.app (op ⦋0⦌) x) c := by
    refine ⟨(ConcreteCategory.congr_hom (congr_app hF.1 (op ⦋0⦌)) x).trans hx, fun i ↦ ⟨?_, ?_⟩⟩
    · have := (hs' i).1.comp (hc i).some (he i)
      rwa [Category.comp_id] at this
    · exact (isCocartesianEdge_iff_of_compStruct (hc i).some (hs' i).2).1
        (isInertEdge_of_invStruct q (he' i)).2
  obtain ⟨g, hg, -⟩ := hsum.exists_invStruct hq.2.1 hr
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct g).2 hg
  exact ⟨HomotopyCategory.mk x, ⟨@asIso _ _ _ _ (homMk g) this⟩⟩

/-- A map `F` of ∞-operads is an equivalence if every object of the target over `⟨1⟩` is equivalent
to the image of an object over `⟨1⟩`, and `F` induces equivalences on spaces of active maps with
target over `⟨1⟩`. -/
theorem isCategoricalEquivalence_of_multimorphisms (hp : IsInfinityOperad p)
    (hq : IsInfinityOperad q)
    (hobj : ∀ z : Y _⦋0⦌, q.app (op ⦋0⦌) z = ComposableArrows.mk₀ (FinitePointed.obj 1) →
      ∃ (a : X _⦋0⦌) (e : Edge (F.app (op ⦋0⦌) a) z),
        p.app (op ⦋0⦌) a = ComposableArrows.mk₀ (FinitePointed.obj 1) ∧
          EdgeOver q e (𝟙 (FinitePointed.obj 1)) ∧ Nonempty e.InvStruct)
    (hmap : ∀ (M : FinitePointed.{u}) (x y : X _⦋0⦌), p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M →
      p.app (op ⦋0⦌) y = ComposableArrows.mk₀ (FinitePointed.obj 1) →
        IsEquivalenceOver p q F x y (allToOne M)) : IsCategoricalEquivalence F := by
  rw [isCategoricalEquivalence_iff_categoricalEquivalences,
    categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
  refine ⟨essSurj_of_one hF hp hq hobj, fun x y ↦ ?_⟩
  obtain ⟨M, hM⟩ := ComposableArrows.mk₀_surjective (p.app (op ⦋0⦌) x)
  obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective (p.app (op ⦋0⦌) y)
  exact hasSimplicialHomotopyInverse_rightMappingSpaceMap hF hM hN fun f ↦
    isEquivalenceOver_of_one hF hp hq hM hN f fun z hz g ↦
      isEquivalenceOver_one hF hp hz (fun K w hw ↦ hmap K w z hw hz) hM g

end

/-! ### Actions of the smash product -/

section

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}
  {q : Y ⟶ FinitePointed.nerve.{u}} {F : X ⟶ Y} {M : FinitePointed.{u}}
  {F₁ : nerveFiber p M ⟶ nerveFiber q M} (hF₁ : F₁ ≫ nerveFiberι q M = nerveFiberι p M ≫ F)
  (h₁ : IsCategoricalEquivalence F₁)

include hF₁ h₁

/-- If `F` restricts to an equivalence between the fibers over `M`, then it induces equivalences on
the spaces of maps over the identity of `M`. -/
private theorem isEquivalenceOver_id {x y : X _⦋0⦌}
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ M) : IsEquivalenceOver p q F x y (𝟙 M) := by
  obtain ⟨x, rfl⟩ := exists_nerveFiber_vertex hx
  obtain ⟨y, rfl⟩ := exists_nerveFiber_vertex hy
  rw [isCategoricalEquivalence_iff_categoricalEquivalences,
    categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse] at h₁
  have := rightMappingSpace_kanComplex x y
  have := rightMappingSpace_kanComplex (F₁.app (op ⦋0⦌) x) (F₁.app (op ⦋0⦌) y)
  obtain ⟨k, hk, _⟩ := exists_isIso_mappingSpaceOver_nerveFiber x y
  obtain ⟨k', hk', _⟩ := exists_isIso_mappingSpaceOver_nerveFiber (F₁.app (op ⦋0⦌) x)
    (F₁.app (op ⦋0⦌) y)
  have key (G : nerveFiber p M ⟶ Y) (hG : F₁ ≫ nerveFiberι q M = G) :
      ∃ m : rightMappingSpace x y ⟶ (mappingSpaceOver q (G.app (op ⦋0⦌) x) (G.app (op ⦋0⦌) y)
        (𝟙 M) : SSet.{u}), m ≫ (mappingSpaceOver q _ _ (𝟙 M)).ι = rightMappingSpaceMap G x y ∧
          IsIso ((Q).map m) := by
    subst hG
    have := (isIso_toSimplicialGeometricHomotopyCategory_map_iff _).2 (h₁.2 x y)
    refine ⟨rightMappingSpaceMap F₁ x y ≫ k', ?_, ?_⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hk').trans
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp _ _ _ _).symm)
    · rw [Functor.map_comp]
      infer_instance
  obtain ⟨m, hm, _⟩ := key _ hF₁
  refine ⟨inv k ≫ m, ?_, (isIso_toSimplicialGeometricHomotopyCategory_map_iff _).1 ?_⟩
  · rw [Category.assoc, IsIso.inv_comp_eq, ← Category.assoc, hk]
    exact hm.trans (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp _ _ _ _)
  · rw [Functor.map_comp]
    infer_instance

omit [X.Quasicategory] in
private theorem exists_invStruct_of_fiber (hF : F ≫ q = p) {z : Y _⦋0⦌}
    (hz : q.app (op ⦋0⦌) z = ComposableArrows.mk₀ M) :
    ∃ (a : X _⦋0⦌) (e : Edge (F.app (op ⦋0⦌) a) z), p.app (op ⦋0⦌) a = ComposableArrows.mk₀ M ∧
      EdgeOver q e (𝟙 M) ∧ Nonempty e.InvStruct := by
  obtain rfl : F₁ = nerveFiberMap F hF M :=
    pullback.hom_ext (hF₁.trans (pullback.lift_fst _ _ _).symm)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨z, rfl⟩ := exists_nerveFiber_vertex hz
  have := h₁.isEquivalence_mapHomotopyCategory
  exact (essImage_nerveFiberMap_iff F hF z).1 (Functor.EssSurj.mem_essImage _ _)

end

/-- Let `F` be a map between ∞-operads that both have an action of the smash product. If `F`
restricts to an equivalence between the fibers over `⟨1⟩`, then `F` is an equivalence. -/
theorem IsSmashAction.isCategoricalEquivalence {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}} {F : X ⟶ Y}
    {T : X ⊗ FinitePointed.nerve.{u} ⟶ X} {T' : Y ⊗ FinitePointed.nerve.{u} ⟶ Y}
    (h : IsSmashAction p T) (h' : IsSmashAction q T') (hp : IsInfinityOperad p)
    (hq : IsInfinityOperad q) (hF : IsOperadMap p q F)
    {F₁ : nerveFiber p (FinitePointed.obj 1) ⟶ nerveFiber q (FinitePointed.obj 1)}
    (hF₁ : F₁ ≫ nerveFiberι q (FinitePointed.obj 1) = nerveFiberι p (FinitePointed.obj 1) ≫ F)
    (h₁ : IsCategoricalEquivalence F₁) : IsCategoricalEquivalence F := by
  refine isCategoricalEquivalence_of_multimorphisms hF hp hq
    (fun z hz ↦ exists_invStruct_of_fiber hF₁ h₁ hF.1 hz) fun M x y hx hy ↦ ?_
  have hv {z : X _⦋0⦌} {K : FinitePointed.{u}} (hz : p.app (op ⦋0⦌) z = ComposableArrows.mk₀ K) :
      q.app (op ⦋0⦌) (F.app (op ⦋0⦌) z) = ComposableArrows.mk₀ K :=
    (ConcreteCategory.congr_hom (congr_app hF.1 (op ⦋0⦌)) z).trans hz
  choose a r hr using fun i ↦ hp.1 M _ (ρ M i) (isInert_ρ M i) x hx
  choose v hv₁ hv₂ _ using fun i ↦
    hp.exists_inclusion_edge (fun _ hz ↦ h.isInitial hp hz) (hr i)
  have hv₂' (i) : homMk ((v i).map F) ≫ homMk ((r i).map F) = 𝟙 _ := by
    rw [homMk_map F ((hv₂ i).trans (HomotopyCategory.homMk_id _).symm), Edge.map_id,
      HomotopyCategory.homMk_id]
  choose θ hθ using fun i ↦ exists_restrictsTo_precompose y (hv₁ i)
    (CommutativeAlgebraCoproducts.inclusion_comp_allToOne M i)
  choose θ' hθ' using fun i ↦ exists_restrictsTo_precompose (F.app (op ⦋0⦌) y)
    (EdgeOver.map_of_comp_eq hF.1 (hv₁ i))
    (CommutativeAlgebraCoproducts.inclusion_comp_allToOne M i)
  obtain ⟨l, -, hl⟩ := exists_part hF.1 x y (allToOne M)
  choose l' _ hl' using fun i ↦ exists_part hF.1 (a i) y (𝟙 (FinitePointed.obj 1))
  refine (isEquivalenceOver_iff hF.1 hl).2 <|
    (h.isHomotopyProduct_precompose hp hx hy hr hv₁ hv₂ hθ).isIso
      (h'.isHomotopyProduct_precompose hq (hv hx) (hv hy)
        (fun i ↦ hF.isCocartesianLift (isInert_ρ M i) (hr i))
        (fun i ↦ EdgeOver.map_of_comp_eq hF.1 (hv₁ i)) hv₂' hθ') (c := fun i ↦ (Q).map (l' i))
      (fun i ↦ (isEquivalenceOver_iff hF.1 (hl' i)).1
        (isEquivalenceOver_id hF₁ h₁ (hr i).1.target hy)) fun i ↦ ?_
  refine (hl.comp (hθ' i)).unique ?_
  rw [← homotopyHomPrecompose_map]
  exact (hθ i).comp (hl' i)

end HigherAlgebra.Operad.CommutativeAlgebraOperads
