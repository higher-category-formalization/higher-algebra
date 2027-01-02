module

public import HigherAlgebra.Quasicategory.MappingSpaceOverMap
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
/- The private lemma `rightMappingSpaceVertexEquiv_mapTo_edge` computes the edge that belongs to the
image of a vertex of a mapping space. -/
import all HigherAlgebra.Quasicategory.MappingSpacePullback
/- The private lemma `categoricalEquivalences_baseChangeMap_iff` computes the map of fibers over a
vertex with arbitrary pullback squares. -/
import all HigherAlgebra.Quasicategory.FiberwiseEquivalence
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherToposTheory.Chapter5.RightFibrationPresheaves
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Mapping spaces over an edge of the base

Let `p : X ⟶ S` and `q : Y ⟶ S` be inner fibrations and `F : X ⟶ Y` a map over `S`. The mapping
space from `x` to `y` in `X` maps to the mapping space from `p x` to `p y`, and the fiber over an
edge `φ` is a mapping space of the base change of `X` along `φ`. If `S` has a map to the nerve of an
ordinary category `C`, then it follows that `F` is a homotopy equivalence on the part over a
morphism `f` of `C` if its base changes along all edges over `f` are
(`hasSimplicialHomotopyInverse_mappingSpaceOverMap_of_edges`).

In the same way, a map over `N(C)` is a homotopy equivalence on a mapping space if it is one on the
parts over all morphisms of `C` (`hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_parts`).
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (baseChangeMap baseChangeMap_fst)
open HigherToposTheory.SimplicialMap (isCategoricalEquivalence_iff_categoricalEquivalences)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {F : X ⟶ Y}

/-- The map of mapping spaces of a composite, with a change of the endpoints. -/
private theorem rightMappingSpaceMap_comp_eqToHom {P Q : SSet.{u}} {a : P ⟶ X} {m : P ⟶ Q}
    {a' : Q ⟶ Y} (w : m ≫ a' = a ≫ F) (x' y' : P _⦋0⦌) {x y : X _⦋0⦌}
    (hx : a.app (op ⦋0⦌) x' = x) (hy : a.app (op ⦋0⦌) y' = y)
    (hx' : a'.app (op ⦋0⦌) (m.app (op ⦋0⦌) x') = F.app (op ⦋0⦌) x)
    (hy' : a'.app (op ⦋0⦌) (m.app (op ⦋0⦌) y') = F.app (op ⦋0⦌) y) :
    rightMappingSpaceMap m x' y' ≫ rightMappingSpaceMap a' _ _ ≫
        eqToHom (congrArg₂ rightMappingSpace hx' hy') =
      (rightMappingSpaceMap a x' y' ≫ eqToHom (congrArg₂ rightMappingSpace hx hy)) ≫
        rightMappingSpaceMap F x y := by
  subst hx hy
  have key {g g' : P ⟶ Y} (h : g = g') (hx : g.app (op ⦋0⦌) x' = g'.app (op ⦋0⦌) x')
      (hy : g.app (op ⦋0⦌) y' = g'.app (op ⦋0⦌) y') :
      rightMappingSpaceMap g x' y' ≫ eqToHom (congrArg₂ rightMappingSpace hx hy) =
        rightMappingSpaceMap g' x' y' := by
    subst h
    exact Category.comp_id _
  have h := key w hx' hy'
  rw [rightMappingSpaceMap_comp, rightMappingSpaceMap_comp, Category.assoc] at h
  rw [eqToHom_refl, Category.comp_id]
  exact h

/-- The mapping space between two objects of the base change along an edge `φ` is the fiber over `φ`
of the map of mapping spaces. -/
private theorem isPullback_edge {φ : (Δ[1] : SSet.{u}) ⟶ S} {P : SSet.{u}} {a : P ⟶ X}
    {b : P ⟶ Δ[1]} (sq : IsPullback a b p φ) (x' y' : P _⦋0⦌) {x y : X _⦋0⦌}
    (hx : a.app (op ⦋0⦌) x' = x) (hy : a.app (op ⦋0⦌) y' = y)
    (hx' : b.app (op ⦋0⦌) x' = stdSimplex.obj₀Equiv.symm 0)
    (hy' : b.app (op ⦋0⦌) y' = stdSimplex.obj₀Equiv.symm 1)
    (z : (rightMappingSpace (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)) _⦋0⦌)
    (hz : SSet.yonedaEquiv φ = (rightMappingSpaceVertexEquiv _ _ z).edge) :
    IsPullback (rightMappingSpaceMap a x' y' ≫ eqToHom (congrArg₂ rightMappingSpace hx hy))
      (stdSimplex.isTerminalObj₀.from _) (rightMappingSpaceMap p x y) (SSet.const z) := by
  subst hx hy
  have hT : IsTerminal (rightMappingSpace (b.app (op ⦋0⦌) x') (b.app (op ⦋0⦌) y')) := by
    rw [hx', hy']
    exact isTerminal_rightMappingSpace_stdSimplex (Fin.zero_le 1)
  have : IsIso (hT.from (Δ[0] : SSet.{u})) :=
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _, hT.hom_ext _ _⟩
  refine (isPullback_rightMappingSpaceMap sq x' y').of_iso (Iso.refl _) (Iso.refl _)
    (asIso (hT.from (Δ[0] : SSet.{u}))).symm (Iso.refl _)
    (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) ?_
  rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, eq_comm, IsIso.inv_comp_eq]
  let v := (hT.from (Δ[0] : SSet.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hv : hT.from (Δ[0] : SSet.{u}) = SSet.const v := hT.hom_ext _ _
  rw [hv, SSet.const_comp]
  refine congrArg _ ?_
  apply (rightMappingSpaceVertexEquiv _ _).injective
  apply Edge.ext
  rw [rightMappingSpaceVertexEquiv_mapTo_edge, ← hz]
  have he {a b : (Δ[1] : SSet.{u}) _⦋0⦌} (e : Edge a b) (ha : a = stdSimplex.obj₀Equiv.symm 0)
      (hb : b = stdSimplex.obj₀Equiv.symm 1) : e.edge = SSet.yonedaEquiv (𝟙 _) := by
    subst ha hb
    rw [← Equiv.symm_apply_eq]
    refine HigherToposTheory.MarkedSSet.stdSimplex_edge_ext ?_ ?_ <;> rw [Equiv.apply_symm_apply]
    · exact congrArg (fun k : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ k 0) e.src_eq
    · exact congrArg (fun k : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ k 0) e.tgt_eq
  rw [he _ hx' hy', ← SSet.yonedaEquiv_comp, Category.id_comp]

/-- The map of fibers over an edge `z` of the map of mapping spaces is given by the base change
along `z`. -/
private theorem categoricalEquivalences_baseChangeMap_edge [X.Quasicategory]
    [Y.Quasicategory] [InnerFibration (F ≫ q)] [InnerFibration q] (x y : X _⦋0⦌)
    {c : rightMappingSpace x y ⟶ _}
    (hc : rightMappingSpaceMap F x y ≫ rightMappingSpaceMap q _ _ = c)
    (z : (rightMappingSpace (q.app (op ⦋0⦌) (F.app (op ⦋0⦌) x))
      (q.app (op ⦋0⦌) (F.app (op ⦋0⦌) y))) _⦋0⦌) {φ : (Δ[1] : SSet.{u}) ⟶ S}
    (hφ : SSet.yonedaEquiv φ = (rightMappingSpaceVertexEquiv _ _ z).edge)
    (h : ∀ x' y' : (pullback (F ≫ q) φ) _⦋0⦌,
      (pullback.fst (F ≫ q) φ).app _ x' = x → (pullback.fst (F ≫ q) φ).app _ y' = y →
      (pullback.snd (F ≫ q) φ).app _ x' = stdSimplex.obj₀Equiv.symm 0 →
      (pullback.snd (F ≫ q) φ).app _ y' = stdSimplex.obj₀Equiv.symm 1 →
      HasSimplicialHomotopyInverse (rightMappingSpaceMap (baseChangeMap rfl φ) x' y')) :
    categoricalEquivalences (baseChangeMap hc (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _)) := by
  obtain rfl := SSet.yonedaEquiv.symm_apply_eq.2 hφ.symm
  set φ := SSet.yonedaEquiv.symm (rightMappingSpaceVertexEquiv _ _ z).edge
  obtain ⟨x', hx₁, hx⟩ := HigherToposTheory.exists_pullback_vertex (F ≫ q) φ x
    (stdSimplex.obj₀Equiv.symm 0) (Quasicategories.edge_app_zero _).symm
  obtain ⟨y', hy₁, hy⟩ := HigherToposTheory.exists_pullback_vertex (F ≫ q) φ y
    (stdSimplex.obj₀Equiv.symm 1) (Quasicategories.edge_app_one _).symm
  have hfst (v : (pullback (F ≫ q) φ) _⦋0⦌) := ConcreteCategory.congr_hom
    (congr_app (baseChangeMap_fst (r := F) (q := q) rfl φ) (op ⦋0⦌)) v
  have hsnd (v : (pullback (F ≫ q) φ) _⦋0⦌) := ConcreteCategory.congr_hom
    (congr_app (HigherToposTheory.baseChangeMap_snd (r := F) (q := q) rfl φ) (op ⦋0⦌)) v
  have sq := isPullback_edge (IsPullback.of_hasPullback (F ≫ q) φ) x' y' hx₁ hy₁ hx hy z
    hφ
  have sq' := isPullback_edge (IsPullback.of_hasPullback q φ) (baseChangeMap rfl φ |>.app _ x')
    (baseChangeMap rfl φ |>.app _ y') ((hfst x').trans (congrArg (F.app (op ⦋0⦌)) hx₁))
    ((hfst y').trans (congrArg (F.app (op ⦋0⦌)) hy₁)) ((hsnd x').trans hx) ((hsnd y').trans hy)
    z hφ
  rw [rightMappingSpaceMap_comp, hc] at sq
  have key (Z : SSet.{u}) [Z.Quasicategory] (g : Z ⟶ S) [InnerFibration g] :
      (pullback g φ).Quasicategory :=
    have : InnerFibration (pullback.snd g φ) := (innerFibration_iff _).2
      (innerFibrations.of_isPullback (IsPullback.of_hasPullback g φ) (mem_innerFibrations g))
    quasicategory_of_innerFibration (pullback.snd g φ)
  have := key X (F ≫ q)
  have := key Y q
  have := rightMappingSpace_kanComplex x' y'
  have := rightMappingSpace_kanComplex ((baseChangeMap rfl φ).app (op ⦋0⦌) x')
    ((baseChangeMap (r := F) (q := q) rfl φ).app (op ⦋0⦌) y')
  exact (categoricalEquivalences_baseChangeMap_iff hc stdSimplex.isTerminalObj₀
    (SSet.comp_const _ _).symm sq sq' (m := rightMappingSpaceMap (baseChangeMap rfl φ) x' y')
    (rightMappingSpaceMap_comp_eqToHom (baseChangeMap_fst rfl φ) x' y' hx₁ hy₁
      ((hfst x').trans (congrArg (F.app (op ⦋0⦌)) hx₁))
      ((hfst y').trans (congrArg (F.app (op ⦋0⦌)) hy₁)))).1
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
        (h x' y' hx₁ hy₁ hx hy))

/-- A map over `D` between Kan complexes that are right fibrations over `D` is a homotopy
equivalence if it is an equivalence on all fibers. -/
private theorem hasSimplicialHomotopyInverse_of_fibers {A B D : SSet.{u}} [A.KanComplex]
    [B.KanComplex] {a : A ⟶ D} {b : B ⟶ D} {m : A ⟶ B} (w : m ≫ b = a)
    (ha : rightFibrations a) (hb : rightFibrations b)
    (h : ∀ z : D _⦋0⦌,
      categoricalEquivalences (baseChangeMap w (SSet.const z : (Δ[0] : SSet.{u}) ⟶ D))) :
    HasSimplicialHomotopyInverse m := by
  subst w
  rw [← HigherToposTheory.isRightFibration_iff_rightFibrations,
    HigherToposTheory.isRightFibration_iff_isCartesianFibration_and_isCartesianEdge] at ha hb
  rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan,
    ← isCategoricalEquivalence_iff_categoricalEquivalences]
  refine HigherToposTheory.categoricalEquivalence_of_cartesianFibration_vertexFibers _ _
    ha.1 hb.1 (fun e _ ↦ hb.2 _) fun z ↦ ?_
  rw [isCategoricalEquivalence_iff_categoricalEquivalences]
  exact h z

variable {C : Type u} [SmallCategory C] {r : S ⟶ nerve C} [X.Quasicategory] [Y.Quasicategory]

/-- A square is a pullback if its composite with a pullback square is a pullback. -/
private theorem exists_isPullback_left {𝒞 : Type*} [Category 𝒞] {P A A' B B' D : 𝒞} {i : A' ⟶ A}
    {m' : A' ⟶ B'} {m : A ⟶ B} {j : B' ⟶ B} (sq : IsPullback i m' m j) {c : D ⟶ B'} {d : D ⟶ B}
    (hd : c ≫ j = d) {a : P ⟶ A} {t : P ⟶ D} (sq' : IsPullback a t m d) :
    ∃ k : P ⟶ A', IsPullback k t m' c ∧ k ≫ i = a := by
  subst hd
  refine ⟨sq.lift a (t ≫ c) (by rw [sq'.w, Category.assoc]), ?_, sq.lift_fst _ _ _⟩
  exact IsPullback.of_right (by rwa [sq.lift_fst]) (sq.lift_snd _ _ _) sq

omit [X.Quasicategory] in
/-- The part over `f` of a mapping space is the fiber over `f` of the map to the mapping space of
the nerve. -/
private theorem isPullback_mappingSpaceOver {p : X ⟶ nerve C} (x y : X _⦋0⦌)
    (z : (rightMappingSpace (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)) _⦋0⦌) {M N : C} {f : M ⟶ N}
    (hz : (rightMappingSpaceVertexEquiv _ _ z).edge = ComposableArrows.mk₁ f) :
    IsPullback (mappingSpaceOver p x y f).ι (stdSimplex.isTerminalObj₀.from _)
      (rightMappingSpaceMap p x y) (SSet.const z) := by
  have hv (s : (rightMappingSpace x y) _⦋0⦌) :
      EdgeOver p (rightMappingSpaceVertexEquiv x y s) f ↔
        (rightMappingSpaceMap p x y).app _ s = z := by
    rw [← (rightMappingSpaceVertexEquiv _ _).injective.eq_iff, Edge.ext_iff, hz,
      HigherToposTheory.StrictCompositeObstruction.vertexEquiv_map]
    exact Iff.rfl
  have hc {K : SSet.{u}} (k : K _⦋0⦌) : (SSet.const z : K ⟶ _).app (op ⦋0⦌) k = z := by simp
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift s.fst
    (HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ fun t ↦ ?_))
      (fun s ↦ Subcomplex.lift_ι _ _) (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
      fun s m hm _ ↦ ?_⟩⟩
  · ext ⟨n⟩ s
    apply rightMappingSpace_nerve_map_injective (SimplexCategory.const ⦋0⦌ n 0)
    refine (ConcreteCategory.congr_hom (((mappingSpaceOver p x y f).ι ≫
      rightMappingSpaceMap p x y).naturality _) s).symm.trans (Eq.trans ?_
        (ConcreteCategory.congr_hom ((stdSimplex.isTerminalObj₀.from _ ≫
          SSet.const z).naturality _) s))
    rw [SSet.comp_const]
    exact ((hv _).1 (mem_mappingSpaceOver_zero.1 ((mappingSpaceOver p x y f : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ n 0).op s).property)).trans
        (by rw [ConcreteCategory.comp_apply, hc])
  · have e : (s.fst ≫ rightMappingSpaceMap p x y).app _ t = (s.snd ≫ SSet.const z).app _ t := by
      rw [s.condition]
    rw [SSet.comp_const] at e
    exact (hv (s.fst.app _ t)).2 (e.trans (hc t))
  · rw [← cancel_mono (mappingSpaceOver p x y f).ι, hm, Subcomplex.lift_ι]

/-- Let `p` and `q` be inner fibrations over a simplicial set `S` with a map to `N(C)`, and `F` a
map from `p` to `q`. If the base changes of `F` along all edges over `f` are homotopy equivalences
on the mapping spaces between the objects given by `x` and `y`, then `F` is a homotopy equivalence
on the part over `f` of the mapping space from `x` to `y`. -/
theorem hasSimplicialHomotopyInverse_mappingSpaceOverMap_of_edges [InnerFibration p]
    [InnerFibration q] (w : F ≫ q = p) (w' : F ≫ q ≫ r = p ≫ r)
    (x y : X _⦋0⦌) {M N : C} (f : M ⟶ N)
    (h : ∀ (φ : (Δ[1] : SSet.{u}) ⟶ S) (x' y' : (pullback p φ) _⦋0⦌),
      φ ≫ r = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) →
      (pullback.fst p φ).app _ x' = x → (pullback.fst p φ).app _ y' = y →
      (pullback.snd p φ).app _ x' = stdSimplex.obj₀Equiv.symm 0 →
      (pullback.snd p φ).app _ y' = stdSimplex.obj₀Equiv.symm 1 →
      HasSimplicialHomotopyInverse (rightMappingSpaceMap (baseChangeMap w φ) x' y')) :
    HasSimplicialHomotopyInverse (mappingSpaceOverMap w' x y f) := by
  subst w
  have sqX := isPullback_mappingSpaceOverMap (F := F ≫ q) (q := r) rfl x y f
  have sqY := isPullback_mappingSpaceOverMap (F := q) (q := r) rfl (F.app _ x) (F.app _ y) f
  have hc : mappingSpaceOverMap w' x y f ≫ mappingSpaceOverMap (F := q) (q := r) rfl _ _ f =
      mappingSpaceOverMap (F := F ≫ q) (q := r) rfl x y f :=
    mappingSpaceOverMap_comp w' rfl x y f
  refine hasSimplicialHomotopyInverse_of_fibers hc
    (rightFibrations.of_isPullback sqX (rightFibrations_rightMappingSpaceMap _ _ _))
    (rightFibrations.of_isPullback sqY (rightFibrations_rightMappingSpaceMap _ _ _)) fun z ↦ ?_
  have hz : SSet.const z ≫ (mappingSpaceOver r _ _ f).ι =
      (SSet.const z.val : (Δ[0] : SSet.{u}) ⟶ _) :=
    SSet.const_comp _ _
  have h' := categoricalEquivalences_baseChangeMap_edge x y (rightMappingSpaceMap_comp F q x y).symm
    z.val (Equiv.apply_symm_apply _ _) fun x' y' ↦ h _ x' y' (by
      have h₀ := mem_mappingSpaceOver_zero.1 z.property
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact h₀.trans (Equiv.apply_symm_apply _ _).symm)
  have sq := IsPullback.of_hasPullback (rightMappingSpaceMap (F ≫ q) x y)
    (SSet.const z.val : (Δ[0] : SSet.{u}) ⟶ _)
  have sq' := IsPullback.of_hasPullback (rightMappingSpaceMap q (F.app _ x) (F.app _ y))
    (SSet.const z.val : (Δ[0] : SSet.{u}) ⟶ _)
  obtain ⟨k, hk, hk'⟩ := exists_isPullback_left sqX hz sq
  obtain ⟨l, hl, hl'⟩ := exists_isPullback_left sqY hz sq'
  rw [stdSimplex.isTerminalObj₀.hom_ext (pullback.snd _ _) (stdSimplex.isTerminalObj₀.from _)]
    at hk hl
  refine (categoricalEquivalences_baseChangeMap_iff hc stdSimplex.isTerminalObj₀
    (SSet.comp_const _ _).symm hk hl ?_).1 h'
  rw [← cancel_mono (mappingSpaceOver (q ≫ r) _ _ f).ι, Category.assoc, Category.assoc,
    mappingSpaceOverMap_ι, hl', reassoc_of% hk', baseChangeMap_fst]

/-- A map over the nerve of a category is a homotopy equivalence on a mapping space if it is one on
the parts over all morphisms. -/
theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_parts {p : X ⟶ nerve C}
    {q : Y ⟶ nerve C} (w : F ≫ q = p) {x y : X _⦋0⦌}
    (h : ∀ (M N : C) (f : M ⟶ N), p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M →
      p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N →
      HasSimplicialHomotopyInverse (mappingSpaceOverMap w x y f)) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap F x y) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  have kan {Z : SSet.{u}} [Z.Quasicategory] (a b : Z _⦋0⦌) : (rightMappingSpace a b).KanComplex :=
    rightMappingSpace_kanComplex a b
  subst w
  have hc := (rightMappingSpaceMap_comp F q x y).symm
  refine hasSimplicialHomotopyInverse_of_fibers hc
    (rightFibrations_rightMappingSpaceMap _ _ _) (rightFibrations_rightMappingSpaceMap _ _ _)
    fun z ↦ ?_
  obtain ⟨M, hM⟩ := ComposableArrows.mk₀_surjective ((F ≫ q).app (op ⦋0⦌) x)
  obtain ⟨N, hN⟩ := ComposableArrows.mk₀_surjective ((F ≫ q).app (op ⦋0⦌) y)
  obtain ⟨f, hf⟩ := exists_edgeOver (p := 𝟙 (nerve C)) (rightMappingSpaceVertexEquiv _ _ z) hM hN
  have sq := isPullback_mappingSpaceOver (p := F ≫ q) x y z hf
  have sq' := isPullback_mappingSpaceOver (p := q) (F.app _ x) (F.app _ y) z hf
  have hm := mappingSpaceOverMap_ι (F := F) (q := q) rfl x y f
  have h' := (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 (h M N f hM hN)
  have ht : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const z := (SSet.comp_const _ _).symm
  exact (categoricalEquivalences_baseChangeMap_iff hc stdSimplex.isTerminalObj₀ ht sq sq' hm).1 h'

end HigherAlgebra.Quasicategory
