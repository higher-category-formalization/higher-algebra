module

public import HigherAlgebra.Quasicategories.Triangles
public import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
public import HigherToposTheory.Chapter6.CatInfinityLexCocone
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
-- Uses the private theorems `joinEdge_cases` and `mixedEdge_restrict` on the edges of a join.
import all HigherToposTheory.Chapter6.CatInfinityLexCocone

/-!
# Colimits in a subcategory and in the ambient category

Let `i : A ⟶ B` be the inclusion of a subcategory of an ∞-category: `i` is a monomorphism, and a map
to `B` factors through `i` if its restrictions to all edges do (`IsEdgeDeterminedSubcomplex`). Let
`q` be a colimit cone in `A`, `c` a colimit cone in `B` on the same diagram, and `F` the map from
the point of `c` to the image of the point of `q`. We compare maps out of the two points:

* let `g` be a map from the point of `c` to an object of `A` such that the composites of `g` with
  the legs of `c` lie in `A`; then `g` is the composite of `F` with a map in `A`
  (`exists_isTriangle_of_legs`);
* two maps in `A` out of the point of `q` are homotopic in `A` if their composites with `F` are
  homotopic in `B` (`isTriangle_const_of_isTriangle`).

The cones on `p : J ⟶ A` are the vertices of `A_{p/}`. A family of cones in `B_{p/}` lies in
`A_{p/}` if its legs and its points do. Both statements follow, because the two colimit cones are
initial vertices of `A_{p/}` and `B_{p/}`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory HomotopyCategory
open HigherAlgebra.Quasicategories HigherAlgebra.Quasicategory HigherToposTheory.FiniteLimitColimit
open LeanFormalizations.Quasicategories (IsInitial)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Limits

/-- A map to `B` factors through a monomorphism `i : A ⟶ B` if and only if its range is contained in
the range of `i`. -/
public theorem exists_comp_eq_iff_range_le {A B T : SSet.{u}} (i : A ⟶ B) [Mono i] (f : T ⟶ B) :
    (∃ f', f' ≫ i = f) ↔ Subcomplex.range f ≤ Subcomplex.range i := by
  refine ⟨?_, fun h ↦ ⟨Subcomplex.lift f h ≫ inv (Subcomplex.toRange i), ?_⟩⟩
  · rintro ⟨f', rfl⟩ n _ ⟨x, rfl⟩
    exact ⟨f'.app n x, rfl⟩
  · have h' : inv (Subcomplex.toRange i) ≫ i = (Subcomplex.range i).ι := by
      rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
    rw [Category.assoc, h', Subcomplex.lift_ι]

/-! ### Edges out of an initial vertex -/

/-- The ends of an arrow in terms of the two inclusions of the point into the interval. -/
public theorem isArrow_iff {X : SSet.{u}} {f : (Δ[1] : SSet.{u}) ⟶ X} {x y : X _⦋0⦌} :
    IsArrow f x y ↔ stdSimplex.δ (1 : Fin 2) ≫ f = SSet.const x ∧
      stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const y := by
  rw [stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.const_comp]
  have h {a b : X _⦋0⦌} : (SSet.const a : Δ[0] ⟶ X) = SSet.const b ↔ a = b :=
    ⟨fun h ↦ by simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h,
      congrArg _⟩
  rw [h, h]
  rfl

/-- Edges from an initial vertex form a triangle with every edge between their ends. -/
theorem isTriangle_of_isInitial {X : SSet.{u}} [X.Quasicategory] {x y z : X _⦋0⦌}
    (hx : IsInitial X x) {a b c : (Δ[1] : SSet.{u}) ⟶ X} (ha : IsArrow a x y) (hb : IsArrow b y z)
    (hc : IsArrow c x z) : IsTriangle a b c := by
  obtain ⟨a, rfl⟩ := ha.exists_edge
  obtain ⟨b, rfl⟩ := hb.exists_edge
  obtain ⟨c, rfl⟩ := hc.exists_edge
  obtain ⟨h⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hx).isInitial_homotopyCategory
  exact isTriangle_iff_homMk.2 (h.hom_ext _ _)

/-- There is an arrow from an initial vertex to every vertex. -/
theorem exists_isArrow_of_isInitial {X : SSet.{u}} {x : X _⦋0⦌} (hx : IsInitial X x)
    (y : X _⦋0⦌) : ∃ a, IsArrow a x y := by
  obtain ⟨e, h₁, h₀⟩ := hx.exists_hom y
  exact ⟨_, isArrow_edge ⟨e, h₁, h₀⟩⟩

/-- Two composites of an edge with edges that have a common composite with it are homotopic. -/
theorem isTriangle_const_of_common {X : SSet.{u}} [X.Quasicategory] {x y z : X _⦋0⦌}
    {a b b' g n n' : (Δ[1] : SSet.{u}) ⟶ X} (ha : IsArrow a x y) (hb : IsArrow b y z)
    (hb' : IsArrow b' y z) (h : IsTriangle a b g) (h' : IsTriangle a b' g)
    (hn : IsTriangle a b n) (hn' : IsTriangle a b' n') : IsTriangle n (SSet.const z) n' := by
  obtain ⟨g, rfl⟩ := (h.isArrow_comp ha hb).exists_edge
  obtain ⟨n, rfl⟩ := (hn.isArrow_comp ha hb).exists_edge
  obtain ⟨n', rfl⟩ := (hn'.isArrow_comp ha hb').exists_edge
  obtain ⟨a, rfl⟩ := ha.exists_edge
  obtain ⟨b, rfl⟩ := hb.exists_edge
  obtain ⟨b', rfl⟩ := hb'.exists_edge
  rw [← yonedaEquiv_symm_id_edge]
  rw [isTriangle_iff_homMk] at h h' hn hn' ⊢
  rw [homMk_id, Category.comp_id, ← hn, h, ← h', hn']

/-- In a left fibration, a triangle of the base lifts to a triangle with two prescribed edges out of
its initial vertex. -/
theorem exists_isTriangle_lift {X S : SSet.{u}} {r : X ⟶ S} (hr : IsLeftFibration r)
    {x y z : X _⦋0⦌} {a c : (Δ[1] : SSet.{u}) ⟶ X} (ha : IsArrow a x y) (hc : IsArrow c x z)
    {b : (Δ[1] : SSet.{u}) ⟶ S} (h : IsTriangle (a ≫ r) b (c ≫ r)) :
    ∃ b', IsArrow b' y z ∧ b' ≫ r = b ∧ IsTriangle a b' c := by
  obtain ⟨a, rfl⟩ := ha.exists_edge
  obtain ⟨c, rfl⟩ := hc.exists_edge
  obtain ⟨_, _, _, a', b, c', ha', rfl, hc', ⟨τ⟩⟩ := h.exists_edges
  have hEdge {y : X _⦋0⦌} {e : Edge x y} {y' z' : S _⦋0⦌} {e' : Edge y' z'}
      (h : SSet.yonedaEquiv.symm e'.edge = SSet.yonedaEquiv.symm e.edge ≫ r) :
      r.app (op ⦋1⦌) e.edge = e'.edge := by
    rw [SSet.yonedaEquiv_symm_comp] at h
    exact (SSet.yonedaEquiv.symm.injective h).symm
  obtain ⟨b', hb', hτ⟩ := exists_edge_of_compStruct
    ((isCocartesianEdge_iff_hasLift_firstOuterHorn r _).2 fun n _ _ sq _ ↦
      (hr (0 + n + 1) 0 (Fin.last_pos)).sq_hasLift sq) c τ (hEdge ha') (hEdge hc')
  exact ⟨_, isArrow_edge b', by rw [SSet.yonedaEquiv_symm_comp, hb'],
    isTriangle_iff_nonempty_compStruct.2 hτ⟩

/-! ### Cones in a subcategory -/

section Cones

variable {A B J T X : SSet.{u}} {p : J ⟶ X} {i : A ⟶ B}

/-- The cone given by a vertex of `X_{p/}`. -/
noncomputable abbrev cone (v : (simplicialUndercategory p) _⦋0⦌) : simplicialRightCone J ⟶ X :=
  (simplicialUndercategoryVertexEquiv p v).val

/-- A family of cones in `B` on a diagram in `A` is a family of cones in `A` if the family of cone
points and the legs of all cones lie in `A`. -/
theorem exists_comp_postcomp [Mono i]
    (hi : IsEdgeDeterminedSubcomplex (Subcomplex.range i)) (p : J ⟶ A)
    (f : T ⟶ simplicialUndercategory (p ≫ i))
    (hf : ∃ a, a ≫ i = f ≫ simplicialUndercategoryProjection (p ≫ i))
    (hLegs : ∀ (v : (Δ[0] : SSet.{u}) ⟶ T) (j : (Δ[0] : SSet.{u}) ⟶ J),
      ∃ k, k ≫ i = coconeLeg (cone (SSet.yonedaEquiv (v ≫ f))) j) :
    ∃ g, g ≫ simplicialUndercategoryPostcomp p i = f := by
  obtain ⟨a, ha⟩ := hf
  let b := simplicialUndercategoryHomEquiv (p ≫ i) T f
  obtain ⟨b', hb'⟩ := (exists_comp_eq_iff_range_le i b.val).2 <| hi _ fun e ↦
      (exists_comp_eq_iff_range_le i _).1 <| by
    rcases joinEdge_cases e with ⟨j, rfl⟩ | ⟨v, rfl⟩ | ⟨j, v, rfl⟩
    · exact ⟨j ≫ p, by rw [Category.assoc, Category.assoc, b.property]⟩
    · exact ⟨v ≫ a, by
        rw [Category.assoc, Category.assoc, ha, simplicialUndercategoryProjection_homEquiv]⟩
    · obtain ⟨k, hk⟩ := hLegs v j
      refine ⟨k, hk.trans ?_⟩
      rw [mixedEdge_restrict, cone, simplicialUndercategoryVertexEquiv_apply_val,
        Equiv.symm_apply_apply]
      exact congrArg (coconeLeg · j) (simplicialUndercategoryHomEquiv_naturality (p ≫ i) v f)
  refine ⟨(simplicialUndercategoryHomEquiv p T).symm ⟨b', (cancel_mono i).1 ?_⟩,
    (simplicialUndercategoryHomEquiv (p ≫ i) T).injective (Subtype.ext ?_)⟩
  · rw [Category.assoc, hb', b.property]
  · rw [simplicialUndercategoryHomEquiv_postcomp, Equiv.apply_symm_apply]
    exact hb'

/-- The legs of the image of a cone are the images of its legs. -/
public theorem coconeLeg_comp (c : simplicialRightCone J ⟶ X) (f : X ⟶ B)
    (j : (Δ[0] : SSet.{u}) ⟶ J) : coconeLeg (c ≫ f) j = coconeLeg c j ≫ f := by
  unfold coconeLeg
  rw [Category.assoc]
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm

theorem inl_interval (t : simplicialJoin J (Δ[1] : SSet.{u}) ⟶ X) (k : Fin 2) :
    simplicialRightConeDiagram.app J ≫ joinIntervalConeInclusion J k ≫ t =
      simplicialJoinInl J Δ[1] ≫ t :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t)
    (HigherToposTheory.simplicialJoinInl_naturality (𝟙 J) (stdSimplex.δ k.rev)))

theorem exists_cone_eq {c : simplicialRightCone J ⟶ X}
    (hc : simplicialRightConeDiagram.app J ≫ c = p) :
    ∃ v : (simplicialUndercategory p) _⦋0⦌, cone v = c :=
  ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hc⟩,
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩

/-- An interval of cones on `p` is an edge of `X_{p/}`. -/
theorem exists_isArrow_cone (t : simplicialJoin J (Δ[1] : SSet.{u}) ⟶ X)
    {v w : (simplicialUndercategory p) _⦋0⦌} (hv : joinIntervalConeInclusion J 0 ≫ t = cone v)
    (hw : joinIntervalConeInclusion J 1 ≫ t = cone w) :
    ∃ e, IsArrow e v w ∧
      e ≫ simplicialUndercategoryProjection p = simplicialJoinInr J Δ[1] ≫ t := by
  have h : simplicialJoinInl J Δ[1] ≫ t = p :=
    (inl_interval t 0).symm.trans ((congrArg (simplicialRightConeDiagram.app J ≫ ·) hv).trans
      (simplicialUndercategoryVertexEquiv p v).property)
  have hEnd {k : (Δ[0] : SSet.{u}) ⟶ Δ[1]} {x : (simplicialUndercategory p) _⦋0⦌}
      (hx : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 J ×ₘ k) ≫ t =
        cone x) : k ≫ (simplicialUndercategoryHomEquiv p Δ[1]).symm ⟨t, h⟩ = SSet.const x := by
    apply (simplicialUndercategoryHomEquiv p Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply,
      ← SSet.yonedaEquiv_symm_zero]
    exact hx.trans (simplicialUndercategoryVertexEquiv_apply_val p x)
  refine ⟨(simplicialUndercategoryHomEquiv p Δ[1]).symm ⟨t, h⟩,
    isArrow_iff.2 ⟨hEnd hv, hEnd hw⟩, ?_⟩
  rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]

/-- A vertex of `X_{p/}` lies over the point of its cone. -/
theorem const_projection_app (v : (simplicialUndercategory p) _⦋0⦌) :
    SSet.const ((simplicialUndercategoryProjection p).app _ v) =
      simplicialRightConePoint.app J ≫ cone v := by
  rw [cone, simplicialUndercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero]
  exact (SSet.const_comp _ _).symm.trans (simplicialUndercategoryProjection_homEquiv p _)

/-- Every edge out of the point of a cone lifts to an interval of cones. -/
theorem exists_interval [X.Quasicategory] (v : (simplicialUndercategory p) _⦋0⦌) {y : X _⦋0⦌}
    {g : (Δ[1] : SSet.{u}) ⟶ X}
    (hg : IsArrow g ((simplicialUndercategoryProjection p).app _ v) y) :
    ∃ (w : (simplicialUndercategory p) _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory p),
      IsArrow e v w ∧ e ≫ simplicialUndercategoryProjection p = g ∧
      ∃ t, joinIntervalConeInclusion J 0 ≫ t = cone v ∧
        joinIntervalConeInclusion J 1 ≫ t = cone w ∧ simplicialJoinInr J Δ[1] ≫ t = g := by
  obtain ⟨t, h₀, hg'⟩ := exists_coconeInterval (cone v) g
    ((isArrow_iff.1 hg).1.trans (const_projection_app v))
  obtain ⟨w, hw⟩ := exists_cone_eq ((inl_interval t 1).trans ((inl_interval t 0).symm.trans
    ((congrArg (simplicialRightConeDiagram.app J ≫ ·) h₀).trans
      (simplicialUndercategoryVertexEquiv p v).property)))
  obtain ⟨e, he, heg⟩ := exists_isArrow_cone t h₀ hw.symm
  exact ⟨w, e, he, heg.trans hg', t, h₀, hw.symm, hg'⟩

theorem postcomp_projection (p : J ⟶ A) (i : A ⟶ B) :
    simplicialUndercategoryPostcomp p i ≫ simplicialUndercategoryProjection (p ≫ i) =
      simplicialUndercategoryProjection p ≫ i := by
  have h := simplicialUndercategoryProjection_homEquiv (p ≫ i)
    (𝟙 _ ≫ simplicialUndercategoryPostcomp p i)
  rw [simplicialUndercategoryHomEquiv_postcomp, ← Category.assoc,
    ← simplicialUndercategoryProjection_homEquiv, Category.id_comp, Category.id_comp] at h
  exact h

theorem cone_postcomp {p : J ⟶ A} (i : A ⟶ B) (v : (simplicialUndercategory p) _⦋0⦌) :
    cone ((simplicialUndercategoryPostcomp p i).app _ v) = cone v ≫ i :=
  simplicialUndercategoryVertexEquiv_postcomp p i v

theorem isInitial_of_isColimitDiagram {v : (simplicialUndercategory p) _⦋0⦌}
    (h : IsColimitDiagram (cone v)) : IsInitial _ v :=
  (isInfinityColimit_iff_isColimitDiagram p v).2 h

end Cones

/-- A colimit cone has an interval of cones to every cone on the same diagram. -/
public theorem exists_interval_of_isColimitDiagram {J X : SSet.{u}}
    {c d : simplicialRightCone J ⟶ X} (hc : IsColimitDiagram c)
    (h : simplicialRightConeDiagram.app J ≫ d = simplicialRightConeDiagram.app J ≫ c) :
    ∃ t, joinIntervalConeInclusion J 0 ≫ t = c ∧ joinIntervalConeInclusion J 1 ≫ t = d := by
  obtain ⟨v, hv⟩ := exists_cone_eq (c := c) rfl
  obtain ⟨w, hw⟩ := exists_cone_eq h
  obtain ⟨e, he⟩ := exists_isArrow_of_isInitial
    (isInitial_of_isColimitDiagram (v := v) (by rwa [hv])) w
  have hEnd (k : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (x) (hx : k ≫ e = SSet.const x) :=
    (simplicialUndercategoryHomEquiv_naturality _ k e).symm.trans ((congrArg
      (fun v ↦ (simplicialUndercategoryHomEquiv _ _ v).val)
        (hx.trans (SSet.yonedaEquiv_symm_zero x).symm)).trans
        (simplicialUndercategoryVertexEquiv_apply_val _ x).symm)
  exact ⟨_, (hEnd _ v (isArrow_iff.1 he).1).trans hv, (hEnd _ w (isArrow_iff.1 he).2).trans hw⟩

/-! ### Maps from a colimit -/

section Main

variable {A B J : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {i : A ⟶ B}
  {c : simplicialRightCone J ⟶ B} {q : simplicialRightCone J ⟶ A}
  {t : simplicialJoin J (Δ[1] : SSet.{u}) ⟶ B}

omit [A.Quasicategory] [B.Quasicategory] in
/-- The data of the theorem, as vertices and an edge of `A_{p/}` and `B_{p/}`. -/
theorem exists_undercategoryEdge (hc : IsColimitDiagram c) (hq : IsColimitDiagram q)
    (ht₀ : joinIntervalConeInclusion J 0 ≫ t = c)
    (ht₁ : joinIntervalConeInclusion J 1 ≫ t = q ≫ i) :
    ∃ (p : J ⟶ A) (v : (simplicialUndercategory p) _⦋0⦌)
      (w : (simplicialUndercategory (p ≫ i)) _⦋0⦌)
      (e : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (p ≫ i)), cone v = q ∧ cone w = c ∧
      IsInitial _ v ∧ IsInitial _ w ∧
      IsArrow e w ((simplicialUndercategoryPostcomp p i).app _ v) ∧
      e ≫ simplicialUndercategoryProjection (p ≫ i) = simplicialJoinInr J Δ[1] ≫ t := by
  obtain ⟨v, hv⟩ := exists_cone_eq (c := q) rfl
  have h := (inl_interval t 0).trans (inl_interval t 1).symm
  rw [ht₀, ht₁] at h
  obtain ⟨w, hw⟩ := exists_cone_eq (h.trans (Category.assoc _ q i).symm)
  obtain ⟨e, he, h⟩ := exists_isArrow_cone t (ht₀.trans hw.symm)
    (ht₁.trans ((cone_postcomp i v).trans (congrArg (· ≫ i) hv)).symm)
  exact ⟨_, v, w, e, hv, hw, isInitial_of_isColimitDiagram (by rwa [hv]),
    isInitial_of_isColimitDiagram (hw ▸ hc), he, h⟩

omit [A.Quasicategory] in
/-- Let `g` be a map from the colimit in `B` to an object of `A` whose composites with the legs of
the colimit cone lie in `A`. Then `g` is the composite of the comparison map with a map in `A`. -/
public theorem exists_isTriangle_of_legs [Mono i]
    (hi : IsEdgeDeterminedSubcomplex (Subcomplex.range i)) (hc : IsColimitDiagram c)
    (hq : IsColimitDiagram q) (ht₀ : joinIntervalConeInclusion J 0 ≫ t = c)
    (ht₁ : joinIntervalConeInclusion J 1 ≫ t = q ≫ i) {x : A _⦋0⦌}
    {g : (Δ[1] : SSet.{u}) ⟶ B}
    (hg₀ : stdSimplex.δ (1 : Fin 2) ≫ g = simplicialRightConePoint.app J ≫ c)
    (hg₁ : stdSimplex.δ (0 : Fin 2) ≫ g = SSet.const (i.app _ x))
    (hLegs : ∀ j k, IsTriangle (coconeLeg c j) g k → ∃ k', k' ≫ i = k) :
    ∃ h : (Δ[1] : SSet.{u}) ⟶ A,
      stdSimplex.δ (1 : Fin 2) ≫ h = simplicialRightConePoint.app J ≫ q ∧
      stdSimplex.δ (0 : Fin 2) ≫ h = SSet.const x ∧
      IsTriangle (simplicialJoinInr J Δ[1] ≫ t) (h ≫ i) g := by
  obtain ⟨p, v, w, e, rfl, rfl, hv, hw, he, heF⟩ := exists_undercategoryEdge hc hq ht₀ ht₁
  have := quasicategory_simplicialUndercategory (p ≫ i)
  obtain ⟨d, e', he', heg, s, hs₀, hs₁, hsg⟩ := exists_interval w
    (isArrow_iff.2 ⟨hg₀.trans (const_projection_app w).symm, hg₁⟩)
  have hd : (SSet.const d : Δ[0] ⟶ _) ≫ simplicialUndercategoryProjection (p ≫ i) =
      SSet.const (i.app _ x) := by
    rw [← (isArrow_iff.1 he').2, Category.assoc, heg, hg₁]
  obtain ⟨z, hz⟩ := exists_comp_postcomp hi p (SSet.const d)
    ⟨SSet.const x, (SSet.const_comp _ _).trans hd.symm⟩ fun k j ↦ by
      obtain rfl : k = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [Category.id_comp, SSet.yonedaEquiv_const, ← hs₁]
      obtain ⟨σ, h₂, h₀, h₁⟩ := exists_coconeLegTriangle s j
      exact hLegs j _ ⟨σ, h₂.trans (hs₀ ▸ rfl), h₀.trans hsg, h₁⟩
  obtain ⟨z, rfl⟩ : ∃ y, SSet.const y = z :=
    ⟨SSet.yonedaEquiv z, SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)⟩
  obtain ⟨k, hk⟩ := exists_isArrow_of_isInitial hv z
  have hk' := isArrow_iff.1 (hk.map (simplicialUndercategoryProjection p))
  have hz' : (simplicialUndercategoryPostcomp p i).app _ z = d := by
    simpa only [SSet.const_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hz
  refine ⟨k ≫ simplicialUndercategoryProjection p, hk'.1.trans (const_projection_app v),
    hk'.2.trans ((cancel_mono i).1 ?_), ?_⟩
  · rw [SSet.const_comp, SSet.const_comp, ← hd, ← hz, SSet.const_comp, SSet.const_comp]
    exact congrArg (fun f ↦ SSet.const (f.app _ z)) (postcomp_projection p i).symm
  · have h := (isTriangle_of_isInitial hw he (hk.map (simplicialUndercategoryPostcomp p i))
      (hz' ▸ he')).map (simplicialUndercategoryProjection (p ≫ i))
    rwa [heF, heg, Category.assoc, postcomp_projection, ← Category.assoc] at h

/-- Two maps out of the colimit in the subcategory are homotopic in the subcategory if their
composites with the comparison map are homotopic in the ambient category. -/
public theorem isTriangle_const_of_isTriangle [Mono i]
    (hi : IsEdgeDeterminedSubcomplex (Subcomplex.range i))
    (hc : IsColimitDiagram c) (hq : IsColimitDiagram q)
    (ht₀ : joinIntervalConeInclusion J 0 ≫ t = c)
    (ht₁ : joinIntervalConeInclusion J 1 ≫ t = q ≫ i) {x : A _⦋0⦌}
    {h h' : (Δ[1] : SSet.{u}) ⟶ A}
    (hh₀ : stdSimplex.δ (1 : Fin 2) ≫ h = simplicialRightConePoint.app J ≫ q)
    (hh₁ : stdSimplex.δ (0 : Fin 2) ≫ h = SSet.const x)
    (hh₀' : stdSimplex.δ (1 : Fin 2) ≫ h' = simplicialRightConePoint.app J ≫ q)
    (hh₁' : stdSimplex.δ (0 : Fin 2) ≫ h' = SSet.const x) {g : (Δ[1] : SSet.{u}) ⟶ B}
    (H : IsTriangle (simplicialJoinInr J Δ[1] ≫ t) (h ≫ i) g)
    (H' : IsTriangle (simplicialJoinInr J Δ[1] ≫ t) (h' ≫ i) g) :
    IsTriangle h (SSet.const x) h' := by
  obtain ⟨p, v, w, e, rfl, rfl, hv, hw, he, heF⟩ := exists_undercategoryEdge hc hq ht₀ ht₁
  have := quasicategory_simplicialUndercategory p
  have := quasicategory_simplicialUndercategory (p ≫ i)
  have hL (f) (h₀ : stdSimplex.δ (1 : Fin 2) ≫ f = simplicialRightConePoint.app J ≫ cone v)
      (h₁ : stdSimplex.δ (0 : Fin 2) ≫ f = SSet.const x) :=
    isArrow_iff.2 ⟨h₀.trans (const_projection_app v).symm, h₁⟩
  obtain ⟨z, k, hk, rfl, -⟩ := exists_interval v (hL h hh₀ hh₁)
  obtain ⟨z', k', hk', rfl, -⟩ := exists_interval v (hL h' hh₀' hh₁')
  obtain ⟨m, hm⟩ := exists_isArrow_of_isInitial hw ((simplicialUndercategoryPostcomp p i).app _ z)
  obtain ⟨m', hm'⟩ :=
    exists_isArrow_of_isInitial hw ((simplicialUndercategoryPostcomp p i).app _ z')
  have hT {z k m} (hk : IsArrow k v z)
      (hm : IsArrow m w ((simplicialUndercategoryPostcomp p i).app _ z)) :=
    (isTriangle_of_isInitial hw he (hk.map (simplicialUndercategoryPostcomp p i)) hm).map
      (simplicialUndercategoryProjection (p ≫ i))
  have hArr {k : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory p}
      (h₁ : stdSimplex.δ (0 : Fin 2) ≫ k ≫ simplicialUndercategoryProjection p = SSet.const x)
      (hk : ∃ z, IsArrow k v z) : IsArrow
        ((k ≫ simplicialUndercategoryPostcomp p i) ≫ simplicialUndercategoryProjection (p ≫ i))
        ((simplicialUndercategoryProjection (p ≫ i)).app _
          ((simplicialUndercategoryPostcomp p i).app _ v)) (i.app _ x) := by
    obtain ⟨z, hz⟩ := hk
    refine isArrow_iff.2 ⟨(isArrow_iff.1 ((hz.map _).map _)).1, ?_⟩
    rw [Category.assoc, postcomp_projection, ← Category.assoc, ← Category.assoc,
      Category.assoc _ k, h₁, SSet.const_comp]
  have hAssoc (k : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory p) :
      (k ≫ simplicialUndercategoryPostcomp p i) ≫ simplicialUndercategoryProjection (p ≫ i) =
        (k ≫ simplicialUndercategoryProjection p) ≫ i := by
    rw [Category.assoc, postcomp_projection, Category.assoc]
  rw [← hAssoc, ← heF] at H H'
  obtain ⟨a, ha, hax, ht⟩ := exists_isTriangle_lift
    (isLeftFibration_simplicialUndercategoryProjection (p ≫ i)) hm hm'
    (isTriangle_const_of_common (he.map _) (hArr hh₁ ⟨z, hk⟩) (hArr hh₁' ⟨z', hk'⟩) H H'
      (hT hk hm) (hT hk' hm'))
  obtain ⟨a, rfl⟩ := exists_comp_postcomp hi p a
    ⟨SSet.const x, (SSet.const_comp _ _).trans hax.symm⟩ fun s j ↦ by
      have hs : ∃ y, SSet.yonedaEquiv (s ≫ a) = (simplicialUndercategoryPostcomp p i).app _ y := by
        rw [SSet.yonedaEquiv_comp]
        obtain ⟨k, hk⟩ := stdSimplex.obj₀Equiv.symm.surjective (SSet.yonedaEquiv s)
        rw [← hk]
        fin_cases k
        exacts [⟨z, ha.1⟩, ⟨z', ha.2⟩]
      obtain ⟨y, hy⟩ := hs
      exact ⟨coconeLeg (cone y) j, by rw [hy, cone_postcomp, coconeLeg_comp]⟩
  have hInj : Function.Injective ((simplicialUndercategoryPostcomp p i).app (op ⦋0⦌)) :=
    fun y y' hy ↦ (simplicialUndercategoryVertexEquiv p).injective (Subtype.ext ((cancel_mono i).1
      ((cone_postcomp i y).symm.trans ((congrArg cone hy).trans (cone_postcomp i y')))))
  have h := (isTriangle_of_isInitial hv hk ⟨hInj ha.1, hInj ha.2⟩ hk').map
    (simplicialUndercategoryProjection p)
  rwa [show a ≫ simplicialUndercategoryProjection p = SSet.const x from (cancel_mono i).1 (by
    rw [← hAssoc, hax, SSet.const_comp])] at h

end Main

end HigherAlgebra.Limits
