module

public import HigherAlgebra.MarkedSimplicialSet.PatternAnodyne
public import HigherAlgebra.MarkedSimplicialSet.PatternHomotopies
import HigherAlgebra.Fibrations.CocartesianEdgesOverComposite
import HigherAlgebra.MarkedSimplicialSet.MarkedFibrations
-- The lifting conditions `HasPatternLifts` for the generating maps, and the lemmas on triangles and
-- edges that go with them, are private in this file.
import all HigherAlgebra.MarkedSimplicialSet.PatternLifting

/-!
# Maps with the right lifting property for pattern-anodyne maps

Let `MS`, `T` and `p` be a categorical pattern on a quasicategory `S`. We study maps `F : X ⟶ Y` of
marked simplicial sets over `S` with the right lifting property for the pattern-anodyne maps, where
`Y` is local for these maps.

## Main results

* `patternAnodyne_rlp_iff_overTarget`: `F` has the right lifting property if and only if `X`, as an
  object over `Y`, is local for the pattern on `Y` that is induced by the pattern on `S`.
* `patternAnodyne_rlp_iff`: if `MS` contains the equivalences and `T` contains the 2-simplices whose
  first edge is an equivalence, then `F` has the right lifting property if and only if `X` is local
  and `F` is a categorical fibration.
* `homotopicRel_of_patternAnodyne`: two maps to a local object that agree on the source of a
  pattern-anodyne map are homotopic relative to this map.

## Proof

The first result compares the generating maps over `S` with those over `Y`. For the second result
let `F` be a categorical fibration between local objects. We check the lifting conditions for the
generators over `Y`.

* A marked edge of `Y` with a given source differs from the image of a marked edge of `X` by an
  equivalence, which lifts along `F`.
* For outer horns and for joins we use that coCartesian edges and relative limits for `X ⟶ Y ⟶ S`
  with coCartesian image, or with a relative limit as image, are so for `X ⟶ Y`.
* A cone in `X` over `S` has an image in `Y` that is homotopic to the given cone, because both are
  relative limits. This homotopy lifts to `X`.

The last result follows from the second one for the restriction of the cotensor of a local object
with the walking isomorphism to the two endpoints.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Quasicategory HigherAlgebra.SimplicialCategory
open HigherToposTheory (IsEquivalenceEdge MarkedSSet MarkedSSetOver simplicialLeftCone
  simplicialLeftConeDiagram simplicialJoin simplicialJoinFixedRight
  lifts_mono_categoricalEquivalence_iff_innerFibration_and_liftsEquivalenceEdges)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u w

namespace HigherAlgebra.MarkedOver

noncomputable section

variable {S : SSet.{u}} {MS : Set ((Δ[1] : SSet.{u}) ⟶ S)} {T : Set ((Δ[2] : SSet.{u}) ⟶ S)}

/-! ### Objects over an object -/

section Translation

variable {X Y : MarkedOver MS} (F : X ⟶ Y)

/-- A map `F : X ⟶ Y` of marked objects makes `X` a marked object over `Y`. -/
abbrev overTarget : MarkedOver Y.obj.left.marked :=
  ⟨MarkedSSetOver.mk X.obj.left F.hom.left.hom, fun _ he ↦ F.hom.left.map_mem he⟩

/-- The structure map of `X` is `F` followed by the structure map of `Y`. -/
private theorem overTarget_w : F.hom.left.hom ≫ Y.obj.hom.hom = X.obj.hom.hom :=
  congrArg MarkedSSet.Hom.hom (Over.w F.hom)

/-- The lifting property of `F : X ⟶ Y` for a map of the form `cell j b hb`, in terms of the lifts
of `b` to `Y` that preserve marked edges, and of the object `X` over `Y`. -/
theorem hasLiftingProperty_cell_iff_overTarget [HasTerminal (MarkedOver Y.obj.left.marked)]
    {U V : MarkedSSet.{u}} (j : U ⟶ V) (b : V.obj ⟶ S) (hb : ∀ e ∈ V.marked, e ≫ b ∈ MS) :
    HasLiftingProperty (cell j b hb) F ↔
      ∀ (b' : V.obj ⟶ Y.obj.left.obj) (hb' : ∀ e ∈ V.marked, e ≫ b' ∈ Y.obj.left.marked),
        b' ≫ Y.obj.hom.hom = b →
          HasLiftingProperty (cell j b' hb') (terminal.from (overTarget F)) := by
  constructor
  · rintro H b' hb' rfl
    refine (hasLiftingProperty_cell_iff j b' hb').2 fun a ha hab ↦ ?_
    have hab : a ≫ F.hom.left.hom = j.hom ≫ b' := hab
    let a₀ : (⟨MarkedSSetOver.mk U (j.hom ≫ b' ≫ Y.obj.hom.hom), fun _ he ↦ hb _ (j.map_mem he)⟩ :
        MarkedOver MS) ⟶ X :=
      ObjectProperty.homMk (Over.homMk ⟨a, fun he ↦ ha _ he⟩ (MarkedSSet.hom_ext (by
        change a ≫ X.obj.hom.hom = j.hom ≫ b' ≫ _
        rw [← overTarget_w F, reassoc_of% hab])))
    let b₀ : (⟨MarkedSSetOver.mk V (b' ≫ Y.obj.hom.hom), hb⟩ : MarkedOver MS) ⟶ Y :=
      ObjectProperty.homMk (Over.homMk ⟨b', fun he ↦ hb' _ he⟩ rfl)
    have sq : CommSq a₀ (cell j (b' ≫ Y.obj.hom.hom) hb) F b₀ := ⟨hom_ext hab⟩
    exact ⟨sq.lift.hom.left.hom, congrArg (fun k ↦ k.hom.left.hom) sq.fac_left,
      congrArg (fun k ↦ k.hom.left.hom) sq.fac_right, fun e he ↦ sq.lift.hom.left.map_mem he⟩
  · intro H
    refine ⟨fun {a t} sq ↦ ?_⟩
    have ht : t.hom.left.hom ≫ Y.obj.hom.hom = b := congrArg MarkedSSet.Hom.hom (Over.w t.hom)
    obtain ⟨l, h₁, h₂, h₃⟩ := (hasLiftingProperty_cell_iff j _ _).1
      (H t.hom.left.hom (fun _ he ↦ t.hom.left.map_mem he) ht) a.hom.left.hom
      (fun _ he ↦ a.hom.left.map_mem he) (congrArg (fun k ↦ k.hom.left.hom) sq.w)
    have h₂ : l ≫ F.hom.left.hom = t.hom.left.hom := h₂
    exact ⟨⟨⟨ObjectProperty.homMk (Over.homMk ⟨l, fun he ↦ h₃ _ he⟩ (MarkedSSet.hom_ext (by
      change l ≫ X.obj.hom.hom = b
      rw [← overTarget_w F, reassoc_of% h₂, ht]))), hom_ext h₁, hom_ext h₂⟩⟩⟩

variable {A : Type w} {K : A → SSet.{u}} (p : ∀ α, simplicialLeftCone (K α) ⟶ S)

/-- The cones in `Y` that lie over the cones of a pattern on `S` and send all edges to marked edges.
They are the cones of the induced pattern on `Y`. -/
abbrev liftedCones (Y : MarkedSSetOver S) (β : Σ α, {q : simplicialLeftCone (K α) ⟶ Y.left.obj //
    (∀ e, e ≫ q ∈ Y.left.marked) ∧ q ≫ Y.hom.hom = p α}) :
    simplicialLeftCone (K β.1) ⟶ Y.left.obj := β.2.1

variable {p}

/-- A map `F : X ⟶ Y` has the right lifting property for the generating pattern-anodyne maps if and
only if `X` has the extension property for the generators of the induced pattern on `Y`. -/
theorem patternAnodyneGenerators_rlp_iff_overTarget [HasTerminal (MarkedOver Y.obj.left.marked)] :
    (patternAnodyneGenerators MS T p).rlp F ↔
      IsLocal (patternAnodyneGenerators Y.obj.left.marked {σ | σ ≫ Y.obj.hom.hom ∈ T}
        (liftedCones p Y.obj)) (overTarget F) := by
  have push {V : MarkedSSet.{u}} {b : V.obj ⟶ Y.obj.left.obj}
      (hb : ∀ e ∈ V.marked, e ≫ b ∈ Y.obj.left.marked) :
      ∀ e ∈ V.marked, e ≫ b ≫ Y.obj.hom.hom ∈ MS := fun e he ↦ by
    rw [← Category.assoc]
    exact Y.property _ (hb e he)
  have mem {σ : Δ[2] ⟶ Y.obj.left.obj} :
      σ ∈ ({σ | σ ≫ Y.obj.hom.hom ∈ T} : Set (Δ[2] ⟶ _)) ↔ σ ≫ Y.obj.hom.hom ∈ T := .rfl
  have cone (α : A) (b) (h : p α = b) (hb) : patternAnodyneGenerators MS T p
      (cell (MarkedSSet.sharp.map (simplicialLeftConeDiagram.app (K α))) b hb) := by
    subst h
    exact .cone α hb
  constructor
  · intro H
    have key {U V : MarkedSSet.{u}} {j : U ⟶ V} {b : V.obj ⟶ Y.obj.left.obj}
        (hb : ∀ e ∈ V.marked, e ≫ b ∈ Y.obj.left.marked)
        (h : patternAnodyneGenerators MS T p (cell j (b ≫ Y.obj.hom.hom) (push hb))) :
        HasLiftingProperty (cell j b hb) (terminal.from (overTarget F)) :=
      (hasLiftingProperty_cell_iff_overTarget F _ _ (push hb)).1 (H _ h) _ hb rfl
    rintro U V _ (⟨b, hT, hb⟩ | ⟨b, hT, hb⟩ | ⟨b, hb⟩ | ⟨α, hb⟩ | ⟨n, b, hT, hb⟩ |
      ⟨n, k, h₀, hn, b, hb⟩ | ⟨n, α, b, h, hb⟩)
    · exact key hb (.triangle _ (mem.1 hT) _)
    · exact key hb (.tetrahedron _ (fun σ ↦ Category.assoc σ b _ ▸ mem.1 (hT σ)) _)
    · exact key hb (.edge _ _)
    · exact key hb (cone α.1 _ α.2.2.2.symm _)
    · exact key hb (.outerHorn n _ (Category.assoc _ b _ ▸ mem.1 hT) _)
    · exact key hb (.innerHorn n k h₀ hn _ _)
    · exact key hb (.join n α.1 _ ((Category.assoc _ b _).symm.trans
        ((congrArg (· ≫ _) h).trans α.2.2.2)) _)
  · intro H
    let L := liftedCones p Y.obj
    rintro U V _ (⟨b, hT, hb⟩ | ⟨b, hT, hb⟩ | ⟨b, hb⟩ | ⟨α, hb⟩ | ⟨n, b, hT, hb⟩ |
      ⟨n, k, h₀, hn, b, hb⟩ | ⟨n, α, b, h, hb⟩)
    all_goals
      refine (hasLiftingProperty_cell_iff_overTarget F _ _ hb).2 fun b' hb' h' ↦ H _ ?_
    · exact .triangle _ (mem.2 (h' ▸ hT)) _
    · exact .tetrahedron _ (fun σ ↦ mem.2 (by rw [Category.assoc, h']; exact hT σ)) _
    · exact .edge _ _
    · exact .cone (p := L) ⟨α, b', fun e ↦ hb' e trivial, h'⟩ _
    · exact .outerHorn n _ (mem.2 (by rw [Category.assoc, h']; exact hT)) _
    · exact .innerHorn n k h₀ hn _ _
    · refine .join (p := L) n ⟨α, lastVertexCone (n + 1) (K α) ≫ b', fun e ↦ ?_,
        ?_⟩ _ rfl _
      · rw [← Category.assoc]
        exact hb' _ (.inl ⟨e, rfl⟩)
      · rw [Category.assoc, h', h]

/-- A map `F : X ⟶ Y` has the right lifting property for the pattern-anodyne maps if and only if `X`
is local for the pattern-anodyne maps of the induced pattern on `Y`. -/
theorem patternAnodyne_rlp_iff_overTarget [HasTerminal (MarkedOver Y.obj.left.marked)] :
    (patternAnodyne MS T p).rlp F ↔
      IsLocal (patternAnodyne Y.obj.left.marked {σ | σ ≫ Y.obj.hom.hom ∈ T}
        (liftedCones p Y.obj)) (overTarget F) := by
  rw [patternAnodyne_rlp, patternAnodyneGenerators_rlp_iff_overTarget, isLocal_patternAnodyne_iff]

end Translation

/-! ### Fibrations between local objects -/

section Local

variable [S.Quasicategory] [HasTerminal (MarkedOver MS)] {A : Type w} {K : A → SSet.{u}}
  {p : ∀ α, simplicialLeftCone (K α) ⟶ S} (hp : IsCategoricalPattern S MS T K p)
  (hM : ∀ e, IsEquivalenceEdge e → e ∈ MS)
  (hT : ∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T)

include hp hM hT

/-- The inclusion of `K α` into its cone lifts against a categorical fibration between local
objects. -/
private theorem hasLiftingProperty_cone {X Y : MarkedOver MS}
    (hX : IsLocal (patternAnodyne MS T p) X) (hY : IsLocal (patternAnodyne MS T p) Y) (F : X ⟶ Y)
    (hF : IsCategoricalFibration F.hom.left.hom) (α : A) :
    HasLiftingProperty (cell (MarkedSSet.sharp.map (simplicialLeftConeDiagram.app (K α))) (p α)
      fun e _ ↦ (hp.2.2 α).1 e) F := by
  have mX := ((isLocal_patternAnodyne_iff_hasCocartesianMarking hp X).1 hX).1
  obtain ⟨mY, lY, -⟩ := (isLocal_patternAnodyne_iff_hasCocartesianMarking hp Y).1 hY
  have := mY.1
  have hi := patternAnodyneGenerators_le _ (patternAnodyneGenerators.cone (MS := MS) (T := T) α
    fun e _ ↦ (hp.2.2 α).1 e)
  refine hasLiftingProperty_of_homotopicRel hM hp.2.1 hT mX mY F hF _
    (patternAnodyne_le_cofibrations hp.const_mem _ hi) (hX _ hi) fun u v huv ↦ ?_
  have lim (u : (⟨MarkedSSetOver.mk (MarkedSSet.sharp.obj (simplicialLeftCone (K α))) (p α),
      fun e _ ↦ (hp.2.2 α).1 e⟩ : MarkedOver MS) ⟶ Y) :
      u.hom.left.hom ≫ Y.obj.hom.hom = p α ∧
        IsRelativeLimitDiagram Y.obj.hom.hom u.hom.left.hom :=
    have h : u.hom.left.hom ≫ Y.obj.hom.hom = p α := congrArg MarkedSSet.Hom.hom (Over.w u.hom)
    ⟨h, lY α _ h ((forall_marked_iff mY (hp.2.2 α).1 (hp.2.2 α).2 h).1
      fun e ↦ u.hom.left.map_mem trivial)⟩
  obtain ⟨H, h₀, h₁, h₂, h₃⟩ := exists_homotopy_of_isRelativeLimitDiagram _ (lim u).2 (lim v).2
    (congrArg (fun k ↦ k.hom.left.hom) huv) ((lim u).1.trans (lim v).1.symm)
  rw [(lim u).1] at h₃
  obtain ⟨l, hl⟩ := exists_tensor_hom hM hp.2.1 hT mY u H h₃ h₀
  exact ⟨l, hom_ext ((congrArg (_ ≫ ·) hl).trans h₀), hom_ext ((congrArg (_ ≫ ·) hl).trans h₁),
    hom_ext ((congrArg (_ ≫ ·) hl).trans h₂)⟩

/-- If `F : X ⟶ Y` is a categorical fibration between local objects, then `X` satisfies the lifting
conditions of the induced pattern on `Y`. -/
private theorem hasPatternLifts_overTarget {X Y : MarkedOver MS}
    (hX : IsLocal (patternAnodyne MS T p) X) (hY : IsLocal (patternAnodyne MS T p) Y) (F : X ⟶ Y)
    (hF : IsCategoricalFibration F.hom.left.hom) :
    HasPatternLifts Y.obj.left.marked {σ | σ ≫ Y.obj.hom.hom ∈ T} (liftedCones p Y.obj)
      (overTarget F).obj := by
  have HX := (isLocal_patternAnodyne_iff_hasPatternLifts hp X).1 hX
  obtain ⟨mX, lX, -⟩ := (isLocal_patternAnodyne_iff_hasCocartesianMarking hp X).1 hX
  obtain ⟨mY, lY, -⟩ := (isLocal_patternAnodyne_iff_hasCocartesianMarking hp Y).1 hY
  have := mY.1
  have : Y.obj.left.obj.Quasicategory := quasicategory_of_innerFibration Y.obj.hom.hom
  have := HigherToposTheory.SimplicialMap.IsCategoricalFibration.innerFibration hF
  have w : F.hom.left.hom ≫ Y.obj.hom.hom = X.obj.hom.hom := overTarget_w F
  have mem {B : SSet.{u}} {b : B ⟶ X.obj.left.obj}
      (hb : ∀ e : Δ[1] ⟶ B, e ≫ b ≫ F.hom.left.hom ∈ Y.obj.left.marked) (e : Δ[1] ⟶ B) :
      e ≫ b ≫ X.obj.hom.hom ∈ MS := by
    have := Y.property _ (hb e)
    rwa [Category.assoc, Category.assoc, w] at this
  refine ⟨fun σ hσ h ↦ ?_, fun σ h hσ ↦ ?_, fun x e he hx ↦ ?_, fun β s₀ hs hs' ↦ ?_,
    fun n a b hab hb ha ↦ ?_, this, fun n β a b hab hb ha ↦ ?_⟩
  · refine HX.triangle σ ?_ (mem h)
    rw [← w, ← Category.assoc]
    exact hσ
  · refine HX.tetrahedron σ (mem h) fun τ ↦ ?_
    have := hσ τ
    change (τ ≫ σ ≫ F.hom.left.hom) ≫ Y.obj.hom.hom ∈ T at this
    rwa [Category.assoc, Category.assoc, w] at this
  · change x ≫ F.hom.left.hom = _ at hx
    obtain ⟨a, ha, ha₁, ha₂⟩ := HX.edge x (e ≫ Y.obj.hom.hom) (Y.property _ he) (by
      rw [← w, reassoc_of% hx])
    have i₁ : stdSimplex.δ 2 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) :=
      stdSimplex_comp_eq_id (by decide)
    have i₂ : stdSimplex.δ 1 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) :=
      stdSimplex_comp_eq_id (by decide)
    have i₃ : stdSimplex.δ 0 ≫ stdSimplex.σ 1 = stdSimplex.σ 0 ≫ (stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) :=
      stdSimplex_comp_eq (by decide)
    have hab : stdSimplex.δ 1 ≫ a ≫ F.hom.left.hom = stdSimplex.δ 1 ≫ e := by
      rw [reassoc_of% ha₁, hx]
    obtain ⟨θ, hθ₂, hθ₁, hθ⟩ := exists_triangle (b := stdSimplex.σ 1 ≫ e ≫ Y.obj.hom.hom)
      (mY.2.2.2 _ (F.hom.left.map_mem ha) _ (comp_mem_of_edge hp.2.1 _ _) (by
        rw [Category.assoc, w, ha₂, reassoc_of% i₁])) hab (by rw [reassoc_of% i₂])
    have hv : stdSimplex.δ 0 ≫ θ ∈ Y.obj.left.marked := by
      refine (marked_last_iff_long mY θ (hθ ▸ comp_mem_of_edge hp.2.1 _ _) (fun k ↦ ?_)
        (hθ₂ ▸ F.hom.left.map_mem ha)).2 (hθ₁ ▸ he)
      rw [hθ, ← Category.assoc, ← Category.assoc]
      exact Y.property _ (MarkedSSet.stdSimplex_one_comp_mem he _)
    have hv' : IsEquivalenceEdge (stdSimplex.δ 0 ≫ θ) := by
      refine (mY.mem_iff_isEquivalenceEdge_of_image hM hT _ ?_).1 hv
      have hc (x : (Δ[0] : SSet.{u}) ⟶ S) : x = SSet.const (SSet.yonedaEquiv x) :=
        SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
      rw [Category.assoc, hθ, reassoc_of% i₃, hc (stdSimplex.δ 0 ≫ _), SSet.comp_const]
      exact (equivalenceMarking S).const_mem _
    obtain ⟨v, hv₁, hv₂, hv₃⟩ :=
      ((lifts_mono_categoricalEquivalence_iff_innerFibration_and_liftsEquivalenceEdges _).1 hF).2
        (stdSimplex.δ 0 ≫ a) _ (by
          rw [Category.assoc, ← hθ₂]
          exact stdSimplex.δ_comp_δ_assoc (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) θ) hv'
    obtain ⟨c, hc₂, hc₀⟩ := horn₂₁.isPushout.exists_desc a v hv₁.symm
    have sq : CommSq c (horn 2 1).ι F.hom.left.hom θ := ⟨by
      apply horn₂₁.isPushout.hom_ext
      · rw [reassoc_of% hc₂, horn.ι_ι_assoc, hθ₂]
      · rw [reassoc_of% hc₀, horn.ι_ι_assoc, hv₂]⟩
    have : HasLiftingProperty (horn 2 1).ι F.hom.left.hom :=
      mem_innerFibrations _ _ (horn_ι_mem_innerHornInclusions (by decide) (by decide))
    have hl₂ : stdSimplex.δ 2 ≫ sq.lift = a := by
      rw [← horn.ι_ι_assoc (1 : Fin 3) (2 : Fin 3) (by decide), sq.fac_left, hc₂]
    have hl₀ : stdSimplex.δ 0 ≫ sq.lift = v := by
      rw [← horn.ι_ι_assoc (1 : Fin 3) (0 : Fin 3) (by decide), sq.fac_left, hc₀]
    have hl : sq.lift ≫ X.obj.hom.hom = stdSimplex.σ 1 ≫ e ≫ Y.obj.hom.hom := by
      rw [← w, sq.fac_right_assoc, hθ]
    refine ⟨stdSimplex.δ 1 ≫ sq.lift, ?_, ?_, ?_⟩
    · refine (marked_last_iff_long mX sq.lift (hl ▸ comp_mem_of_edge hp.2.1 _ _) (fun k ↦ ?_)
        (hl₂ ▸ ha)).1 (hl₀ ▸ (mX.mem_iff_isEquivalenceEdge_of_image hM hT _ ?_).2 hv₃)
      · rw [hl, ← Category.assoc, ← Category.assoc]
        exact Y.property _ (MarkedSSet.stdSimplex_one_comp_mem he _)
      · rw [← w, reassoc_of% hv₂]
        exact (equivalenceMarkingMap Y.obj.hom.hom).map_mem hv'
    · rw [← ha₁, ← hl₂]
      exact (stdSimplex.δ_comp_δ_assoc (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide) _).symm
    · exact (Category.assoc _ _ _).trans ((congrArg _ sq.fac_right).trans hθ₁)
  · obtain ⟨α, q, hq, hα⟩ := β
    have := hasTerminal_markedOver Y.obj.left.const_mem
    obtain ⟨l, h₁, h₂, h₃⟩ := (hasLiftingProperty_cell_iff _ _ _).1
      ((hasLiftingProperty_cell_iff_overTarget F _ _ fun e _ ↦ (hp.2.2 α).1 e).1
        (hasLiftingProperty_cone hp hM hT hX hY F hF α) q (fun e _ ↦ hq e) hα) s₀
          (fun e _ ↦ hs e) hs'
    exact ⟨l, h₁, h₂, fun e ↦ h₃ e trivial⟩
  · change a ≫ F.hom.left.hom = _ at hab
    change (stdSimplexOuterTriangle n ≫ b) ≫ Y.obj.hom.hom ∈ T at hb
    obtain ⟨e, he⟩ := exists_horn_initialEdge.{u} n
    have hi : HigherToposTheory.stdSimplexInitialEdge (n + 1) =
        stdSimplex.δ 2 ≫ stdSimplexOuterTriangle.{u} n := by
      rw [stdSimplexInitialEdge_eq, Equiv.symm_apply_eq]
      apply stdSimplex.ext
      intro k
      fin_cases k <;> rfl
    have h : (e ≫ a) ≫ F.hom.left.hom = stdSimplex.δ 2 ≫ stdSimplexOuterTriangle n ≫ b := by
      rw [Category.assoc, hab, reassoc_of% he, hi, Category.assoc]
    refine exists_lift_horn_of_isCocartesianEdgeOver (p := F.hom.left.hom) hab (he.trans hi)
      (IsCocartesianEdgeOver.of_comp h (q := Y.obj.hom.hom) ?_ ?_)
    · rw [w]
      exact mX.2.2.2 _ (ha e he) _ hb (by
        rw [← w, ← Category.assoc, h, Category.assoc, Category.assoc])
    · exact mY.2.2.2 _ (F.hom.left.map_mem (ha e he)) _ hb (by
        rw [h, Category.assoc, Category.assoc])
  · obtain ⟨α, q, hq, hα⟩ := β
    have hc : (boundaryCone n (K α) ≫ a) ≫ F.hom.left.hom = q := by
      rw [Category.assoc]
      refine (congrArg _ hab).trans ?_
      rw [← Category.assoc, boundaryCone_map_ι]
      exact hb
    have hc' : (boundaryCone n (K α) ≫ a) ≫ X.obj.hom.hom = p α := by
      rw [← w, ← Category.assoc, hc, hα]
    refine (isRelativeLimitDiagram_iff_boundary_join F.hom.left.hom _).1 ?_ n a b hab rfl
    refine (isRelativeLimitDiagram_iff_comp _ Y.obj.hom.hom ?_).2 ?_
    · have := lY α q hα ((forall_marked_iff mY (hp.2.2 α).1 (hp.2.2 α).2 hα).1 hq)
      rwa [← hc] at this
    · rw [w]
      exact lX α _ hc' ((forall_marked_iff mX (hp.2.2 α).1 (hp.2.2 α).2 hc').1 ha)

/-- Let `Y` be local for the pattern-anodyne maps. A map `F : X ⟶ Y` has the right lifting property
for the pattern-anodyne maps if and only if `X` is local for them and `F` is a categorical
fibration. -/
theorem patternAnodyne_rlp_iff {X Y : MarkedOver MS} (hY : IsLocal (patternAnodyne MS T p) Y)
    (F : X ⟶ Y) : (patternAnodyne MS T p).rlp F ↔
      IsLocal (patternAnodyne MS T p) X ∧ IsCategoricalFibration F.hom.left.hom := by
  have := hasTerminal_markedOver Y.obj.left.const_mem
  refine ⟨fun h ↦ ?_, fun ⟨hX, hF⟩ ↦ ?_⟩
  · have hX : IsLocal (patternAnodyne MS T p) X := by
      have := (patternAnodyne MS T p).rlp.comp_mem F (terminal.from Y) h hY
      rwa [terminal.comp_from] at this
    have mX := ((isLocal_patternAnodyne_iff_hasCocartesianMarking hp X).1 hX).1
    have mY := ((isLocal_patternAnodyne_iff_hasCocartesianMarking hp Y).1 hY).1
    have H := (isLocal_patternAnodyne_iff_hasPatternLifts (hp.induced Y.obj) (overTarget F)).1
      ((patternAnodyne_rlp_iff_overTarget F).1 h)
    exact ⟨hX, isCategoricalFibration_of_exists_marked hM hT mX mY F H.innerHorn fun x e he hx ↦
      H.edge x e he hx⟩
  · exact (patternAnodyne_rlp_iff_overTarget F).2
      ((isLocal_patternAnodyne_iff_hasPatternLifts (hp.induced Y.obj) (overTarget F)).2
        (hasPatternLifts_overTarget hp hM hT hX hY F hF))

/-- Two maps from the target of a pattern-anodyne map `i : A' ⟶ B` to a local object are homotopic
relative to `i` if they agree on `A'`. -/
theorem homotopicRel_of_patternAnodyne [HasFiniteColimits (MarkedOver MS)] {Z A' B : MarkedOver MS}
    (hZ : IsLocal (patternAnodyne MS T p) Z) (i : A' ⟶ B) (hi : patternAnodyne MS T p i)
    (u v : B ⟶ Z) (huv : i ≫ u = i ≫ v) : HomotopicRel i u v := by
  have mark {X : MarkedOver MS} (h : IsLocal (patternAnodyne MS T p) X) :=
    ((isLocal_patternAnodyne_iff_hasCocartesianMarking hp X).1 h).1
  have h₁ : IsLocal (patternAnodyne MS T p) (cotensor hp.const_mem coherentIso Z) :=
    fun _ _ j hj ↦ (hasLiftingProperty_tensor_iff hp.const_mem j _ Z).1
      (hasLiftingProperty_tensor_coherentIso hM hp.2.1 hT (mark hZ) j
        (patternAnodyne_le_cofibrations hp.const_mem _ hj) (hZ _ hj))
  have h₂ : IsLocal (patternAnodyne MS T p)
      (cotensor hp.const_mem ((Δ[0] : SSet.{u}) ⨿ Δ[0]) Z) :=
    fun _ _ j hj ↦ (hasLiftingProperty_tensor_iff hp.const_mem j _ Z).1
      (have := hZ _ hj; hasLiftingProperty_tensor_coprod j _)
  refine homotopicRel_of_hasLiftingProperty hp.const_mem i ?_ u v huv
  rw [hasLiftingProperty_pushoutTensor_iff]
  exact (patternAnodyne_rlp_iff hp hM hT h₂ _).2 ⟨h₁, isCategoricalFibration_cotensorMap
    hp.const_mem hM hp.2.1 hT (mark hZ) coherentIsoEndpoints (mark h₁) (mark h₂)⟩ _ hi

end Local

end

end HigherAlgebra.MarkedOver
