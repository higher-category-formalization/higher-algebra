module

public import HigherAlgebra.MarkedSimplicialSet.CotensorLifting
public import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Appendix.TerminalExtension
import HigherAlgebra.Quasicategory.RelativeLimit

/-!
# Marked cones over discrete diagrams

Let `T` be a set of edges of `S` that contains the degenerate edges, and let `γ` be a cone in `S`
over the discrete simplicial set on `J` whose legs are in `T`. A marked cone over `γ` in an object
`X` of `MarkedOver T` is a cone in `X` that lies over `γ` and has marked legs. We describe two
properties of a map `F : X ⟶ Y` in `MarkedOver T` by lifting properties.

* All marked cones over `γ` in `X` are limits relative to `F` (`HasMarkedLimits γ F`). This is the
  right lifting property for a set `limitMaps γ hT hγ` of cofibrations (`limitMaps_rlp_iff`).
* All marked cones over `γ` in `Y` have marked lifts to `X` with given restriction to the discrete
  simplicial set (`LiftsMarkedCones γ F`). This is the right lifting property for a cofibration
  (`coneMaps_rlp_iff`).

Let `Z` be local for the left marked anodyne maps, and let the marked cones over `γ` in `Z` be
limits relative to `Z ⟶ S`. Then the same holds for `Z ^ Δ[n]` and `Z ^ ∂Δ[n]`, and the
pushout tensors of the maps in `limitMaps γ hT hγ` with `∂Δ[n] ⟶ Δ[n]` lift against `Z`.
The proof is by induction on `n`. Relative limits for the restriction `Z ^ Δ[n] ⟶ Z ^ ∂Δ[n]` are
obtained from relative limits for the maps of both objects to `S`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory HigherAlgebra.SimplicialCategory Limits
open MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory (JoinLiftingProblem MarkedSSet MarkedSSetOver
  simplicialJoin simplicialJoinBifunctor simplicialJoinInr simplicialJoinInr_naturality
  simplicialLeftCone simplicialLeftConeDiagram)
open HigherToposTheory.MarkedSSet (ofEdgesLift)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open HigherToposTheory.TerminalExtension (hasLiftingProperty_iff_of_isTerminal)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.MarkedOver

noncomputable section

/-! ### Cones over discrete diagrams -/

-- The left cone over the discrete simplicial set on `J`.
local notation "C(" J ")" => simplicialLeftCone (nerve (Discrete J))

-- The inclusion of the discrete simplicial set on `J` into its left cone.
local notation "incl(" J ")" =>
  NatTrans.app simplicialLeftConeDiagram (nerve (Discrete J))

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)} {J : Type u} (γ : C(J) ⟶ S)

/-! ### Marked cones -/

/-- The cone `c` in `X` lies over `γ` and its legs are marked. -/
def IsMarkedCone (X : MarkedOver T) (c : C(J) ⟶ X.obj.left.obj) : Prop :=
  c ≫ X.obj.hom.hom = γ ∧ ∀ j, discreteConeLeg j ≫ c ∈ X.obj.left.marked

/-- All marked cones over `γ` in `X` are limits relative to `F`. -/
def HasMarkedLimits {X Y : MarkedOver T} (F : X ⟶ Y) : Prop :=
  ∀ c, IsMarkedCone γ X c → IsRelativeLimitDiagram F.hom.left.hom c

/-- A marked cone over `γ` in `Y` has a marked lift to `X` that extends a given lift of its
restriction to the discrete simplicial set. -/
def LiftsMarkedCones {X Y : MarkedOver T} (F : X ⟶ Y) : Prop :=
  ∀ (z : nerve (Discrete J) ⟶ X.obj.left.obj) (c' : C(J) ⟶ Y.obj.left.obj),
    IsMarkedCone γ Y c' → z ≫ F.hom.left.hom = incl(J) ≫ c' →
      ∃ c, IsMarkedCone γ X c ∧ incl(J) ≫ c = z ∧ c ≫ F.hom.left.hom = c'

variable {γ}

/-- The structure maps of the source and the target of a map. -/
@[reassoc]
theorem hom_comp {X Y : MarkedOver T} (F : X ⟶ Y) :
    F.hom.left.hom ≫ Y.obj.hom.hom = X.obj.hom.hom :=
  congrArg MarkedSSet.Hom.hom (Over.w F.hom)

/-- The image of a marked cone is a marked cone. -/
theorem IsMarkedCone.map {X Y : MarkedOver T} {c : C(J) ⟶ X.obj.left.obj}
    (h : IsMarkedCone γ X c) (F : X ⟶ Y) : IsMarkedCone γ Y (c ≫ F.hom.left.hom) := by
  refine ⟨by rw [Category.assoc, hom_comp, h.1], fun i ↦ ?_⟩
  rw [← Category.assoc]
  exact F.hom.left.map_mem (h.2 i)

/-- If marked cones are limits relative to the maps from `X` and `Y` to `S`, then they are limits
relative to `X ⟶ Y`. -/
theorem HasMarkedLimits.of_comp {X Y Z : MarkedOver T} {F : X ⟶ Y} {G : Y ⟶ Z}
    [InnerFibration F.hom.left.hom] [InnerFibration G.hom.left.hom]
    (h₁ : HasMarkedLimits γ (F ≫ G)) (h₂ : HasMarkedLimits γ G) : HasMarkedLimits γ F :=
  fun c hc ↦ (isRelativeLimitDiagram_iff_comp F.hom.left.hom G.hom.left.hom (h₂ _ (hc.map F))).2
    (h₁ c hc)

variable (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T)

/-! ### Maps out of simplicial sets with prescribed marked edges -/

section Test

variable {U V : SSet.{u}}

/-- The simplicial set `U` over `S` with the marked edges `E`. -/
private abbrev mk (E : Set ((Δ[1] : SSet.{u}) ⟶ U)) (s : U ⟶ S) (h : ∀ e ∈ E, e ≫ s ∈ T) :
    MarkedOver T :=
  ⟨MarkedSSetOver.mk (MarkedSSet.ofEdges U E) s, by
    rintro _ (he | ⟨x, rfl⟩)
    · exact h _ he
    · exact (congrArg (· ∈ T) (SSet.const_comp x s)).mpr (hT _)⟩

private abbrev homMk' {E : Set ((Δ[1] : SSet.{u}) ⟶ U)} {s : U ⟶ S} {h : ∀ e ∈ E, e ≫ s ∈ T}
    (X : MarkedOver T) (g : U ⟶ X.obj.left.obj) (hg : g ≫ X.obj.hom.hom = s)
    (hE : ∀ e ∈ E, e ≫ g ∈ X.obj.left.marked) : mk hT E s h ⟶ X :=
  ObjectProperty.homMk (Over.homMk (ofEdgesLift E X.obj.left g hE) (MarkedSSet.hom_ext hg))

variable (f : U ⟶ V) (E : Set ((Δ[1] : SSet.{u}) ⟶ U)) (E' : Set ((Δ[1] : SSet.{u}) ⟶ V))
  (s : V ⟶ S) (h' : ∀ e ∈ E', e ≫ s ∈ T) (hE : ∀ e ∈ E, e ≫ f ∈ E')

private abbrev map' : mk hT E (f ≫ s) (fun e he ↦ by
    rw [← Category.assoc]; exact h' _ (hE e he)) ⟶ mk hT E' s h' :=
  homMk' hT _ f rfl fun e he ↦ Or.inl (hE e he)

private theorem map'_hasLift_iff {X Y : MarkedOver T} (F : X ⟶ Y) :
    HasLiftingProperty (map' hT f E E' s h' hE) F ↔
      ∀ (a : U ⟶ X.obj.left.obj) (b : V ⟶ Y.obj.left.obj), (∀ e ∈ E, e ≫ a ∈ X.obj.left.marked) →
        (∀ e ∈ E', e ≫ b ∈ Y.obj.left.marked) → a ≫ F.hom.left.hom = f ≫ b →
          b ≫ Y.obj.hom.hom = s → ∃ l : V ⟶ X.obj.left.obj, f ≫ l = a ∧ l ≫ F.hom.left.hom = b ∧
            ∀ e ∈ E', e ≫ l ∈ X.obj.left.marked := by
  constructor
  · intro H a b ha hb hab hs
    have sq : CommSq (homMk' hT X a (by rw [← hom_comp F, reassoc_of% hab, hs]) ha)
        (map' hT f E E' s h' hE) F (homMk' hT Y b hs hb) :=
      ⟨ObjectProperty.hom_ext _ (Over.OverMorphism.ext (MarkedSSet.hom_ext hab))⟩
    exact ⟨sq.lift.hom.left.hom, congrArg (fun k ↦ k.hom.left.hom) sq.fac_left,
      congrArg (fun k ↦ k.hom.left.hom) sq.fac_right,
      fun e he ↦ sq.lift.hom.left.map_mem (Or.inl he)⟩
  · intro H
    refine ⟨fun {a b} sq ↦ ?_⟩
    have hs : b.hom.left.hom ≫ Y.obj.hom.hom = s := hom_comp b
    obtain ⟨l, h₁, h₂, h₃⟩ := H a.hom.left.hom b.hom.left.hom
      (fun e he ↦ a.hom.left.map_mem (Or.inl he)) (fun e he ↦ b.hom.left.map_mem (Or.inl he))
      (congrArg (fun k ↦ k.hom.left.hom) sq.w) hs
    exact ⟨⟨⟨homMk' hT X l (by rw [← hom_comp F, reassoc_of% h₂, hs]) h₃,
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (MarkedSSet.hom_ext h₁)),
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (MarkedSSet.hom_ext h₂))⟩⟩⟩

end Test

variable (γ) (hγ : ∀ j, discreteConeLeg j ≫ γ ∈ T)

/-! ### Relative limits as a lifting property -/

open HigherToposTheory in
/-- The comparison map of overcategories for `c : B ⟶ X` is a trivial Kan fibration if and only if
all lifting problems for joins of a boundary with `A ⟶ B` that restrict to `c` have a solution. -/
private theorem trivialKanFibrations_relativeComparison_iff_hasLift
    {A B X Y : SSet.{u}} (k : A ⟶ B) (c : B ⟶ X) (p : X ⟶ Y) :
    trivialKanFibrations (simplicialOvercategoryRelativeComparison k c p) ↔
      ∀ (m : ℕ) (P : JoinLiftingProblem (boundary.{u} m).ι k p),
        simplicialJoinInr _ B ≫ P.left = c → P.HasLift := by
  constructor
  · intro H m P hc
    have H' : HasLiftingProperty (boundary.{u} m).ι
        (simplicialOvercategoryRelativeComparison k c p) := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms] at H
      exact H _ (MorphismProperty.monomorphisms.infer_property _)
    have hr : simplicialJoinInr _ A ≫ P.right = k ≫ c := by
      have h1 := congrArg (simplicialJoinInr _ A ≫ ·) P.w
      rw [← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
        simplicialJoinInr_naturality, Category.id_comp, Category.assoc, hc] at h1
      exact h1
    have hb : simplicialJoinInr _ B ≫ P.base = c ≫ p := by
      have h1 := congrArg (simplicialJoinInr _ B ≫ ·) P.w_left
      rw [← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
        Category.id_comp, hc] at h1
      exact h1
    let x := (simplicialOvercategoryHomEquiv c _).symm ⟨P.left, hc⟩
    let y1 := (simplicialOvercategoryHomEquiv (k ≫ c) _).symm ⟨P.right, hr⟩
    let y2 := (simplicialOvercategoryHomEquiv (c ≫ p) _).symm ⟨P.base, hb⟩
    have ex : (simplicialOvercategoryHomEquiv c _ x).val = P.left :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have e1 : (simplicialOvercategoryHomEquiv (k ≫ c) _ y1).val = P.right :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have e2 : (simplicialOvercategoryHomEquiv (c ≫ p) _ y2).val = P.base :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hy : y1 ≫ simplicialOvercategoryChange (r := k ≫ c ≫ p) (k ≫ c) (𝟙 A) p (by
        rw [Category.id_comp, Category.assoc]) =
        y2 ≫ simplicialOvercategoryRestrict (p := c ≫ p) (r := k ≫ c ≫ p) k rfl := by
      apply (simplicialOvercategoryHomEquiv (k ≫ c ≫ p) _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_restrict, e1, e2,
        ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
      exact P.w_right.symm
    let y : Δ[m] ⟶ relativeSimplicialOvercategory k c p := pullback.lift y1 y2 hy
    have sq : CommSq x (boundary.{u} m).ι (simplicialOvercategoryRelativeComparison k c p) y := ⟨by
      apply pullback.hom_ext
      · rw [Category.assoc, simplicialOvercategoryRelativeComparison_fst, Category.assoc,
          pullback.lift_fst]
        apply (simplicialOvercategoryHomEquiv (k ≫ c) _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_naturality, ex,
          e1]
        exact P.w.symm
      · rw [Category.assoc, simplicialOvercategoryRelativeComparison_snd, Category.assoc,
          pullback.lift_snd]
        apply (simplicialOvercategoryHomEquiv (c ≫ p) _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_naturality, ex,
          e2]
        exact P.w_left.symm⟩
    have h1 : sq.lift ≫ simplicialOvercategoryRestrict (p := c) (r := k ≫ c) k rfl = y1 := by
      rw [← simplicialOvercategoryRelativeComparison_fst (q := p), sq.fac_right_assoc,
        pullback.lift_fst]
    have h2 : sq.lift ≫ simplicialOvercategoryPostcomp c p = y2 := by
      rw [← simplicialOvercategoryRelativeComparison_snd (k := k), sq.fac_right_assoc,
        pullback.lift_snd]
    refine ⟨(simplicialOvercategoryHomEquiv c _ sq.lift).val, ?_, ?_, ?_⟩
    · have := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv c _ z).val) sq.fac_left
      rw [simplicialOvercategoryHomEquiv_naturality, ex] at this
      exact this
    · rw [← simplicialOvercategoryHomEquiv_restrict (p := c) (r := k ≫ c) k rfl, h1, e1]
    · rw [← simplicialOvercategoryHomEquiv_postcomp, h2, e2]
  · intro H
    refine (trivialKanFibrations_iff _).2 fun m ↦ ?_
    exact ⟨fun {x y} sq ↦ JoinLiftingProblem.hasLift_of_ofOvercategory sq
      (H m _ (JoinLiftingProblem.inr_ofOvercategory_left sq))⟩

private abbrev joinPushout (J : Type u) (m : ℕ) :
    (Functor.curry.obj simplicialJoinBifunctor.{u}).PushoutObjObj (boundary.{u} m).ι incl(J) :=
  Functor.PushoutObjObj.ofHasPushout _ _ _

private theorem inr_map (m : ℕ) : simplicialJoinInr _ C(J) ≫
    simplicialJoinBifunctor.map ((boundary.{u} m).ι ×ₘ 𝟙 C(J)) =
      simplicialJoinInr _ C(J) :=
  (simplicialJoinInr_naturality _ _).trans (Category.id_comp _)

private abbrev limitEdges (J : Type u) (m : ℕ) :
    Set ((Δ[1] : SSet.{u}) ⟶ (joinPushout J m).pt) :=
  Set.range fun j ↦ discreteConeLeg j ≫ simplicialJoinInr _ C(J) ≫ (joinPushout J m).inr

/-- A joined lifting problem for the inclusion `∂Δ[m] ⟶ Δ[m]` and the discrete cone. -/
private abbrev LimitIndex : Type u :=
  Σ m : ℕ, {σ : simplicialJoin Δ[m] C(J) ⟶ S // simplicialJoinInr _ _ ≫ σ = γ}

include hγ in
private theorem limitEdges_mem (x : LimitIndex γ) :
    ∀ e ∈ (· ≫ (joinPushout J x.1).ι) '' limitEdges J x.1, e ≫ x.2.1 ∈ T := by
  obtain ⟨m, σ, hσ⟩ := x
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  have h : ((discreteConeLeg j ≫ simplicialJoinInr _ C(J) ≫ (joinPushout J m).inr) ≫
      (joinPushout J m).ι) ≫ σ = discreteConeLeg j ≫ γ := by
    rw [Category.assoc, Category.assoc, Category.assoc, (joinPushout J m).inr_ι_assoc]
    exact congrArg (discreteConeLeg j ≫ ·)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) (inr_map m))).trans hσ)
  exact (congrArg (· ∈ T) h).mpr (hγ j)

private abbrev limitMap (x : LimitIndex γ) :=
  map' hT (joinPushout J x.1).ι (limitEdges J x.1) ((· ≫ (joinPushout J x.1).ι) '' _) x.2.1
    (limitEdges_mem γ hγ x) fun _ he ↦ ⟨_, he, rfl⟩

/-- A set of maps such that lifting against these maps means that marked cones over `γ` are relative
limits. The maps are the joins of the inclusions `∂Δ[m] ⟶ Δ[m]` with the inclusion of the discrete
simplicial set into the discrete cone, over all maps to `S` that extend `γ`. -/
@[no_expose] def limitMaps : MorphismProperty (MarkedOver T) := .ofHoms (limitMap γ hT hγ)

/-- The class `limitMaps γ hT hγ` is small. -/
instance : IsSmall.{u} (limitMaps γ hT hγ) := by
  have : Small.{u} (LimitIndex γ) := small_self _
  exact isSmall_ofHoms (limitMap γ hT hγ)

/-- The maps in `limitMaps γ hT hγ` are cofibrations. -/
theorem limitMaps_le_cofibrations : limitMaps γ hT hγ ≤ cofibrations T := by
  rintro _ _ _ ⟨x⟩
  have : Mono incl(J) := mono_simplicialLeftConeDiagram _
  exact HigherToposTheory.mono_of_isPushout_join (boundary.{u} x.1).ι incl(J)
    (joinPushout J x.1).isPushout.flip (joinPushout J x.1).inr_ι (joinPushout J x.1).inl_ι

/-- A map has the right lifting property for `limitMaps γ hT hγ` if and only if marked cones over
`γ` are limits relative to it. -/
theorem limitMaps_rlp_iff {X Y : MarkedOver T} (F : X ⟶ Y) :
    (limitMaps γ hT hγ).rlp F ↔ HasMarkedLimits γ F := by
  trans ∀ x, HasLiftingProperty (limitMap γ hT hγ x) F
  · exact ⟨fun h x ↦ h _ ⟨x⟩, fun h _ _ _ ⟨x⟩ ↦ h x⟩
  constructor
  · intro H c ⟨hc, hm⟩
    refine (isRelativeLimitDiagram_iff _ _).2
      ((trivialKanFibrations_relativeComparison_iff_hasLift _ _ _).2 ?_)
    intro m P hP
    let D := joinPushout J m
    let a : D.pt ⟶ X.obj.left.obj := D.isPushout.desc P.right P.left P.w
    have hl : D.inl ≫ a = P.right := D.isPushout.inl_desc _ _ _
    have hr : D.inr ≫ a = P.left := D.isPushout.inr_desc _ _ _
    have hab : a ≫ F.hom.left.hom = D.ι ≫ P.base := by
      apply D.isPushout.hom_ext
      · rw [reassoc_of% hl]
        exact P.w_right.symm.trans
          ((congrArg (· ≫ P.base) D.inl_ι.symm).trans (Category.assoc _ _ _))
      · rw [reassoc_of% hr]
        exact P.w_left.symm.trans
          ((congrArg (· ≫ P.base) D.inr_ι.symm).trans (Category.assoc _ _ _))
    have hσ : simplicialJoinInr Δ[m] C(J) ≫ P.base ≫ Y.obj.hom.hom = γ := by
      have h : simplicialJoinInr Δ[m] C(J) ≫ P.base = c ≫ F.hom.left.hom :=
        (congrArg (· ≫ P.base) (inr_map m).symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) P.w_left).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ F.hom.left.hom) hP))))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.obj.hom.hom) h).trans
        ((Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (hom_comp F)).trans hc)))
    have ha : ∀ e ∈ limitEdges J m, e ≫ a ∈ X.obj.left.marked := by
      rintro _ ⟨j, rfl⟩
      have h : (discreteConeLeg j ≫ simplicialJoinInr _ C(J) ≫ D.inr) ≫ a =
          discreteConeLeg j ≫ c := by
        rw [Category.assoc, Category.assoc, hr]
        exact congrArg (discreteConeLeg j ≫ ·) hP
      exact (congrArg (· ∈ X.obj.left.marked) h).mpr (hm j)
    obtain ⟨l, h₁, h₂, -⟩ := (map'_hasLift_iff hT _ _ _ _ _ _ F).1 (H ⟨m, _, hσ⟩) a P.base ha (by
      rintro _ ⟨e, he, rfl⟩
      have h : (e ≫ D.ι) ≫ P.base = (e ≫ a) ≫ F.hom.left.hom := by
        exact (Category.assoc _ _ _).trans
          ((congrArg (e ≫ ·) hab.symm).trans (Category.assoc _ _ _).symm)
      exact (congrArg (· ∈ Y.obj.left.marked) h).mpr (F.hom.left.map_mem (ha e he))) hab rfl
    refine ⟨l, ?_, ?_, h₂⟩
    · rw [← hr, ← h₁]
      exact (congrArg (· ≫ l) D.inr_ι.symm).trans (Category.assoc _ _ _)
    · rw [← hl, ← h₁]
      exact (congrArg (· ≫ l) D.inl_ι.symm).trans (Category.assoc _ _ _)
  · rintro H ⟨m, σ, hσ⟩
    let D := joinPushout J m
    refine (map'_hasLift_iff hT _ _ _ _ _ _ F).2 fun a b ha _ hab hb ↦ ?_
    let P : JoinLiftingProblem (boundary.{u} m).ι incl(J) F.hom.left.hom :=
      { left := D.inr ≫ a
        right := D.inl ≫ a
        base := b
        w := D.isPushout.w_assoc _
        w_left := (congrArg (· ≫ b) D.inr_ι.symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (D.inr ≫ ·) hab.symm).trans (Category.assoc _ _ _).symm))
        w_right := (congrArg (· ≫ b) D.inl_ι.symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (D.inl ≫ ·) hab.symm).trans (Category.assoc _ _ _).symm)) }
    have hc : IsMarkedCone γ X (simplicialJoinInr _ C(J) ≫ P.left) := by
      refine ⟨?_, fun j ↦ ?_⟩
      · have h : (simplicialJoinInr _ C(J) ≫ P.left) ≫ F.hom.left.hom =
            simplicialJoinInr _ C(J) ≫ b :=
          (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) P.w_left.symm).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) (inr_map m))))
        rw [← hom_comp F]
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.obj.hom.hom) h).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hb).trans hσ)))
      · have := ha _ ⟨j, rfl⟩
        rwa [Category.assoc, Category.assoc] at this
    obtain ⟨l, h₂, h₃, h₄⟩ :=
      (trivialKanFibrations_relativeComparison_iff_hasLift _ _ _).1
        ((isRelativeLimitDiagram_iff _ _).1 (H _ hc)) m P rfl
    have h₁ : D.ι ≫ l = a := by
      apply D.isPushout.hom_ext
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ l) D.inl_ι).trans h₃)
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ l) D.inr_ι).trans h₂)
    refine ⟨l, h₁, h₄, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    have h : (e ≫ D.ι) ≫ l = e ≫ a :=
      (Category.assoc _ _ _).trans (congrArg (e ≫ ·) h₁)
    exact (congrArg (· ∈ X.obj.left.marked) h).mpr (ha e he)

/-! ### Lifting marked cones -/

/-- The inclusion of the discrete simplicial set into the discrete cone, with marked legs. -/
@[no_expose] def coneMaps : MorphismProperty (MarkedOver T) := .ofHoms fun _ : PUnit.{u + 1} ↦
  map' hT incl(J) ∅ (Set.range discreteConeLeg) γ (by rintro _ ⟨j, rfl⟩; exact hγ j)
    fun _ h ↦ h.elim

/-- The class `coneMaps γ hT hγ` is small. -/
instance : IsSmall.{u} (coneMaps γ hT hγ) := by
  delta coneMaps
  infer_instance

/-- The map in `coneMaps γ hT hγ` is a cofibration. -/
theorem coneMaps_le_cofibrations : coneMaps γ hT hγ ≤ cofibrations T := by
  rintro _ _ _ ⟨x⟩
  exact mono_simplicialLeftConeDiagram _

/-- A map has the right lifting property for `coneMaps γ hT hγ` if and only if it lifts marked cones
over `γ`. -/
theorem coneMaps_rlp_iff {X Y : MarkedOver T} (F : X ⟶ Y) :
    (coneMaps γ hT hγ).rlp F ↔ LiftsMarkedCones γ F := by
  refine Iff.trans ⟨fun h ↦ h _ ⟨PUnit.unit⟩, fun h _ _ _ ⟨_⟩ ↦ h⟩
    ((map'_hasLift_iff hT _ _ _ _ _ _ F).trans ⟨fun H z c' hc' hz ↦ ?_, fun H a b _ hb hab hs ↦ ?_⟩)
  · obtain ⟨c, h₁, h₂, h₃⟩ := H z c' (fun _ h ↦ h.elim) (by rintro _ ⟨j, rfl⟩; exact hc'.2 j) hz
      hc'.1
    exact ⟨c, ⟨by rw [← hom_comp F, reassoc_of% h₂, hc'.1], fun j ↦ h₃ _ ⟨j, rfl⟩⟩, h₁, h₂⟩
  · obtain ⟨c, hc, h₁, h₂⟩ := H a b ⟨hs, fun j ↦ hb _ ⟨j, rfl⟩⟩ hab
    exact ⟨c, h₁, h₂, by rintro _ ⟨j, rfl⟩; exact hc.2 j⟩

/-! ### Relative limits in cotensors -/

/-- A map that lifts against the boundary inclusions of the cells of `K` lifts against the inclusion
of the empty simplicial set into `K`. -/
private theorem hasLiftingProperty_of_cells {K X Y : SSet.{u}} (p : X ⟶ Y)
    (h : ∀ c : (SSet.relativeCellComplex K).Cells, HasLiftingProperty (boundary c.j).ι p) :
    HasLiftingProperty (⊥ : K.Subcomplex).ι p := by
  let P := (MorphismProperty.ofHoms fun _ : Unit ↦ p).llp
  have hK := (SSet.relativeCellComplex K).transfiniteCompositionOfShape' (I := P) (by
    rintro c _ _ _ ⟨⟨⟩⟩
    exact h c)
  exact P.transfiniteCompositionsOfShape_le ℕ _ ⟨hK.ofLE
    (pushouts_le_iff.mpr (coproducts_le_iff.mpr le_rfl))⟩ p (MorphismProperty.ofHoms.mk ())

private theorem boundary_cell_lt {n : ℕ} (c : (SSet.relativeCellComplex (boundary.{u} n)).Cells) :
    c.j < n :=
  (boundary.{u} n : SSet.{u}).dim_lt_of_nonDegenerate ⟨c.k.simplex, c.k.nonDegenerate⟩ n

section Cotensor

variable [HasTerminal (MarkedOver T)] {Z : MarkedOver T}

private theorem hasMarkedLimits_iff (f : Z ⟶ base hT) :
    HasMarkedLimits γ f ↔ (limitMaps γ hT hγ).rlp (terminal.from Z) :=
  (limitMaps_rlp_iff γ hT hγ f).symm.trans (forall₃_congr fun _ _ i ↦ imp_congr_right fun _ ↦
    (hasLiftingProperty_iff_of_isTerminal i _ f terminalIsTerminal (isTerminalBase hT)).symm)

variable (hZ : IsLocal (leftMarkedAnodyneOver T) Z)
  (h : HasMarkedLimits γ ((isTerminalBase hT).from Z))
include hZ hγ h

/-- If marked cones are limits in `Z`, then they are limits in `Z ^ Δ[n]`. -/
theorem hasMarkedLimits_cotensor_stdSimplex [HasFiniteColimits (MarkedOver T)] (n : ℕ) :
    HasMarkedLimits γ ((isTerminalBase hT).from (cotensor hT Δ[n] Z)) := by
  rw [hasMarkedLimits_iff γ hT hγ] at h ⊢
  exact fun _ _ i hi ↦ hasLiftingProperty_cotensor_stdSimplex hT hZ i
    (limitMaps_le_cofibrations γ hT hγ i hi) (h i hi) n

variable [HasFiniteColimits (MarkedOver T)] [HasFiniteLimits (MarkedOver T)]

omit hZ h in
private theorem hasMarkedLimits_cotensor_boundary_of (n : ℕ)
    (ih : ∀ m < n, ∀ {A B : MarkedOver T} (i : A ⟶ B), limitMaps γ hT hγ i → HasLiftingProperty
      (pushoutTensor (tensorCotensor hT) i (boundary.{u} m).ι) (terminal.from Z)) :
    HasMarkedLimits γ ((isTerminalBase hT).from (cotensor hT (boundary.{u} n) Z)) := by
  rw [hasMarkedLimits_iff γ hT hγ]
  intro A B i hi
  rw [← hasLiftingProperty_tensor_iff]
  refine hasLiftingProperty_tensor_of_pushoutTensor hT i ?_
  rw [pushoutTensor_hasLift_iff_precomp]
  refine hasLiftingProperty_of_cells _ fun c ↦ ?_
  rw [← pushoutTensor_hasLift_iff_precomp (tensorCotensor hT)]
  exact ih _ (boundary_cell_lt c) i hi

/-- If marked cones are limits in `Z`, then the pushout tensors of the maps in `limitMaps γ hT hγ`
with the inclusions `∂Δ[n] ⟶ Δ[n]` lift against `Z`. -/
theorem hasLiftingProperty_pushoutTensor_limitMaps (n : ℕ) :
    ∀ {A B : MarkedOver T} (i : A ⟶ B), limitMaps γ hT hγ i → HasLiftingProperty
      (pushoutTensor (tensorCotensor hT) i (boundary.{u} n).ι) (terminal.from Z) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B i hi
    rw [hasLiftingProperty_pushoutTensor_iff]
    refine (limitMaps_rlp_iff γ hT hγ _).2 ?_ i hi
    have h₁ := ((leftMarkedAnodyneOver_rlp_iff _).1
      (leftMarkedAnodyneOver_rlp_cotensorMap hT hZ (boundary.{u} n).ι))
    have i₁ := ((leftMarkedAnodyne_rlp_iff _).1 h₁).1
    have i₂ := ((leftMarkedAnodyneOver_rlp_base_iff hT _).1
      ((isLocal_leftMarkedAnodyneOver_iff hT ((isTerminalBase hT).from _)).1
        (isLocal_cotensor hT hZ (boundary.{u} n)))).1
    have i₃ : InnerFibration
        ((isTerminalBase hT).from (cotensor hT (boundary.{u} n) Z)).hom.left.hom := by
      rw [hom_base hT]
      exact i₂
    refine HasMarkedLimits.of_comp (G := (isTerminalBase hT).from _) ?_
      (hasMarkedLimits_cotensor_boundary_of γ hT hγ n ih)
    rw [IsTerminal.comp_from]
    exact hasMarkedLimits_cotensor_stdSimplex γ hT hγ hZ h n

/-- If marked cones are limits in `Z`, then they are limits in `Z ^ ∂Δ[n]`. -/
theorem hasMarkedLimits_cotensor_boundary (n : ℕ) :
    HasMarkedLimits γ ((isTerminalBase hT).from (cotensor hT (boundary.{u} n) Z)) :=
  hasMarkedLimits_cotensor_boundary_of γ hT hγ n fun m _ _ _ ↦
    hasLiftingProperty_pushoutTensor_limitMaps γ hT hγ hZ h m

end Cotensor

end

end HigherAlgebra.MarkedOver
