module

public import HigherAlgebra.Localization.EquivalenceAfterInverting
import HigherAlgebra.SimplicialSet.FibrationBaseChange
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter3.MappingRightFibration
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions

/-!
# Cylinders whose edges are inverted

Let `p : A ⟶ D` be a left fibration over a quasicategory, and let `S ⊗ Δ[1] ⟶ D` be a cylinder that
is an equivalence at every vertex of `S`. Then the base changes of `A` along the two ends of the
cylinder are weakly equivalent to the base change along the cylinder. We deduce that two maps
`S ⟶ T` over `K` that are the ends of a cylinder whose edges lie in `W` are equivalences after
inverting `W` at the same time. This gives a criterion for a section of a retraction.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.EquivalenceCylinderBoundaryReduction
open LeanFormalizations.Quasicategories HigherAlgebra.SimplicialSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Localization

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-! ### Ends of cylinders -/

variable {S D A T : SSet.{u}}

/-- A cylinder that is an equivalence at every vertex extends to the walking isomorphism. -/
private theorem exists_extension [D.Quasicategory] (H : S ⊗ Δ[1] ⟶ D)
    (hH : ∀ s : S _⦋0⦌, IsEquivalenceEdge (lift (SSet.const s) (𝟙 Δ[1]) ≫ H)) :
    ∃ H' : S ⊗ coherentIso.{u} ⟶ D,
      (S ◁ SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ H' = H := by
  have h : IsEquivalenceCylinder H := (isEquivalenceCylinder_iff H).2 hH
  obtain ⟨k, hk⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension (curry H)).1
    ((isIso_homMk_iff_nonempty_invStruct _).1 h)
  exact ⟨uncurry k, by rw [← uncurry_natural_left, hk, uncurry_curry]⟩

private theorem ι₀_comp_edge : ι₀ ≫ (S ◁ SSet.yonedaEquiv.symm coherentIso.hom.edge) =
    lift (𝟙 S) (SSet.const coherentIso.x₀) := by
  let j : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  have hj : stdSimplex.δ (1 : Fin 2) ≫ j = SSet.const coherentIso.x₀ := by
    dsimp only [j]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, yonedaEquiv_symm_zero]
  have hv := congrArg SSet.yonedaEquiv hj
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp, yonedaEquiv_const, yonedaEquiv_const] at hv
  rw [SSet.ι₀, CartesianMonoidalCategory.lift_whiskerLeft, SSet.const_comp]
  exact congrArg (fun v ↦ lift (𝟙 S) (SSet.const v)) hv

private theorem ι₁_comp_edge : ι₁ ≫ (S ◁ SSet.yonedaEquiv.symm coherentIso.hom.edge) =
    lift (𝟙 S) (SSet.const coherentIso.x₁) := by
  let j : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  have hj : stdSimplex.δ (0 : Fin 2) ≫ j = SSet.const coherentIso.x₁ := by
    dsimp only [j]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq, yonedaEquiv_symm_zero]
  have hv := congrArg SSet.yonedaEquiv hj
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, yonedaEquiv_const, yonedaEquiv_const] at hv
  rw [SSet.ι₁, CartesianMonoidalCategory.lift_whiskerLeft, SSet.const_comp]
  exact congrArg (fun v ↦ lift (𝟙 S) (SSet.const v)) hv

private theorem weakEquivalence_of_isPullback_endpoint {U V X : SSet.{u}} {m : U ⟶ V} {c : U ⟶ X}
    {r : V ⟶ X ⊗ coherentIso.{u}} (hr : leftFibrations r) (v : coherentIso.{u} _⦋0⦌)
    (sq : IsPullback m c r (lift (𝟙 X) (SSet.const v))) : simplicialGeometricWeakEquivalences m :=
  simplicialGeometricWeakEquivalences_of_isPullback_rightAnodyne sq hr
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1 (isRightAnodyne_coherentIso_endpoint X v))

/-- The base change of a left fibration along an end of a cylinder of equivalences is weakly
equivalent to the base change along the cylinder. -/
private theorem weakEquivalence_ends [D.Quasicategory] {p : A ⟶ D} (hp : leftFibrations p)
    {H : S ⊗ Δ[1] ⟶ D}
    (hH : ∀ s : S _⦋0⦌, IsEquivalenceEdge (lift (SSet.const s) (𝟙 Δ[1]) ≫ H))
    {a : T ⟶ A} {r : T ⟶ S ⊗ Δ[1]} (sq : IsPullback a r p H) {F₀ F₁ : SSet.{u}} {m₀ : F₀ ⟶ T}
    {c₀ : F₀ ⟶ S} {m₁ : F₁ ⟶ T} {c₁ : F₁ ⟶ S} (sq₀ : IsPullback m₀ c₀ r ι₀)
    (sq₁ : IsPullback m₁ c₁ r ι₁) :
    simplicialGeometricWeakEquivalences m₀ ∧ simplicialGeometricWeakEquivalences m₁ := by
  obtain ⟨H', hH'⟩ := exists_extension H hH
  let j := S ◁ SSet.yonedaEquiv.symm (coherentIso.hom.{u}).edge
  let r' := pullback.snd p H'
  have hr' : leftFibrations r' := leftFibrations.of_isPullback (IsPullback.of_hasPullback p H') hp
  let m : T ⟶ pullback p H' := pullback.lift a (r ≫ j) (by rw [Category.assoc, hH']; exact sq.w)
  have sqm : IsPullback m r r' j :=
    IsPullback.of_right (by rw [pullback.lift_fst, hH']; exact sq) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback p H')
  have h₀ : simplicialGeometricWeakEquivalences (m₀ ≫ m) := by
    refine weakEquivalence_of_isPullback_endpoint hr' coherentIso.x₀ (c := c₀) ?_
    rw [← ι₀_comp_edge]
    exact sq₀.paste_horiz sqm
  have h₁ : simplicialGeometricWeakEquivalences (m₁ ≫ m) := by
    refine weakEquivalence_of_isPullback_endpoint hr' coherentIso.x₁ (c := c₁) ?_
    rw [← ι₁_comp_edge]
    exact sq₁.paste_horiz sqm
  have hm₁ : simplicialGeometricWeakEquivalences m₁ :=
    simplicialGeometricWeakEquivalences_of_isPullback_rightAnodyne sq₁
      (leftFibrations.of_isPullback sq hp) (rightAnodyneExtensions_terminalCylinderEndpoint S)
  exact ⟨simplicialGeometricWeakEquivalences.of_postcomp _ _
    (simplicialGeometricWeakEquivalences.of_precomp _ _ hm₁ h₁) h₀, hm₁⟩

/-! ### Equivalences after inverting edges -/

variable {K : SSet.{u}} {W : Set ((Δ[1] : SSet.{u}) ⟶ K)}

/-- Let `h : S ⊗ Δ[1] ⟶ T` be a cylinder over `K` whose edges over the vertices of `S` lie in `W`.
Then one end of `h` is an equivalence after inverting `W` if and only if the other end is. Here `S`
lies over `K` in two ways, by the two ends of `h`. -/
public theorem isEquivalenceAfterInverting_ends_iff {T : Over K} {f₀ f₁ : S ⟶ T.left}
    (h : S ⊗ Δ[1] ⟶ T.left)
    (hW : ∀ s : S _⦋0⦌, lift (SSet.const s) (𝟙 Δ[1]) ≫ h ≫ T.hom ∈ W)
    (h₀ : ι₀ ≫ h = f₀) (h₁ : ι₁ ≫ h = f₁) :
    IsEquivalenceAfterInverting W (Over.homMk f₀ : Over.mk (f₀ ≫ T.hom) ⟶ T) ↔
      IsEquivalenceAfterInverting W (Over.homMk f₁ : Over.mk (f₁ ≫ T.hom) ⟶ T) := by
  subst h₀ h₁
  have key (D : SSet.{u}) [D.Quasicategory] (L : K ⟶ D)
      (hL : ∀ w ∈ W, IsEquivalenceEdge (w ≫ L)) (A : SSet.{u}) (p : A ⟶ D)
      (hp : leftFibrations p) (i : S ⟶ S ⊗ Δ[1]) (hi : i = ι₀ ∨ i = ι₁) :
      simplicialGeometricWeakEquivalences ((Over.map L ⋙ Over.pullback p).map
          (Over.homMk (i ≫ h) : Over.mk ((i ≫ h) ≫ T.hom) ⟶ T)).left ↔
        simplicialGeometricWeakEquivalences ((Over.map L ⋙ Over.pullback p).map
          (Over.homMk h : Over.mk (h ≫ T.hom) ⟶ T)).left := by
    let e : Over.mk ((i ≫ h) ≫ T.hom) ⟶ Over.mk (h ≫ T.hom) :=
      Over.homMk i (Category.assoc _ _ _).symm
    have he : simplicialGeometricWeakEquivalences
        ((Over.map L ⋙ Over.pullback p).map e).left := by
      let H : S ⊗ Δ[1] ⟶ D := (h ≫ T.hom) ≫ L
      have hH (s : S _⦋0⦌) : IsEquivalenceEdge (lift (SSet.const s) (𝟙 Δ[1]) ≫ H) := by
        have := hL _ (hW s)
        rwa [Category.assoc] at this
      have sq (j : S ⟶ S ⊗ Δ[1]) : IsPullback ((Over.map L ⋙ Over.pullback p).map
          (Over.homMk j (Category.assoc _ _ _).symm :
            Over.mk ((j ≫ h) ≫ T.hom) ⟶ Over.mk (h ≫ T.hom))).left
          (pullback.fst (((j ≫ h) ≫ T.hom) ≫ L) p) (pullback.fst H p) j :=
        isPullback_overPullbackMap p ((Over.map L).map _)
      have hends := weakEquivalence_ends hp hH (IsPullback.of_hasPullback H p).flip (sq ι₀) (sq ι₁)
      rcases hi with rfl | rfl
      exacts [hends.1, hends.2]
    have hc : (Over.homMk (i ≫ h) : Over.mk ((i ≫ h) ≫ T.hom) ⟶ T) =
      e ≫ (Over.homMk h : Over.mk (h ≫ T.hom) ⟶ T) := by ext1; rfl
    rw [hc, Functor.map_comp, Over.comp_left]
    exact ⟨simplicialGeometricWeakEquivalences.of_precomp _ _ he,
      simplicialGeometricWeakEquivalences.comp_mem _ _ he⟩
  constructor
  · intro H D _ L hL A p hp
    exact (key D L hL A p hp _ (.inr rfl)).2 ((key D L hL A p hp _ (.inl rfl)).1 (H L hL p hp))
  · intro H D _ L hL A p hp
    exact (key D L hL A p hp _ (.inl rfl)).2 ((key D L hL A p hp _ (.inr rfl)).1 (H L hL p hp))

/-- Let `s : S ⟶ T` be a section of `v : T ⟶ S` over `K`. Suppose that there are two cylinders on
`T` whose edges over the vertices of `T` lie in `W`, one from the identity to a map `f` and one from
`v ≫ s` to `f`. Then `s` is an equivalence after inverting `W`. -/
public theorem isEquivalenceAfterInverting_of_section {S T : Over K} {s : S ⟶ T} {v : T ⟶ S}
    (hs : s ≫ v = 𝟙 S) {f : T.left ⟶ T.left} (h h' : T.left ⊗ Δ[1] ⟶ T.left)
    (hW : ∀ t : T.left _⦋0⦌, lift (SSet.const t) (𝟙 Δ[1]) ≫ h ≫ T.hom ∈ W)
    (hW' : ∀ t : T.left _⦋0⦌, lift (SSet.const t) (𝟙 Δ[1]) ≫ h' ≫ T.hom ∈ W)
    (h₀ : ι₀ ≫ h = 𝟙 T.left) (h₁ : ι₁ ≫ h = f) (h₀' : ι₀ ≫ h' = (v ≫ s).left)
    (h₁' : ι₁ ≫ h' = f) : IsEquivalenceAfterInverting W s := by
  have hvs : IsEquivalenceAfterInverting W (v ≫ s) := by
    have hid : IsEquivalenceAfterInverting W
        (Over.homMk (𝟙 T.left) : Over.mk (𝟙 T.left ≫ T.hom) ⟶ T) :=
      have := (Over.isoMk (Iso.refl T.left) rfl : Over.mk (𝟙 T.left ≫ T.hom) ≅ T).isIso_hom
      IsEquivalenceAfterInverting.of_isIso
        (Over.isoMk (Iso.refl T.left) rfl : Over.mk (𝟙 T.left ≫ T.hom) ≅ T).hom
    have hw : (Iso.refl T.left).hom ≫ (Over.mk ((v ≫ s).left ≫ T.hom)).hom = T.hom :=
      (Category.id_comp _).trans (Over.w (v ≫ s))
    have hiso := IsEquivalenceAfterInverting.of_isIso (W := W)
      (Over.isoMk (Iso.refl T.left) hw : T ≅ Over.mk ((v ≫ s).left ≫ T.hom)).hom
    have := hiso.comp ((isEquivalenceAfterInverting_ends_iff h' hW' h₀' h₁').2
      ((isEquivalenceAfterInverting_ends_iff h hW h₀ h₁).1 hid))
    convert this using 1
    ext1
    exact (Category.id_comp _).symm
  intro D _ L hL A p hp
  let Φ := Over.map L ⋙ Over.pullback p
  have h₁ := hvs L hL p hp
  have h₂ : (Φ.map s).left ≫ (Φ.map v).left = 𝟙 _ := by
    rw [← Over.comp_left, ← Φ.map_comp, hs, Φ.map_id, Over.id_left]
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at h₁ ⊢
  let κ := toKanHomotopyCategory.{u}
  have h₃ : κ.map (Φ.map s).left ≫ κ.map (Φ.map v).left = 𝟙 _ := by
    rw [← κ.map_comp, h₂, κ.map_id]
  have h₄ : IsIso (κ.map (Φ.map v).left ≫ κ.map (Φ.map s).left) := by
    rw [← κ.map_comp, ← Over.comp_left, ← Φ.map_comp]
    exact h₁
  have : IsSplitMono (κ.map (Φ.map s).left) := ⟨⟨⟨_, h₃⟩⟩⟩
  have : Epi (κ.map (Φ.map s).left) := epi_of_epi (κ.map (Φ.map v).left) _
  exact isIso_of_epi_of_isSplitMono _

end HigherAlgebra.Localization
