module

public import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter5.DiagramCorepresentingCones
import LeanFormalizations.Quasicategories.SimplicialDependentProduct

/-!
# Partial sections over the cells of a join

Let `X` lie over a join `K ⋆ B`, and let `r : D ⟶ X` be a map with a section over the part of `X`
which lies over `K`. We construct a simplicial set over `B` which classifies the extensions of this
section to the part of `X` over `K ⋆ Z`, for all maps `Z ⟶ B`. So these extensions can be found by
lifting problems over `B`, one cell of `Z` at a time.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- The map of joins induced by a map of the second factors. -/
noncomputable abbrev joinMapRight (K : SSet.{u}) {Z Z' : SSet.{u}} (g : Z' ⟶ Z) :
    simplicialJoin K Z' ⟶ simplicialJoin K Z :=
  simplicialJoinBifunctor.map (𝟙 K ×ₘ g)

/-- The map of pullbacks along `π` induced by a map over the base. -/
noncomputable abbrev pullbackMapLeft {W X T T' : SSet.{u}} (π : X ⟶ W) {t : T ⟶ W} {t' : T' ⟶ W}
    (f : T' ⟶ T) (hf : f ≫ t = t') : pullback t' π ⟶ pullback t π :=
  pullback.lift (pullback.fst t' π ≫ f) (pullback.snd t' π)
    (by rw [Category.assoc, hf, pullback.condition])

variable {K B X D Z Z' : SSet.{u}}

/-- The first factor lies over the first factor. -/
theorem inl_joinMapRight (g : Z ⟶ B) :
    simplicialJoinInl K Z ≫ joinMapRight K g = simplicialJoinInl K B := by
  rw [simplicialJoinInl_naturality, Category.id_comp]

/-- The maps of joins are compatible with composition. -/
theorem joinMapRight_comp (f : Z' ⟶ Z) {g : Z ⟶ B} {g' : Z' ⟶ B} (h : f ≫ g = g') :
    joinMapRight K f ≫ joinMapRight K g = joinMapRight K g' := by
  rw [← h, ← Functor.map_comp]
  rfl

/-- Let `X` lie over the join `K ⋆ B` and let `r : D ⟶ X` be a map with a section `s₀` over the part
of `X` over `K`. The extensions of `s₀` to the part of `X` over `K ⋆ Z`, for maps `Z ⟶ B`, are
classified by a simplicial set over `B`. -/
theorem exists_joinClassifier (π : X ⟶ simplicialJoin K B) (r : D ⟶ X)
    (s₀ : pullback (simplicialJoinInl K B) π ⟶ D) (hs₀ : s₀ ≫ r = pullback.snd _ _) :
    ∃ (Q : SSet.{u}) (p : Q ⟶ B) (Φ : ∀ {Z : SSet.{u}} (g : Z ⟶ B) (l : Z ⟶ Q), l ≫ p = g →
        (pullback (joinMapRight K g) π ⟶ D)),
      (∀ {Z : SSet.{u}} (g : Z ⟶ B) l h, Φ g l h ≫ r = pullback.snd _ _ ∧
        pullbackMapLeft π (simplicialJoinInl K Z) (inl_joinMapRight g) ≫ Φ g l h = s₀) ∧
      (∀ {Z Z' : SSet.{u}} (g : Z ⟶ B) l h (f : Z' ⟶ Z) (g' : Z' ⟶ B) (hf : f ≫ g = g'),
        Φ g' (f ≫ l) (by rw [Category.assoc, h, hf]) =
          pullbackMapLeft π (joinMapRight K f) (joinMapRight_comp f hf) ≫ Φ g l h) ∧
      (∀ {Z : SSet.{u}} (g : Z ⟶ B) l l' h h', Φ g l h = Φ g l' h' → l = l') ∧
      ∀ {Z : SSet.{u}} (g : Z ⟶ B) (d : pullback (joinMapRight K g) π ⟶ D),
        d ≫ r = pullback.snd _ _ →
        pullbackMapLeft π (simplicialJoinInl K Z) (inl_joinMapRight g) ≫ d = s₀ →
          ∃ l h, Φ g l h = d := by
  have := LeanFormalizations.Quasicategories.simplicialSlicePullback_isLeftAdjoint π
  let adj := Adjunction.ofIsLeftAdjoint (Over.pullback π)
  let E := (Over.pullback π).rightAdjoint.obj (Over.mk r)
  let H (T : Over (simplicialJoin K B)) := adj.homEquiv T (Over.mk r)
  have hH {T T' : Over (simplicialJoin K B)} (f : T' ⟶ T) (g : T ⟶ E) :
      ((H T').symm (f ≫ g)).left = pullbackMapLeft π f.left (Over.w f) ≫ ((H T).symm g).left := by
    rw [adj.homEquiv_naturality_left_symm]
    rfl
  let e₀ := H (Over.mk (simplicialJoinInl K B)) (Over.homMk s₀ hs₀)
  let e : K ⟶ E.left := e₀.left
  let F {Y : SSet.{u}} := simplicialUndercategoryHomEquiv e Y
  let G {Y : SSet.{u}} := simplicialUndercategoryHomEquiv (simplicialJoinInl K B) Y
  let u : B ⟶ simplicialUndercategory (simplicialJoinInl K B) :=
    G.symm ⟨𝟙 _, Category.comp_id _⟩
  let v := simplicialUndercategoryPostcompTo e E.hom (Over.w e₀)
  have hu {Y : SSet.{u}} (g : Y ⟶ B) : (G (g ≫ u)).val = joinMapRight K g := by
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply, Category.comp_id]
  have hv {Y : SSet.{u}} (g : Y ⟶ simplicialUndercategory e) :
      (G (g ≫ v)).val = (F g).val ≫ E.hom :=
    simplicialUndercategoryHomEquiv_postcompTo _ _ _ _
  have huv {Y : SSet.{u}} (g : Y ⟶ B) (m : Y ⟶ simplicialUndercategory e) :
      g ≫ u = m ≫ v ↔ (F m).val ≫ E.hom = joinMapRight K g := by
    rw [← hu, ← hv, eq_comm, ← G.injective.eq_iff, Subtype.ext_iff]
  have hw {Y : SSet.{u}} (g : Y ⟶ B) (l : Y ⟶ pullback u v) (h : l ≫ pullback.fst u v = g) :
      (F (l ≫ pullback.snd u v)).val ≫ E.hom = joinMapRight K g := by
    rw [← huv, ← h, Category.assoc, pullback.condition, Category.assoc]
  let ψ {Y : SSet.{u}} (g : Y ⟶ B) (l : Y ⟶ pullback u v) (h : l ≫ pullback.fst u v = g) :
      Over.mk (joinMapRight K g) ⟶ E := Over.homMk (F (l ≫ pullback.snd u v)).val (hw g l h)
  refine ⟨pullback u v, pullback.fst u v, fun g l h ↦ ((H _).symm (ψ g l h)).left,
    fun g l h ↦ ⟨Over.w ((H _).symm (ψ g l h)), ?_⟩, fun g l h f g' hf ↦ ?_,
    fun g l l' h h' hl ↦ ?_, fun {Z} g d hd hd' ↦ ?_⟩
  · let f : Over.mk (simplicialJoinInl K B) ⟶ Over.mk (joinMapRight K g) :=
      Over.homMk (simplicialJoinInl _ _) (inl_joinMapRight g)
    have hf : f ≫ ψ g l h = e₀ := Over.OverMorphism.ext (F (l ≫ pullback.snd u v)).property
    refine (hH f _).symm.trans ?_
    rw [hf, Equiv.symm_apply_apply]
    rfl
  · let f' : Over.mk (joinMapRight K g') ⟶ Over.mk (joinMapRight K g) :=
      Over.homMk (joinMapRight K f) (joinMapRight_comp f hf)
    refine Eq.trans (congrArg (fun t ↦ ((H _).symm t).left) ?_) (hH f' (ψ g l h))
    refine Over.OverMorphism.ext ?_
    exact (congrArg (fun t ↦ (F t).val) (Category.assoc _ _ _)).trans
      (simplicialUndercategoryHomEquiv_naturality _ _ _)
  · refine pullback.hom_ext (h.trans h'.symm) (F.injective (Subtype.ext ?_))
    exact congrArg Over.Hom.left ((H _).symm.injective (Over.OverMorphism.ext hl))
  · let a := H (Over.mk (joinMapRight K g)) (Over.homMk d hd)
    have ha : simplicialJoinInl K Z ≫ a.left = e := by
      let f : Over.mk (simplicialJoinInl K B) ⟶ Over.mk (joinMapRight K g) :=
        Over.homMk (simplicialJoinInl _ _) (inl_joinMapRight g)
      refine congrArg Over.Hom.left (?_ : f ≫ a = e₀)
      refine (H _).symm.injective (Over.OverMorphism.ext ?_)
      rw [hH, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hd'
    have hF : (F (F.symm ⟨a.left, ha⟩)).val = a.left := by rw [Equiv.apply_symm_apply]
    have hm : g ≫ u = F.symm ⟨a.left, ha⟩ ≫ v := (huv _ _).2 (by rw [hF]; exact Over.w a)
    refine ⟨pullback.lift g _ hm, pullback.lift_fst _ _ _, ?_⟩
    have hψ : ψ g (pullback.lift g _ hm) (pullback.lift_fst _ _ _) = a := Over.OverMorphism.ext
      ((congrArg (fun t ↦ (F t).val) (pullback.lift_snd _ _ _)).trans hF)
    refine (congrArg (fun t ↦ ((H _).symm t).left) hψ).trans ?_
    rw [Equiv.symm_apply_apply]
    rfl

end HigherAlgebra.Quasicategory
