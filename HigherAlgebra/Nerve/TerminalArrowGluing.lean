module

public import HigherAlgebra.Quasicategory.NerveCommaObject
import HigherAlgebra.Nerve.Cones
-- The simplices of the nerve of an overcategory are described there by private declarations.
import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import LeanFormalizations.Quasicategories.StraighteningInnerAnodyne
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Gluing an arrow to the nerve of a category

Let `I` be a full subcategory of a category `J` such that `J` has only one further object `t`. Let
`σ : s ⟶ t` be an arrow from an object of `I`. Suppose that every map from an object of `I` to `t`
factors uniquely through `σ` and that `t` has no maps to other objects and only one endomorphism.
Then the nerve of `J` arises from the nerve of `I` by gluing the edge `σ` at the vertex `s`, up to
an inner anodyne map (`innerAnodyneExtensions_of_isPushout_terminalArrow`).

The nerve of `J` is the pushout of the nerves of `I` and of `Over t` along the nerve of `Over s`,
and the nerve of `Over t` is the right cone on the nerve of `Over s`. The inclusion of the terminal
object into `Over s` is right anodyne, so the cone on it is inner anodyne.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherAlgebra.Quasicategory
open HigherToposTheory (nerveEdge nerveVertex)
open HigherToposTheory.ReedyStage (liftChainOfFull mono_nerveMap_of_obj_injective)
open HigherToposTheory.RelativeNerve (overChain overChain_eta overChain_last)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

variable {I J : Type u} [SmallCategory I] [SmallCategory J]

private theorem overChain_injective {n : ℕ} {x : ComposableArrows J n} {t : J}
    {g g' : x.obj (Fin.last n) ⟶ t} (h : overChain x g = overChain x g') : g = g' := by
  have h' : Over.mk (x.map (𝟙 (Fin.last n)) ≫ g) = Over.mk (x.map (𝟙 (Fin.last n)) ≫ g') :=
    congrArg (fun y : ComposableArrows (Over t) n ↦ y.obj (Fin.last n)) h
  have h₁ := eq_of_heq (Comma.mk.inj h').2.2
  rwa [x.map_id, Category.id_comp, Category.id_comp] at h₁

variable (F : I ⥤ J) [F.Full] [F.Faithful] (hF : Function.Injective F.obj) {s : I} {t : J}
  (σ : F.obj s ⟶ t) (ht : ∀ x, x ≠ t ↔ ∃ a, F.obj a = x) (he : ∀ x, (t ⟶ x) → x = t)
  (hu : ∀ a (g : F.obj a ⟶ t), ∃! h : a ⟶ s, F.map h ≫ σ = g)

/-- The functor from the overcategory of `s` to the overcategory of `t`. -/
private abbrev overMap : Over s ⥤ Over t := Over.post F ⋙ Over.map σ

omit [F.Full] [F.Faithful] in
private theorem overChain_comp_overMap {n : ℕ} (x : ComposableArrows I n)
    (h : x.obj (Fin.last n) ⟶ s) :
    overChain x h ⋙ overMap F σ = overChain (x ⋙ F) (F.map h ≫ σ) := by
  have h₁ := overChain_eta (overChain x h ⋙ overMap F σ)
  have h₂ : (((overChain x h ⋙ overMap F σ).obj (Fin.last n)).hom) = F.map h ≫ σ :=
    congrArg (F.map · ≫ σ) (overChain_last x h)
  exact h₁.symm.trans (congrArg (overChain (x ⋙ F)) h₂)

include hF ht he hu in
/-- A simplex of `N(J)` lies in `N(I)` or ends at `t`. The simplices that end at `t` are the
simplices of the nerve of `Over t` that do not lie in the nerve of `Over s`. -/
private theorem isPushout_over [Subsingleton (t ⟶ t)] :
    IsPushout (nerveMap (Over.forget s)) (nerveMap (overMap F σ)) (nerveMap F)
      (nerveMap (Over.forget t)) := by
  have : Mono (nerveMap F) := mono_nerveMap_of_obj_injective F hF
  have hlast {n : ℕ} (x : ComposableArrows J n) (hx : x.obj (Fin.last n) ≠ t) :
      ∃ y : ComposableArrows I n, y ⋙ F = x := by
    have h (i) : ∃ a, F.obj a = x.obj i := (ht _).1 fun hi ↦
      hx (he _ (eqToHom hi.symm ≫ x.map (homOfLE (Fin.le_last i))))
    choose a ha using h
    exact ⟨_, (liftChainOfFull F x a ha).2⟩
  have hin {n : ℕ} (x : ComposableArrows I n) (g : F.obj (x.obj (Fin.last n)) ⟶ t) :
      ∃ h, overChain x h ⋙ overMap F σ = overChain (x ⋙ F) g := by
    obtain ⟨h, rfl, -⟩ := hu _ g
    exact ⟨h, overChain_comp_overMap F σ x h⟩
  refine IsPushout.of_forall_isPushout_app fun n ↦
    Types.isPushout_of_isPullback_of_mono' ((Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩) ?_ ?_
  · rintro (x : ComposableArrows _ _) (y : ComposableArrows _ _) ⟨h₁, h₂⟩
    change x ⋙ Over.forget s = y ⋙ Over.forget s at h₁
    change x ⋙ overMap F σ = y ⋙ overMap F σ at h₂
    obtain ⟨z, g, rfl⟩ : ∃ z g, overChain z g = x := ⟨_, _, overChain_eta x⟩
    obtain ⟨g', rfl⟩ : ∃ g', overChain z g' = y :=
      (show z = y ⋙ Over.forget s from h₁) ▸ ⟨_, overChain_eta y⟩
    have h : F.map g ≫ σ = F.map g' ≫ σ := by
      rw [overChain_comp_overMap, overChain_comp_overMap] at h₂
      exact overChain_injective h₂
    exact congrArg (overChain z) ((hu _ _).unique h rfl)
  · rintro (x : ComposableArrows _ _) (y : ComposableArrows _ _) (h : x ⋙ F = y ⋙ Over.forget t)
    obtain ⟨g, rfl⟩ : ∃ g, overChain (x ⋙ F) g = y := h ▸ ⟨_, overChain_eta y⟩
    obtain ⟨h, hh⟩ := hin x g
    exact ⟨overChain x h, rfl, hh⟩
  · refine Set.eq_univ_of_forall fun (x : ComposableArrows _ _) ↦ ?_
    by_cases hx : x.obj (Fin.last _) = t
    · exact Or.inr ⟨overChain x (eqToHom hx), rfl⟩
    · exact Or.inl (hlast x hx)
  · rintro (x : ComposableArrows _ _) (y : ComposableArrows _ _) hx - (h : x ⋙ _ = y ⋙ _)
    obtain ⟨g, hg⟩ : ∃ g, overChain (x ⋙ Over.forget t) g = y := h ▸ ⟨_, overChain_eta y⟩
    have hxt : (x.obj (Fin.last _)).left = t := by
      by_contra hne
      obtain ⟨x', hx'⟩ := hlast (x ⋙ Over.forget t) hne
      obtain ⟨g', hg'⟩ : ∃ g, overChain (x' ⋙ F) g = x := hx' ▸ ⟨_, overChain_eta x⟩
      obtain ⟨h, hh⟩ := hin x' g'
      exact hx ⟨overChain x' h, hh.trans hg'⟩
    refine (overChain_eta x).symm.trans (Eq.trans ?_ hg)
    have : Subsingleton ((x.obj (Fin.last _)).left ⟶ t) := by rw [hxt]; infer_instance
    exact congrArg (overChain (x ⋙ Over.forget t))
      (Subsingleton.elim (α := (x.obj (Fin.last _)).left ⟶ t) _ _)

/-- Two edges of a nerve with the same source and the same target are equal if there is at most one
map to the target. -/
private theorem edge_hom_ext {f g : (Δ[1] : SSet.{u}) ⟶ nerve J} {z : J}
    (h₁ : stdSimplex.δ 1 ≫ f = stdSimplex.δ 1 ≫ g) (h₀ : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g)
    (hf : stdSimplex.δ 0 ≫ f = SSet.const (nerveVertex z)) (hz : ∀ x, Subsingleton (x ⟶ z)) :
    f = g := by
  obtain ⟨x, y, f, rfl⟩ := HigherToposTheory.NerveSimplices.edge_exists f
  obtain ⟨x', y', g, rfl⟩ := HigherToposTheory.NerveSimplices.edge_exists g
  change stdSimplex.δ 0 ≫ nerveEdge f = stdSimplex.δ 0 ≫ nerveEdge g at h₀
  change stdSimplex.δ 1 ≫ nerveEdge f = stdSimplex.δ 1 ≫ nerveEdge g at h₁
  change stdSimplex.δ 0 ≫ nerveEdge f = _ at hf
  rw [δ_zero_nerveEdge] at hf h₀
  rw [δ_zero_nerveEdge] at h₀
  rw [δ_one_nerveEdge, δ_one_nerveEdge] at h₁
  obtain rfl : y = z := nerveEquiv.symm.injective (const_vertex_injective hf)
  obtain rfl : y = y' := nerveEquiv.symm.injective (const_vertex_injective h₀)
  obtain rfl : x = x' := nerveEquiv.symm.injective (const_vertex_injective h₁)
  rw [Subsingleton.elim f g]

include hF ht he hu in
/-- Let `F : I ⥤ J` be a fully faithful functor, injective on objects, and let `t` be the only
object of `J` outside of its image. Suppose that `t` has no maps to other objects and only one
endomorphism, and that every map `F.obj a ⟶ t` factors uniquely through `σ : F.obj s ⟶ t`. Then the
map to `N(J)` from the pushout of `N(I)` and the edge `σ` is inner anodyne. -/
theorem innerAnodyneExtensions_of_isPushout_terminalArrow [Subsingleton (t ⟶ t)] {K : SSet.{u}}
    {i : nerve I ⟶ K} {j : (Δ[1] : SSet.{u}) ⟶ K}
    (po : IsPushout (SSet.const (nerveVertex s)) (stdSimplex.δ 1) i j) {v : K ⟶ nerve J}
    (hi : i ≫ v = nerveMap F) (hj : j ≫ v = nerveEdge σ) : SSet.innerAnodyneExtensions v := by
  let U := overMap F σ
  have : U.Faithful := ⟨fun {a b f g} h ↦ Over.OverMorphism.ext
    (F.map_injective (congrArg CommaMorphism.left h))⟩
  have : U.Full := ⟨fun {a b} f ↦ ⟨Over.homMk (F.preimage f.left) ((hu _ (U.obj a).hom).unique
    (by
      rw [F.map_comp, F.map_preimage, Category.assoc]
      exact Over.w f) rfl), Over.OverMorphism.ext (F.map_preimage _)⟩⟩
  have hU : Function.Injective U.obj := fun a b h ↦ by
    obtain ⟨A, f, rfl⟩ := Over.mk_surjective a
    obtain ⟨B, g, rfl⟩ := Over.mk_surjective b
    obtain rfl : A = B := hF (congrArg Comma.left h)
    exact congrArg Over.mk ((hu _ _).unique (eq_of_heq (Comma.mk.inj h).2.2) rfl)
  let t₀ : Over t := Over.mk (𝟙 t)
  have ht₀ (x : Over t) (hx : x.left = t) : x = t₀ := by
    obtain ⟨A, f, rfl⟩ := Over.mk_surjective x
    obtain rfl : A = t := hx
    exact congrArg Over.mk (Subsingleton.elim _ _)
  have ht' (x : Over t) : x ≠ t₀ ↔ ∃ a, U.obj a = x := by
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_cases h : x.left = t
      · exact (hx (ht₀ x h)).elim
      · obtain ⟨A, f, rfl⟩ := Over.mk_surjective x
        obtain ⟨a, rfl⟩ := (ht _).1 h
        obtain ⟨g, hg, -⟩ := hu a f
        exact ⟨Over.mk g, congrArg Over.mk hg⟩
    · rintro ⟨a, rfl⟩ h
      exact (ht _).2 ⟨a.left, rfl⟩ (congrArg Comma.left h)
  obtain ⟨e, he₁, he₂⟩ : ∃ e : simplicialJoin (nerve (Over s)) Δ[0] ≅ nerve (Over t),
      simplicialJoinInl _ _ ≫ e.hom = nerveMap U ∧
        simplicialJoinInr _ _ ≫ e.hom = SSet.const (nerveVertex t₀) :=
    exists_rightConeIso_nerve U hU t₀ ht'
      (fun x ↦ ⟨⟨Over.mkIdTerminal.from x⟩, fun _ ↦ Over.mkIdTerminal.hom_ext _ _⟩)
      (fun x f ↦ ht₀ x (he _ f.left))
  let i₀ : (Δ[0] : SSet.{u}) ⟶ nerve (Over s) := SSet.const (nerveVertex (Over.mk (𝟙 s)))
  let q := nerveMap (Over.forget s)
  have hi₀ : i₀ ≫ q = SSet.const (nerveVertex s) := by
    rw [SSet.const_comp]
    rfl
  have hc := Straightening.innerAnodyneExtensions_relativeRightConeMap i₀ hi₀
    (HigherToposTheory.ElementaryToposCartesianClosed.isFinal_nerve_of_isTerminal
      (Over.mkIdTerminal (X := s))).rightAnodyneExtensions_point
  let e₁ := simplicialJoinStdIso.{u} 0 0
  have po₁ : IsPushout (simplicialJoinInl Δ[0] Δ[0]) (SSet.const (nerveVertex s))
      (e₁.hom ≫ j) i :=
    po.flip.of_iso (Iso.refl _) e₁.symm (Iso.refl _) (Iso.refl _)
      (by simpa using (Iso.comp_inv_eq _).2 simplicialJoinStdIso_zero_zero_inl.symm)
      (by simp) (by simp) (by simp)
  have po₂ : IsPushout (simplicialJoinInl (nerve (Over s)) Δ[0]) q
      (e.hom ≫ nerveMap (Over.forget t)) (nerveMap F) :=
    (isPushout_over F hF σ ht he hu).flip.of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _)
      (((Iso.comp_inv_eq e).2 he₁.symm).trans (Category.id_comp _).symm) (by simp [q]) (by simp)
      (by simp)
  let a := (IsPushout.of_hasPushout _ _).isoIsPushout _ _ po₁
  let b := (IsPushout.of_hasPushout _ _).isoIsPushout _ _ po₂
  let c : (Δ[1] : SSet.{u}) ⟶ nerve (Over t) :=
    e₁.inv ≫ simplicialJoinBifunctor.map (Prod.mkHom i₀ (𝟙 Δ[0])) ≫ e.hom
  have h₁ : stdSimplex.δ 1 ≫ c = SSet.const (nerveVertex (U.obj (Over.mk (𝟙 s)))) := by
    have h := (Iso.comp_inv_eq e₁).2 simplicialJoinStdIso_zero_zero_inl.symm
    calc
      _ = simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map (Prod.mkHom i₀ (𝟙 _)) ≫ e.hom :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)
      _ = i₀ ≫ simplicialJoinInl _ _ ≫ e.hom := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      _ = _ := by
        rw [he₁, SSet.const_comp]
        exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  have h₀ : stdSimplex.δ 0 ≫ c = SSet.const (nerveVertex t₀) := by
    have h := (Iso.comp_inv_eq e₁).2 simplicialJoinStdIso_zero_zero_inr.symm
    calc
      _ = simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map (Prod.mkHom i₀ (𝟙 _)) ≫ e.hom :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)
      _ = _ := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, he₂]
  have hv : Straightening.relativeRightConeMap i₀ hi₀ ≫ b.hom = a.hom ≫ v := by
    apply pushout.hom_ext
    · rw [Straightening.cone_map_assoc, IsPushout.inl_isoIsPushout_hom,
        IsPushout.inl_isoIsPushout_hom_assoc, Category.assoc, hj, ← Category.assoc,
        ← Iso.inv_comp_eq, ← Category.assoc]
      refine (congrArg (· ≫ nerveMap (Over.forget t)) (edge_hom_ext (z := t₀)
        (g := nerveEdge (Over.homMk σ : U.obj (Over.mk (𝟙 s)) ⟶ t₀)) ?_ ?_ ?_ fun _ ↦ ?_)).trans
          (nerveEdge_comp_nerveMap _ _)
      · exact h₁.trans (δ_one_nerveEdge _).symm
      · exact h₀.trans (δ_zero_nerveEdge _).symm
      · exact h₀
      · exact ⟨Over.mkIdTerminal.hom_ext⟩
    · rw [Straightening.base_map_assoc, IsPushout.inr_isoIsPushout_hom,
        IsPushout.inr_isoIsPushout_hom_assoc, hi]
  exact (innerAnodyneExtensions.arrow_mk_iso_iff (Arrow.isoMk a b hv.symm)).1 hc

end HigherAlgebra.Nerve
