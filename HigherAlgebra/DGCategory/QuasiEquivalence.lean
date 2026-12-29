module

public import HigherAlgebra.DGCategory.HomotopyEquivalence
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Quasi-equivalences and fibrations of differential graded categories

A differential graded functor `F` is a quasi-equivalence if it is a quasi-isomorphism on all
complexes of morphisms and if every object of the target is homotopy equivalent to an object in the
image. It is a fibration if it is surjective in every degree on all complexes of morphisms and if
homotopy equivalences with source `F X` lift to homotopy equivalences with source `X`.

We prove the two-out-of-three property of quasi-equivalences. The fibrations that are
quasi-equivalences are the functors that are surjective on objects and lift homogeneous elements
with prescribed boundary.
-/

@[expose] public section

open CategoryTheory

universe w₁ w₂ w₃ w v u

namespace HigherAlgebra

variable {k : Type u} [CommRing k] {C₁ : Type w₁} {C₂ : Type w₂} {C₃ : Type w₃}

namespace DGFunctor

open DGCategory

variable {D₁ : DGCategory.{w₁, v} k C₁} {D₂ : DGCategory.{w₂, v} k C₂}
  {D₃ : DGCategory.{w₃, v} k C₃}

/-- A differential graded functor is a quasi-equivalence if it is a quasi-isomorphism on all
complexes of morphisms and every object of the target is homotopy equivalent to an object in the
image. -/
def IsQuasiEquivalence (F : DGFunctor D₁ D₂) : Prop :=
  (∀ X Y : C₁, QuasiIso (F.map X Y)) ∧
    ∀ Y : C₂, ∃ (X : C₁) (f : (D₂.Map (F.obj X) Y).X 0), IsHomotopyEquivalence f

/-- A differential graded functor is a fibration if it is surjective in every degree on all
complexes of morphisms and every homotopy equivalence with source `F X` lifts to a homotopy
equivalence with source `X`. -/
def IsFibration (F : DGFunctor D₁ D₂) : Prop :=
  (∀ (X Y : C₁) (n : ℤ), Function.Surjective ((F.map X Y).f n)) ∧
    ∀ (X : C₁) (Y : C₂) (b : (D₂.Map (F.obj X) Y).X 0), IsHomotopyEquivalence b →
      ∃ (Y' : C₁) (a : (D₁.Map X Y').X 0), IsHomotopyEquivalence a ∧
        (⟨F.obj Y', F.mapHom a⟩ : Σ Z : C₂, (D₂.Map (F.obj X) Z).X 0) = ⟨Y, b⟩

section

variable {F : DGFunctor D₁ D₂} {G : DGFunctor D₂ D₃}

/-- The composite of two quasi-equivalences is a quasi-equivalence. -/
theorem IsQuasiEquivalence.comp (hF : F.IsQuasiEquivalence) (hG : G.IsQuasiEquivalence) :
    (F.comp G).IsQuasiEquivalence := by
  refine ⟨fun X Y => ?_, fun Z => ?_⟩
  · have := hF.1 X Y
    have := hG.1 (F.obj X) (F.obj Y)
    exact inferInstanceAs (QuasiIso (F.map X Y ≫ G.map _ _))
  · obtain ⟨Y, g, hg⟩ := hG.2 Z
    obtain ⟨X, f, hf⟩ := hF.2 Y
    exact ⟨X, _, hg.comp (G.isHomotopyEquivalence_mapHom hf)⟩

/-- If `G` and the composite of `F` and `G` are quasi-equivalences, then so is `F`. -/
theorem IsQuasiEquivalence.of_comp_right (hG : G.IsQuasiEquivalence)
    (h : (F.comp G).IsQuasiEquivalence) : F.IsQuasiEquivalence := by
  refine ⟨fun X Y => ?_, fun Y => ?_⟩
  · have := hG.1 (F.obj X) (F.obj Y)
    have : QuasiIso (F.map X Y ≫ G.map _ _) := h.1 X Y
    exact quasiIso_of_comp_right _ (G.map (F.obj X) (F.obj Y))
  · obtain ⟨X, f, hf⟩ := h.2 (G.obj Y)
    obtain ⟨g, hg, hb⟩ := ((quasiIso_iff_isBoundary _).1 (hG.1 (F.obj X) Y)).2 0 f hf.1
    exact ⟨X, g, G.isHomotopyEquivalence_of_mapHom hG.1 hg (hf.of_isBoundary_sub hb)⟩

/-- If `F` and the composite of `F` and `G` are quasi-equivalences, then so is `G`. -/
theorem IsQuasiEquivalence.of_comp_left (hF : F.IsQuasiEquivalence)
    (h : (F.comp G).IsQuasiEquivalence) : G.IsQuasiEquivalence := by
  refine ⟨fun Y Y' => ?_, fun Z => ?_⟩
  · obtain ⟨X, a, ha⟩ := hF.2 Y
    obtain ⟨X', b, hb⟩ := hF.2 Y'
    have hG : QuasiIso (G.map (F.obj X) (F.obj X')) := by
      have := hF.1 X X'
      have : QuasiIso (F.map X X' ≫ G.map _ _) := h.1 X X'
      exact quasiIso_of_comp_left (F.map X X') _
    have ha' := G.isHomotopyEquivalence_mapHom ha
    have hb' := G.isHomotopyEquivalence_mapHom hb
    have h₁ : postcomp hb.1 (F.obj X) ≫ G.map _ _ = G.map _ _ ≫ postcomp hb'.1 _ := by
      ext n g
      exact G.mapHom_comp (zero_add n) b g
    have h₂ : precomp ha.1 Y' ≫ G.map _ _ = G.map _ _ ≫ precomp ha'.1 _ := by
      ext n g
      exact G.mapHom_comp (add_zero n) g a
    have := hb.quasiIso_postcomp (F.obj X)
    have := hb'.quasiIso_postcomp (G.obj (F.obj X))
    have := ha.quasiIso_precomp Y'
    have := ha'.quasiIso_precomp (G.obj Y')
    have : QuasiIso (postcomp hb.1 (F.obj X) ≫ G.map _ _) := by
      rw [h₁]
      infer_instance
    have : QuasiIso (G.map (F.obj X) Y') := quasiIso_of_comp_left (postcomp hb.1 (F.obj X)) _
    have : QuasiIso (G.map Y Y' ≫ precomp ha'.1 _) := by
      rw [← h₂]
      infer_instance
    exact quasiIso_of_comp_right _ (precomp ha'.1 (G.obj Y'))
  · obtain ⟨X, f, hf⟩ := h.2 Z
    exact ⟨F.obj X, f, hf⟩

end

/-- In the definition of a fibration it suffices to lift homotopy equivalences up to boundaries. -/
theorem isFibration_iff_exists_isBoundary (F : DGFunctor D₁ D₂) : F.IsFibration ↔
    (∀ (X Y : C₁) (n : ℤ), Function.Surjective ((F.map X Y).f n)) ∧
      ∀ (X : C₁) (Y : C₂) (b : (D₂.Map (F.obj X) Y).X 0), IsHomotopyEquivalence b →
        ∃ (Y' : C₁) (a : (D₁.Map X Y').X 0) (b' : (D₂.Map (F.obj X) (F.obj Y')).X 0),
          IsHomotopyEquivalence a ∧ IsBoundary (F.mapHom a - b') ∧
            (⟨F.obj Y', b'⟩ : Σ Z : C₂, (D₂.Map (F.obj X) Z).X 0) = ⟨Y, b⟩ := by
  refine ⟨fun ⟨h, h'⟩ => ⟨h, fun X Y b hb => ?_⟩, fun ⟨h, h'⟩ => ⟨h, fun X Y b hb => ?_⟩⟩
  · obtain ⟨Y', a, ha, hab⟩ := h' X Y b hb
    exact ⟨Y', a, _, ha, by rw [sub_self]; exact isBoundary_zero, hab⟩
  · obtain ⟨Y', a, b', ha, hab, h''⟩ := h' X Y b hb
    obtain ⟨z, hz⟩ := (isBoundary_iff (j := 1) (by simp) _).1 hab
    obtain ⟨z, rfl⟩ := h _ _ _ z
    refine ⟨Y', a - (D₁.Map X Y').d 1 0 z, ha.of_isBoundary_sub ?_, h'' ▸ ?_⟩
    · rw [sub_sub_cancel_left]
      exact (isBoundary_d _ _ z).neg
    · refine congrArg (Sigma.mk (F.obj Y')) ?_
      rw [mapHom_sub, mapHom_d, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add']
      exact hz.symm

/-- The fibrations that are quasi-equivalences are the functors that are surjective on objects and
lift homogeneous elements with prescribed boundary. -/
theorem isFibration_and_isQuasiEquivalence_iff (F : DGFunctor D₁ D₂) :
    F.IsFibration ∧ F.IsQuasiEquivalence ↔ Function.Surjective F.obj ∧
      ∀ (X Y : C₁) (n m : ℤ), n + 1 = m → ∀ f : (D₁.Map X Y).X n, IsCycle f →
        ∀ g : (D₂.Map (F.obj X) (F.obj Y)).X m, (D₂.Map _ _).d m n g = F.mapHom f →
          ∃ f' : (D₁.Map X Y).X m, (D₁.Map X Y).d m n f' = f ∧ F.mapHom f' = g := by
  constructor
  · rintro ⟨⟨hs, hF⟩, hq, he⟩
    refine ⟨fun Y => ?_, fun X Y => (quasiIso_and_surjective_iff _).1 ⟨hq X Y, hs X Y⟩⟩
    obtain ⟨X, f, hf⟩ := he Y
    obtain ⟨Y', a, -, h⟩ := hF X Y f hf
    exact ⟨Y', congrArg Sigma.fst h⟩
  · rintro ⟨ho, h⟩
    have h' (X Y : C₁) := (quasiIso_and_surjective_iff (F.map X Y)).2 (h X Y)
    refine ⟨⟨fun X Y => (h' X Y).2, fun X Y b hb => ?_⟩, fun X Y => (h' X Y).1, fun Y => ?_⟩
    · obtain ⟨Y', rfl⟩ := ho Y
      obtain ⟨a, ha, rfl⟩ := h X Y' (-1) 0 (by simp) 0 isCycle_zero b (by rw [hb.1, mapHom_zero])
      exact ⟨Y', a, F.isHomotopyEquivalence_of_mapHom (fun X Y => (h' X Y).1)
        ((isCycle_iff (j := -1) (by simp) a).2 ha) hb, rfl⟩
    · obtain ⟨X, rfl⟩ := ho Y
      exact ⟨X, _, isHomotopyEquivalence_one _⟩

end DGFunctor

namespace DGCat

variable (k)

/-- The class of quasi-equivalences in the category of differential graded categories. -/
def quasiEquivalences : MorphismProperty (DGCat.{w, v} k) :=
  fun _ _ F => DGFunctor.IsQuasiEquivalence F

/-- The class of fibrations in the category of differential graded categories. -/
def fibrations : MorphismProperty (DGCat.{w, v} k) :=
  fun _ _ F => DGFunctor.IsFibration F

/-- Quasi-equivalences have the two-out-of-three property. -/
instance : (quasiEquivalences.{w, v} k).HasTwoOutOfThreeProperty where
  comp_mem _ _ hF hG := DGFunctor.IsQuasiEquivalence.comp hF hG
  of_postcomp _ _ hG h := DGFunctor.IsQuasiEquivalence.of_comp_right hG h
  of_precomp _ _ hF h := DGFunctor.IsQuasiEquivalence.of_comp_left hF h

end DGCat

end HigherAlgebra
