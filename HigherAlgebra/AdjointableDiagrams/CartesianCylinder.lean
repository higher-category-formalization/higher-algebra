module

public import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# The Cartesian cylinder of a functor

For a functor `g : C ⟶ D` of ∞-categories, the library contains a Cartesian fibration over the
interval whose fibers over `0` and `1` are `D` and `C`. This file describes the maps to its total
space `cylinder g`. A map from `Y` to `cylinder g` over the interval is the same as a map `Y ⟶ D`
together with a map from the fiber of `Y` over `1` to `C` that are compatible with `g`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.CartesianIntervalCorrespondence
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams.CartesianCylinder

noncomputable section

/-- The inclusion of the vertex `1` into the interval. -/
abbrev one : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))

/-- The fiber over `1` is the subcomplex of final color. -/
private theorem exists_iso (A : Over (Δ[1] : SSet.{u})) :
    ∃ e : pullback A.hom one ≅ (colored A : SSet.{u}), e.hom ≫ (colored A).ι = pullback.fst _ _ :=
      by
  let i : (Δ[0] : SSet.{u}) ≅ (final : SSet.{u}) := stdSimplex.faceSingletonIso (1 : Fin 2)
  have hi : i.hom ≫ final.ι = one :=
    stdSimplex.faceSingletonIso_one_hom_comp_ι_eq_δ.trans stdSimplex.δ_zero_eq_const
  let m := pullback.map A.hom one A.hom final.ι (𝟙 _) i.hom (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans hi.symm)
  refine ⟨asIso m ≪≫ (final.preimageIsoPullback A.hom).symm, ?_⟩
  have h := final.preimageIsoPullback_hom_fst A.hom
  rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, ← h, Iso.inv_hom_id_assoc]
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)

variable {C D : SSet.{u}} (g : C ⟶ D)

/-- The total space of the Cartesian fibration over the interval that belongs to `g`. -/
abbrev cylinder : SSet.{u} := (totalOver g).left

/-- The map from the cylinder to the interval. -/
abbrev projection : cylinder g ⟶ Δ[1] := (totalOver g).hom

/-- The map from the cylinder to `D`. -/
abbrev toBase : cylinder g ⟶ D := sourceCoordinate g

/-- The map from the fiber of the cylinder over `1` to `C`. -/
def toLabel : pullback (projection g) one ⟶ C :=
  (exists_iso (totalOver g)).choose.hom ≫ (probeEquiv g _ (𝟙 (totalOver g))).label

/-- The base of a point of the cylinder over the vertex `1` is the image of its label under `g`. -/
theorem toLabel_comp : toLabel g ≫ g = pullback.fst _ _ ≫ toBase g := by
  rw [toLabel, Category.assoc, ← (probeEquiv g _ (𝟙 (totalOver g))).comm, ← Category.assoc,
    (exists_iso (totalOver g)).choose_spec]
  exact congrArg (_ ≫ ·)
    ((probeEquiv_base_eq_comp_sourceCoordinate g (𝟙 _)).trans (Category.id_comp _))

variable {g} {Y : SSet.{u}} {p : Y ⟶ Δ[1]}

/-- The map on fibers over `1`. -/
abbrev fiberMap (f : Y ⟶ cylinder g) (hf : f ≫ projection g = p) :
    pullback p one ⟶ pullback (projection g) one :=
  pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hf).trans pullback.condition))

private theorem label_eq (f : Y ⟶ cylinder g) (hf : f ≫ projection g = p) :
    (exists_iso (Over.mk p)).choose.hom ≫ (probeEquiv g (Over.mk p) (Over.homMk f hf)).label =
      fiberMap f hf ≫ toLabel g := by
  have h := probeEquiv_precomp_label g (Over.homMk f hf : Over.mk p ⟶ totalOver g) (𝟙 _)
  rw [Category.comp_id] at h
  rw [h, toLabel, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ((cancel_mono (colored (totalOver g)).ι).1 ?_)
  rw [Category.assoc, coloredMap_ι, ← Category.assoc, (exists_iso (Over.mk p)).choose_spec,
    Category.assoc, (exists_iso (totalOver g)).choose_spec, pullback.lift_fst]
  rfl

/-- Maps to the cylinder over the interval are determined by their maps to `D` and `C`. -/
theorem hom_ext {f f' : Y ⟶ cylinder g} (hf : f ≫ projection g = p) (hf' : f' ≫ projection g = p)
    (h₀ : f ≫ toBase g = f' ≫ toBase g)
    (h₁ : fiberMap f hf ≫ toLabel g = fiberMap f' hf' ≫ toLabel g) : f = f' := by
  have h : (Over.homMk f hf : Over.mk p ⟶ totalOver g) = Over.homMk f' hf' := by
    refine probeEquiv_ext g ?_ ?_
    · rw [probeEquiv_base_eq_comp_sourceCoordinate, probeEquiv_base_eq_comp_sourceCoordinate]
      exact h₀
    · rw [← cancel_epi (exists_iso (Over.mk p)).choose.hom, label_eq, label_eq, h₁]
  exact congrArg Over.Hom.left h

/-- A map to `D` and a compatible map from the fiber over `1` to `C` give a map to the cylinder. -/
theorem exists_hom (b : Y ⟶ D) (l : pullback p one ⟶ C) (h : l ≫ g = pullback.fst _ _ ≫ b) :
    ∃ (f : Y ⟶ cylinder g) (hf : f ≫ projection g = p), f ≫ toBase g = b ∧
      fiberMap f hf ≫ toLabel g = l := by
  let e := (exists_iso (Over.mk p)).choose
  have he : e.hom ≫ (colored (Over.mk p)).ι = pullback.fst _ _ :=
    (exists_iso (Over.mk p)).choose_spec
  let P : Probe g (Over.mk p) := ⟨b, e.inv ≫ l, by
    refine (Iso.eq_inv_comp e).2 ?_ |>.trans (Category.assoc _ _ _).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) he).trans h.symm)⟩
  let F := (probeEquiv g (Over.mk p)).symm P
  have hF : probeEquiv g (Over.mk p) (Over.homMk F.left (Over.w F)) = P :=
    (probeEquiv g (Over.mk p)).apply_symm_apply P
  refine ⟨F.left, Over.w F, ?_, ?_⟩
  · exact (probeEquiv_base_eq_comp_sourceCoordinate g (Over.homMk F.left (Over.w F))).symm.trans
      (congrArg Probe.base hF)
  · rw [← label_eq, hF]
    exact e.hom_inv_id_assoc l

section Products

variable {X J : SSet.{u}} {q : X ⟶ Δ[1]}

/-- The fiber of `X × J` over `1` is the product of the fiber of `X` and `J`. -/
private theorem isPullback_fiber (q : X ⟶ Δ[1]) (J : SSet.{u}) :
    IsPullback (pullback.fst q one ▷ J) (fst _ _ ≫ pullback.snd q one) (fst X J ≫ q) one := by
  have h : IsPullback (pullback.fst q one ▷ J) (fst (pullback q one) J) (fst X J)
      (pullback.fst q one) := by
    refine IsPullback.mk' (CartesianMonoidalCategory.whiskerRight_fst _ _) (fun _ a b h₁ h₂ ↦ ?_)
      fun _ a b h ↦ ⟨lift b (a ≫ snd _ _), ?_, CartesianMonoidalCategory.lift_fst _ _⟩
    · refine CartesianMonoidalCategory.hom_ext _ _ h₂ ?_
      simpa using congrArg (· ≫ snd _ _) h₁
    · apply CartesianMonoidalCategory.hom_ext <;> simp [h]
  exact h.paste_vert (IsPullback.of_hasPullback q one)

/-- Maps from `X × J` to the cylinder are determined by their maps to `D` and `C`. -/
theorem prod_hom_ext {H H' : X ⊗ J ⟶ cylinder g} (hH : H ≫ projection g = fst _ _ ≫ q)
    (hH' : H' ≫ projection g = fst _ _ ≫ q)
    {H₁ H₁' : pullback q one ⊗ J ⟶ pullback (projection g) one}
    (h₁ : H₁ ≫ pullback.fst _ _ = pullback.fst q one ▷ J ≫ H)
    (h₁' : H₁' ≫ pullback.fst _ _ = pullback.fst q one ▷ J ≫ H')
    (h₂ : H ≫ toBase g = H' ≫ toBase g) (h₃ : H₁ ≫ toLabel g = H₁' ≫ toLabel g) : H = H' := by
  refine hom_ext hH hH' h₂ ?_
  let t := (isPullback_fiber q J).isoPullback
  have ht {H : X ⊗ J ⟶ cylinder g} (hH : H ≫ projection g = fst _ _ ≫ q)
      {H₁ : pullback q one ⊗ J ⟶ pullback (projection g) one}
      (h₁ : H₁ ≫ pullback.fst _ _ = pullback.fst q one ▷ J ≫ H) : t.hom ≫ fiberMap H hH = H₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, h₁, ← Category.assoc, IsPullback.isoPullback_hom_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← cancel_epi t.hom, ← Category.assoc, ht hH h₁, ← Category.assoc, ht hH' h₁', h₃]

/-- A map from `X × J` to `D` and a compatible map from the product of the fiber of `X` and `J` to
`C` give a map to the cylinder. -/
theorem exists_prod_hom (q : X ⟶ Δ[1]) (b : X ⊗ J ⟶ D) (l : pullback q one ⊗ J ⟶ C)
    (h : l ≫ g = pullback.fst q one ▷ J ≫ b) :
    ∃ H : X ⊗ J ⟶ cylinder g, H ≫ projection g = fst _ _ ≫ q ∧ H ≫ toBase g = b ∧
      ∀ H₁ : pullback q one ⊗ J ⟶ pullback (projection g) one,
        H₁ ≫ pullback.fst _ _ = pullback.fst q one ▷ J ≫ H → H₁ ≫ toLabel g = l := by
  let t := (isPullback_fiber q J).isoPullback
  obtain ⟨H, hH, h₁, h₂⟩ := exists_hom (p := fst X J ≫ q) b (t.inv ≫ l) (by
    rw [Category.assoc, h, ← Category.assoc, IsPullback.isoPullback_inv_fst])
  refine ⟨H, hH, h₁, fun H₁ h₃ ↦ ?_⟩
  have h₄ : t.hom ≫ fiberMap H hH = H₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, h₃, ← Category.assoc, IsPullback.isoPullback_hom_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← h₄, Category.assoc, h₂, Iso.hom_inv_id_assoc]

end Products

end

end HigherAlgebra.AdjointableDiagrams.CartesianCylinder
