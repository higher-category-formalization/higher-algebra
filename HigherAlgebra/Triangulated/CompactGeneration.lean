module

public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Compact objects in additive and triangulated categories

An object `X` of a category `D` is compact in the ordinary sense of
[Higher Algebra, Proposition 1.4.4.1(3) and Remark 1.4.4.3](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=154)
if every morphism from `X` to a small coproduct factors through a finite subcoproduct.

This property is preserved by equivalences of categories and therefore by integer shifts.
In a preadditive category with shifts, detecting zero objects by a small family of compact
objects is equivalent to detecting zero objects by vanishing of morphisms from all integer
shifts of a small family of compact objects.

In a preadditive category, compactness implies that morphisms out of `X` into a small
coproduct decompose uniquely as finite sums of morphisms into the summands, yielding a
bijection criterion for comparison maps out of coproducts.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace HigherAlgebra.Triangulated

/-- An object `X` is compact in an ordinary category `D` if every morphism from `X` into a
`u`-small coproduct factors through a finite subcoproduct. -/
@[expose] def IsCompactInCategory {D : Type (u + 1)} [Category.{u + 1} D] (X : D) : Prop :=
  ∀ (J : Type (u + 1)) [Small.{u} J] (Y : J → D) (c : Cofan Y),
    Nonempty (IsColimit c) → ∀ f : X ⟶ c.pt,
      ∃ (s : Finset J) (d : Cofan (fun j : ↥s ↦ Y j.val)) (hd : IsColimit d)
        (g : X ⟶ d.pt), g ≫ Cofan.IsColimit.desc hd (fun j ↦ c.inj j.val) = f

/-- Compactness in an ordinary category is preserved by equivalences of categories. -/
theorem IsCompactInCategory.map_equivalence {D E : Type (u + 1)} [Category.{u + 1} D]
    [Category.{u + 1} E] (e : D ≌ E) {X : D} (hX : IsCompactInCategory.{u} X) :
    IsCompactInCategory.{u} (e.functor.obj X) := by
  intro J _ Y c ⟨hc⟩ f
  let c' : Cofan (fun j ↦ e.inverse.obj (Y j)) :=
    Cofan.mk (e.inverse.obj c.pt) (fun j ↦ e.inverse.map (c.inj j))
  have hc' : IsColimit c' :=
    isColimitMapCoconeCofanMkEquiv e.inverse Y c.inj (isColimitOfPreserves e.inverse hc)
  obtain ⟨s, d', hd', g', hg'⟩ := hX J (fun j ↦ e.inverse.obj (Y j)) c' ⟨hc'⟩
    (e.unit.app X ≫ e.inverse.map f)
  let d : Cofan (fun j : ↥s ↦ Y j.val) :=
    Cofan.mk (e.functor.obj d'.pt)
      (fun j ↦ e.counitIso.inv.app (Y j.val) ≫ e.functor.map (d'.inj j))
  let hd : IsColimit d := Cofan.IsColimit.mk d
    (fun t ↦ e.functor.map (Cofan.IsColimit.desc hd' (fun j ↦ e.inverse.map (t.inj j))) ≫
      e.counit.app t.pt)
    (fun t j ↦ by
      change (e.counitIso.inv.app (Y j.val) ≫ e.functor.map (d'.inj j)) ≫
          e.functor.map (Cofan.IsColimit.desc hd' (fun j ↦ e.inverse.map (t.inj j))) ≫
            e.counit.app t.pt = t.inj j
      rw [Category.assoc, ← e.functor.map_comp_assoc, Cofan.IsColimit.fac,
        e.counit_naturality (t.inj j), Iso.inv_hom_id_app_assoc])
    (fun t m hm ↦ by
      have hm' : e.unit.app d'.pt ≫ e.inverse.map m =
          Cofan.IsColimit.desc hd' (fun j ↦ e.inverse.map (t.inj j)) := by
        apply Cofan.IsColimit.hom_ext hd'
        intro j
        rw [Cofan.IsColimit.fac]
        have hmj : e.functor.map (d'.inj j) ≫ m = e.counit.app (Y j.val) ≫ t.inj j := by
          have h1 := congrArg (e.counit.app (Y j.val) ≫ ·) (hm j)
          change e.counit.app (Y j.val) ≫
              (e.counitIso.inv.app (Y j.val) ≫ e.functor.map (d'.inj j)) ≫ m =
              e.counit.app (Y j.val) ≫ t.inj j at h1
          rwa [← Category.assoc, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp] at h1
        have hnat : d'.inj j ≫ e.unit.app d'.pt =
            e.unit.app (e.inverse.obj (Y j.val)) ≫ e.inverse.map (e.functor.map (d'.inj j)) := by
          simp
        calc
          d'.inj j ≫ e.unit.app d'.pt ≫ e.inverse.map m
              = (d'.inj j ≫ e.unit.app d'.pt) ≫ e.inverse.map m := (Category.assoc _ _ _).symm
          _ = e.unit.app (e.inverse.obj (Y j.val)) ≫
                e.inverse.map (e.functor.map (d'.inj j) ≫ m) := by
                rw [hnat, Category.assoc, e.inverse.map_comp]
          _ = e.unit.app (e.inverse.obj (Y j.val)) ≫
                e.inverse.map (e.counit.app (Y j.val) ≫ t.inj j) := by rw [hmj]
          _ = e.inverse.map (t.inj j) := by
                rw [e.inverse.map_comp, ← Category.assoc]
                simp [e.unit_inverse_comp]
      rw [← hm', e.functor.map_comp, Category.assoc, e.counit_naturality,
        e.functor_unit_comp_assoc])
  refine ⟨s, d, hd, e.functor.map g', ?_⟩
  have hdesc : Cofan.IsColimit.desc hd (fun j ↦ c.inj j.val) =
      e.functor.map (Cofan.IsColimit.desc hd' (fun j ↦ c'.inj j.val)) ≫ e.counit.app c.pt :=
    rfl
  rw [hdesc, ← e.functor.map_comp_assoc, hg', e.functor.map_comp, Category.assoc,
    e.counit_naturality, e.functor_unit_comp_assoc]

/-- Compactness in an ordinary category is closed under isomorphism. -/
theorem IsCompactInCategory.of_iso {D : Type (u + 1)} [Category.{u + 1} D]
    {X Y : D} (e : X ≅ Y) (hX : IsCompactInCategory.{u} X) :
    IsCompactInCategory.{u} Y := by
  intro J _ Z c hc f
  obtain ⟨s, d, hd, g, hg⟩ := hX J Z c hc (e.hom ≫ f)
  refine ⟨s, d, hd, e.inv ≫ g, ?_⟩
  rw [Category.assoc, hg, Iso.inv_hom_id_assoc]

/-- Compactness in a category with integer shifts is preserved by all shifts. -/
theorem IsCompactInCategory.shift {D : Type (u + 1)} [Category.{u + 1} D] [HasShift D ℤ]
    {X : D} (hX : IsCompactInCategory.{u} X) (n : ℤ) :
    IsCompactInCategory.{u} (X⟦n⟧) :=
  hX.map_equivalence (shiftEquiv D n)

/-- In a preadditive category with integer shifts, having a small family of compact objects
detecting zero objects is equivalent to having a small family of compact objects whose integer
shifts jointly detect zero objects by vanishing of morphisms. -/
theorem preadditive_shift_compactGeneration_iff
    (D : Type (u + 1)) [Category.{u + 1} D] [Preadditive D] [HasShift D ℤ] :
    (LocallySmall.{u} D ∧ HasCoproducts.{u} D ∧
      ∃ (I : Type u) (G : I → D), (∀ i, IsCompactInCategory.{u} (G i)) ∧
        ∀ Y : D, (∀ i, Nonempty (Unique (G i ⟶ Y))) → IsZero Y) ↔
    (LocallySmall.{u} D ∧ HasCoproducts.{u} D ∧
      ∃ (I : Type u) (G : I → D), (∀ i, IsCompactInCategory.{u} (G i)) ∧
        ∀ Y : D, (∀ (i : I) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Y), f = 0) → IsZero Y) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨I, G, hC, hZ⟩
    refine ⟨I, G, hC, fun Y hY ↦ hZ Y fun i ↦ ⟨⟨⟨0⟩, fun f ↦ ?_⟩⟩⟩
    have h0 := hY i 0 ((shiftFunctorZero D ℤ).hom.app (G i) ≫ f)
    have h1 := congrArg ((shiftFunctorZero D ℤ).inv.app (G i) ≫ ·) h0
    simpa only [Iso.inv_hom_id_app_assoc, Limits.comp_zero] using h1
  · rintro ⟨I, G, hC, hZ⟩
    refine ⟨I × ULift.{u} ℤ, fun p ↦ (G p.1)⟦p.2.down⟧, fun p ↦ (hC p.1).shift p.2.down,
      fun Y hY ↦ hZ Y fun i n f ↦ ?_⟩
    let : Unique ((G i)⟦n⟧ ⟶ Y) := (hY (i, ULift.up n)).some
    exact Subsingleton.elim f 0

/-- In a preadditive category, any morphism from a compact object into a small coproduct is a
finite sum of morphisms factoring through the summand injections. -/
theorem IsCompactInCategory.exists_finset_sum_eq {D : Type (u + 1)} [Category.{u + 1} D]
    [Preadditive D] {X : D} (hX : IsCompactInCategory.{u} X)
    {J : Type (u + 1)} [Small.{u} J] {Y : J → D} {c : Cofan Y} (hc : IsColimit c)
    (f : X ⟶ c.pt) :
    ∃ (s : Finset J) (h : ∀ j : J, X ⟶ Y j),
      f = ∑ j ∈ s, h j ≫ c.inj j := by
  classical
  obtain ⟨s, d, hd, g, rfl⟩ := hX J Y c ⟨hc⟩ f
  let proj (j : ↥s) : d.pt ⟶ Y j.val :=
    Cofan.IsColimit.desc hd fun k ↦ if h : k = j then eqToHom (by subst h; rfl) else 0
  have hfac (k j : ↥s) : d.inj k ≫ proj j = if h : k = j then eqToHom (by subst h; rfl) else 0 :=
    Cofan.IsColimit.fac hd _ k
  have hid : ∑ j : ↥s, proj j ≫ d.inj j = 𝟙 d.pt := by
    apply Cofan.IsColimit.hom_ext hd
    intro k
    rw [Preadditive.comp_sum, Category.comp_id]
    have hterm (j : ↥s) : d.inj k ≫ proj j ≫ d.inj j = if j = k then d.inj k else 0 := by
      rw [← Category.assoc, hfac]
      split_ifs with h1 h2 h2
      · subst h1; exact Category.id_comp _
      · exact (h2 h1.symm).elim
      · exact (h1 h2.symm).elim
      · exact Limits.zero_comp
    simp [hterm]
  let h (j : J) : X ⟶ Y j := if hj : j ∈ s then g ≫ proj ⟨j, hj⟩ else 0
  refine ⟨s, h, ?_⟩
  calc
    g ≫ Cofan.IsColimit.desc hd (fun j ↦ c.inj j.val)
        = g ≫ 𝟙 d.pt ≫ Cofan.IsColimit.desc hd (fun j ↦ c.inj j.val) := by rw [Category.id_comp]
    _ = g ≫ (∑ j : ↥s, proj j ≫ d.inj j) ≫ Cofan.IsColimit.desc hd (fun j ↦ c.inj j.val) := by
          rw [hid]
    _ = ∑ j : ↥s, g ≫ proj j ≫ d.inj j ≫ Cofan.IsColimit.desc hd (fun j ↦ c.inj j.val) := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = ∑ j : ↥s, (g ≫ proj j) ≫ c.inj j.val := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Cofan.IsColimit.fac, Category.assoc]
    _ = ∑ j ∈ s.attach, h j.val ≫ c.inj j.val := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [h, j.property]
    _ = ∑ j ∈ s, h j ≫ c.inj j := Finset.sum_attach s (fun j ↦ h j ≫ c.inj j)

/-- In a preadditive category, a finite sum of morphisms into distinct summands of a coproduct
vanishes only when every summand morphism vanishes. -/
theorem eq_zero_of_finset_sum_comp_inj_eq_zero {D : Type*} [Category* D] [Preadditive D]
    {J : Type*} {Y : J → D} {c : Cofan Y} (hc : IsColimit c) {X : D}
    {s : Finset J} {h : ∀ j : J, X ⟶ Y j}
    (hsum : ∑ j ∈ s, h j ≫ c.inj j = 0) {j₀ : J} (hj₀ : j₀ ∈ s) : h j₀ = 0 := by
  classical
  let π : c.pt ⟶ Y j₀ :=
    Cofan.IsColimit.desc hc fun k ↦ if hk : k = j₀ then eqToHom (by subst hk; rfl) else 0
  have h1 := congrArg (· ≫ π) hsum
  rw [Limits.zero_comp, Preadditive.sum_comp] at h1
  have hterm (j : J) : (h j ≫ c.inj j) ≫ π = if j = j₀ then h j₀ else 0 := by
    rw [Category.assoc, Cofan.IsColimit.fac]
    split_ifs with hk
    · subst hk; exact Category.comp_id _
    · exact Limits.comp_zero
  simpa [hterm, hj₀] using h1

/-- Comparison criterion for morphisms out of a coproduct: if `X₁` is `u`-compact in `D₁` and
`X₂` is `(u + 1)`-compact in `D₂`, and additive equivalences identify `Hom(X₁, Y₁ j)` with
`Hom(X₂, Y₂ j)` and `Hom(X₁, ∐ Y₁)` with `Hom(X₂, Z₂)` compatibly with a morphism
`θ : ∐ Y₂ ⟶ Z₂`, then postcomposition with `θ` is a bijection on morphisms out of `X₂`. -/
theorem bijective_postcomp_of_isCompactInCategory
    {D₁ : Type (u + 1)} [Category.{u + 1} D₁] [Preadditive D₁]
    {D₂ : Type (u + 2)} [Category.{u + 2} D₂] [Preadditive D₂]
    {X₁ : D₁} (hX₁ : IsCompactInCategory.{u} X₁)
    {X₂ : D₂} (hX₂ : IsCompactInCategory.{u + 1} X₂)
    {J : Type (u + 1)} [Small.{u} J]
    {Y₁ : J → D₁} {c₁ : Cofan Y₁} (hc₁ : IsColimit c₁)
    {Y₂ : J → D₂} {c₂ : Cofan Y₂} (hc₂ : IsColimit c₂)
    {Z₂ : D₂} (θ : c₂.pt ⟶ Z₂)
    (e : ∀ j : J, (X₁ ⟶ Y₁ j) ≃+ (X₂ ⟶ Y₂ j))
    (ec : (X₁ ⟶ c₁.pt) ≃+ (X₂ ⟶ Z₂))
    (compat : ∀ (j : J) (h : X₁ ⟶ Y₁ j), ec (h ≫ c₁.inj j) = e j h ≫ c₂.inj j ≫ θ) :
    Function.Bijective (fun g : X₂ ⟶ c₂.pt ↦ g ≫ θ) := by
  classical
  let c₂' : Cofan (fun j : ULift.{u + 2} J ↦ Y₂ j.down) :=
    Cofan.mk c₂.pt (fun j ↦ c₂.inj j.down)
  let hc₂' : IsColimit c₂' := Cofan.IsColimit.mk c₂'
    (fun t ↦ Cofan.IsColimit.desc hc₂ (fun j ↦ t.inj (ULift.up j)))
    (fun t j ↦ Cofan.IsColimit.fac hc₂ (fun k ↦ t.inj (ULift.up k)) j.down)
    (fun t m hm ↦ Cofan.IsColimit.hom_ext hc₂ _ _ fun j ↦
      (hm (ULift.up j)).trans (Cofan.IsColimit.fac hc₂ (fun k ↦ t.inj (ULift.up k)) j).symm)
  constructor
  · intro g₁ g₂ hEq
    dsimp only at hEq
    apply sub_eq_zero.mp
    have hgθ : (g₁ - g₂) ≫ θ = 0 := by rw [Preadditive.sub_comp, hEq, sub_self]
    obtain ⟨s', k', hk'⟩ := hX₂.exists_finset_sum_eq hc₂' (g₁ - g₂)
    let s : Finset J := s'.image ULift.down
    have hsum : g₁ - g₂ = ∑ j ∈ s, k' (ULift.up j) ≫ c₂.inj j := by
      rw [hk']
      have himg : ∑ j ∈ Finset.image ULift.down s', k' (ULift.up j) ≫ c₂.inj j =
          ∑ j ∈ s', k' (ULift.up j.down) ≫ c₂.inj j.down :=
        Finset.sum_image (fun a _ b _ h ↦ by cases a; cases b; cases h; rfl)
      exact himg.symm
    have hec : ec (∑ j ∈ s, (e j).symm (k' (ULift.up j)) ≫ c₁.inj j) = 0 := by
      rw [map_sum]
      have hterm (j : J) : ec ((e j).symm (k' (ULift.up j)) ≫ c₁.inj j) =
          (k' (ULift.up j) ≫ c₂.inj j) ≫ θ := by
        rw [compat, AddEquiv.apply_symm_apply, Category.assoc]
      simp_rw [hterm, ← Preadditive.sum_comp, ← hsum, hgθ]
    have hzero : ∑ j ∈ s, (e j).symm (k' (ULift.up j)) ≫ c₁.inj j = 0 :=
      ec.injective (hec.trans (map_zero ec).symm)
    rw [hsum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hk0 : (e j).symm (k' (ULift.up j)) = 0 :=
      eq_zero_of_finset_sum_comp_inj_eq_zero hc₁ hzero hj
    have hk0' : k' (ULift.up j) = 0 := by
      rw [← (e j).apply_symm_apply (k' (ULift.up j)), hk0, map_zero]
    rw [hk0', Limits.zero_comp]
  · intro w
    obtain ⟨s, h, hh⟩ := hX₁.exists_finset_sum_eq hc₁ (ec.symm w)
    refine ⟨∑ j ∈ s, e j (h j) ≫ c₂.inj j, ?_⟩
    dsimp only
    rw [Preadditive.sum_comp]
    have hterm (j : J) : (e j (h j) ≫ c₂.inj j) ≫ θ = ec (h j ≫ c₁.inj j) := by
      rw [Category.assoc, compat]
    simp_rw [hterm, ← map_sum, ← hh, ec.apply_symm_apply]

end HigherAlgebra.Triangulated
