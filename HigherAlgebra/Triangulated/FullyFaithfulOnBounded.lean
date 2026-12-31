module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import HigherAlgebra.CategoryTheory.BijectiveOnMaps
import Mathlib.Algebra.FiveLemma
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Full faithfulness of t-exact functors on bounded objects

Let `D` and `E` be triangulated categories with t-structures, and let `F` be a functor from
`D` to `E` that is t-exact and maps the first two maps of a distinguished triangle to the first
two maps of a distinguished triangle. Let `P` be a class of connective objects of `D`, called cells,
such that every object of `D` that is bounded on the right has a cell of lowest degree whose cofiber
has a better bound.

If `F` is bijective on the maps from the shifts of a cell to the shifts of an object of the heart,
then `F` is bijective on the maps from `X` to `Y` for all `X` bounded on the right and all `Y`
bounded on the left. We use the five lemma for the cells of `X` and for the truncations of `Y`. Maps
from `X` to `Y` are zero if the bounds are far enough apart, so an induction on the distance of
the bounds is enough.

The functor `F` need not come with a natural isomorphism to the shifts. So we use the five lemma for
the images of a triangle and of its rotations.

## Main result

* `HigherAlgebra.Triangulated.bijective_map_of_isLE_of_isGE`
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated
open scoped ZeroObject

namespace HigherAlgebra.Triangulated

variable {D E : Type*} [Category* D] [Category* E] [HasZeroObject D] [HasZeroObject E]
  [HasShift D ℤ] [HasShift E ℤ] [Preadditive D] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated D] [Pretriangulated E]

variable {F : D ⥤ E} {t : TStructure D} {t' : TStructure E}

section FiveLemma

/-- A distinguished triangle gives an exact sequence of the maps from an object. -/
private theorem exact_rightComp {T : Triangle D} (hT : T ∈ distTriang D) (X : D) :
    Function.Exact (Preadditive.rightComp X T.mor₁) (Preadditive.rightComp X T.mor₂) := fun f ↦
  ⟨fun hf ↦ (Triangle.coyoneda_exact₂ T hT f hf).imp fun _ h ↦ h.symm, by
    rintro ⟨g, rfl⟩
    change (g ≫ T.mor₁) ≫ T.mor₂ = 0
    rw [Category.assoc, comp_distTriang_mor_zero₁₂ T hT, comp_zero]⟩

/-- A distinguished triangle gives an exact sequence of the maps to an object. -/
private theorem exact_leftComp {T : Triangle D} (hT : T ∈ distTriang D) (Y : D) :
    Function.Exact (Preadditive.leftComp Y T.mor₂) (Preadditive.leftComp Y T.mor₁) := fun f ↦
  ⟨fun hf ↦ (Triangle.yoneda_exact₂ T hT f hf).imp fun _ h ↦ h.symm, by
    rintro ⟨g, rfl⟩
    change T.mor₁ ≫ T.mor₂ ≫ g = 0
    rw [comp_distTriang_mor_zero₁₂_assoc T hT, zero_comp]⟩

variable (hF : ∀ T ∈ distTriang D, ∃ δ, Triangle.mk (F.map T.mor₁) (F.map T.mor₂) δ ∈ distTriang E)

include hF in
/-- A functor that maps the first two maps of a distinguished triangle to the first two maps of a
distinguished triangle is additive. -/
private theorem additive_of_exists_distTriang : F.Additive := by
  have : F.PreservesZeroMorphisms := ⟨fun X Y ↦ by
    obtain ⟨_, h⟩ := hF _ (contractible_distinguished X)
    have h : F.map (𝟙 X) ≫ F.map (0 : X ⟶ 0) = 0 := comp_distTriang_mor_zero₁₂ _ h
    rw [F.map_id, Category.id_comp] at h
    rw [show (0 : X ⟶ Y) = (0 : X ⟶ 0) ≫ 0 by simp, F.map_comp, h, zero_comp]⟩
  have (X Y : D) : PreservesBinaryBiproduct X Y F := by
    have : Mono (F.biprodComparison X Y) := Preadditive.mono_of_cancel_zero _ fun φ hφ ↦ by
      have h₁ : φ ≫ F.map biprod.fst = 0 := by simpa using hφ =≫ biprod.fst
      have h₂ : φ ≫ F.map biprod.snd = 0 := by simpa using hφ =≫ biprod.snd
      obtain ⟨_, h⟩ := hF _ (binaryBiproductTriangle_distinguished X Y)
      obtain ⟨g, rfl⟩ : ∃ g, φ = g ≫ F.map biprod.inl := Triangle.coyoneda_exact₂ _ h φ h₂
      rw [Category.assoc, ← F.map_comp, biprod.inl_fst, F.map_id, Category.comp_id] at h₁
      rw [h₁, zero_comp]
    exact preservesBinaryBiproduct_of_mono_biprodComparison F
  have : PreservesBinaryBiproducts F := ⟨inferInstance⟩
  exact F.additive_of_preservesBinaryBiproducts

variable [F.Additive] {T : Triangle D} (hT : T ∈ distTriang D) {X Y : D}

include hF hT

/-- The five lemma for the maps from an object to a distinguished triangle. -/
private theorem bijective_map_to (h₀ : Function.Surjective (F.map : (X ⟶ T.obj₃⟦(-1 : ℤ)⟧) → _))
    (h₁ : Function.Bijective (F.map : (X ⟶ T.obj₁) → _))
    (h₃ : Function.Bijective (F.map : (X ⟶ T.obj₃) → _))
    (h₄ : Function.Injective (F.map : (X ⟶ T.obj₁⟦(1 : ℤ)⟧) → _)) :
    Function.Bijective (F.map : (X ⟶ T.obj₂) → _) := by
  have hT₀ := inv_rot_of_distTriang T hT
  have hT₁ := rot_of_distTriang T hT
  obtain ⟨_, h⟩ := hF T hT
  obtain ⟨_, h'⟩ := hF _ hT₀
  obtain ⟨_, h''⟩ := hF _ hT₁
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ F.mapAddHom F.mapAddHom F.mapAddHom F.mapAddHom F.mapAddHom
    (by ext; exact (F.map_comp _ _).symm) (by ext; exact (F.map_comp _ _).symm)
    (by ext; exact (F.map_comp _ _).symm) (by ext; exact (F.map_comp _ _).symm)
    (exact_rightComp hT₀ X) (exact_rightComp hT X) (exact_rightComp hT₁ X)
    (exact_rightComp h' _) (exact_rightComp h _) (exact_rightComp h'' _) h₀ h₁ h₃ h₄

/-- One half of the five lemma for the maps from a distinguished triangle to an object. -/
private theorem injective_map_from
    (h₄ : Function.Surjective (F.map : (T.obj₁⟦(1 : ℤ)⟧ ⟶ Y) → _))
    (h₃ : Function.Injective (F.map : (T.obj₃ ⟶ Y) → _))
    (h₁ : Function.Injective (F.map : (T.obj₁ ⟶ Y) → _)) :
    Function.Injective (F.map : (T.obj₂ ⟶ Y) → _) := by
  have hT₁ := rot_of_distTriang T hT
  obtain ⟨_, h⟩ := hF _ hT₁
  exact AddMonoidHom.injective_of_surjective_of_injective_of_injective
    _ _ _ _ (Preadditive.leftComp _ (F.map T.mor₂)) (Preadditive.leftComp _ (F.map T.mor₁))
    F.mapAddHom F.mapAddHom F.mapAddHom F.mapAddHom
    (by ext; exact (F.map_comp _ _).symm) (by ext; exact (F.map_comp _ _).symm)
    (by ext; exact (F.map_comp _ _).symm)
    (exact_leftComp hT₁ Y) (exact_leftComp hT Y) (exact_leftComp h _) h₄ h₃ h₁

/-- The other half of the five lemma for the maps from a distinguished triangle to an object. -/
private theorem surjective_map_from (h₃ : Function.Surjective (F.map : (T.obj₃ ⟶ Y) → _))
    (h₁ : Function.Surjective (F.map : (T.obj₁ ⟶ Y) → _))
    (h₀ : Function.Injective (F.map : (T.obj₃⟦(-1 : ℤ)⟧ ⟶ Y) → _)) :
    Function.Surjective (F.map : (T.obj₂ ⟶ Y) → _) := by
  have hT₀ := inv_rot_of_distTriang T hT
  obtain ⟨_, h⟩ := hF T hT
  obtain ⟨_, h'⟩ := hF _ hT₀
  exact AddMonoidHom.surjective_of_surjective_of_surjective_of_injective
    (Preadditive.leftComp Y T.mor₂) _ _ _ _ _ F.mapAddHom F.mapAddHom F.mapAddHom F.mapAddHom
    (by ext; exact (F.map_comp _ _).symm) (by ext; exact (F.map_comp _ _).symm)
    (by ext; exact (F.map_comp _ _).symm)
    (exact_leftComp hT₀ Y) (exact_leftComp h _) (exact_leftComp h' _) h₃ h₁ h₀

end FiveLemma

variable [F.Additive]
  (hF : ∀ T ∈ distTriang D, ∃ δ, Triangle.mk (F.map T.mor₁) (F.map T.mor₂) δ ∈ distTriang E)
  (hle : ∀ X n, t.IsLE X n → t'.IsLE (F.obj X) n) (hge : ∀ X n, t.IsGE X n → t'.IsGE (F.obj X) n)

include hle hge in
/-- If the bounds of `X` and `Y` do not meet, then all maps are zero in both categories. -/
private theorem bijective_of_lt {X Y : D} {m n : ℤ} (hX : t.IsLE X n) (hY : t.IsGE Y m)
    (h : n < m) : Function.Bijective (F.map : (X ⟶ Y) → _) := by
  have := hle X n hX
  have := hge Y m hY
  exact ⟨fun f g _ ↦ (t.zero f n m).trans (t.zero g n m).symm,
    fun f ↦ ⟨0, (F.map_zero _ _).trans (t'.zero f n m).symm⟩⟩

include hF hle hge in
/-- The maps from the shifts of a cell to an object that is bounded on the left. -/
private theorem bijective_from_cell {K : D} (hK : t.IsLE K 0)
    (h : ∀ Y, t.heart Y → ∀ a b : ℤ, a ≤ b → Function.Bijective (F.map : (K⟦a⟧ ⟶ Y⟦b⟧) → _))
    (a : ℤ) (k : ℕ) : ∀ (m : ℤ) (Y : D), t.IsGE Y m → -a - m < k →
      Function.Bijective (F.map : (K⟦a⟧ ⟶ Y) → _) := by
  have hK' : t.IsLE (K⟦a⟧) (-a) := t.isLE_shift K 0 a (-a)
  induction k with
  | zero => exact fun m Y hY hm ↦ bijective_of_lt hle hge hK' hY (by lia)
  | succ k ih =>
    intro m Y hY hm
    let T := (t.triangleLTGE (m + 1)).obj Y
    have hT : T ∈ distTriang D := t.triangleLTGE_distinguished (m + 1) Y
    have hT' := inv_rot_of_distTriang T hT
    have h₃ : t.IsGE T.obj₃ (m + 1) := t.isGE_truncGE_obj Y (m + 1) (m + 1)
    have h₃' : t.IsGE (T.obj₃⟦(-1 : ℤ)⟧) (m + 2) := t.isGE_shift T.obj₃ (m + 1) (-1) (m + 2)
    have h₁ : t.IsLE T.obj₁ m := t.isLE_truncLT_obj Y (m + 1) m
    have h₁' : t.IsGE T.obj₁ m := t.isGE₂ _ hT' m (t.isGE_of_ge (T.obj₃⟦(-1 : ℤ)⟧) m (m + 2)) hY
    -- The lowest cohomology of `Y` is a shift of an object of the heart.
    have key (b : ℤ) : Function.Bijective (F.map : (K⟦a⟧ ⟶ T.obj₁⟦b⟧) → _) := by
      obtain hb | hb := lt_or_ge (b - m) a
      · exact bijective_of_lt hle hge hK' (t.isGE_shift T.obj₁ m b (m - b)) (by lia)
      · exact (bijective_map_iff_of_iso F (.refl _)
          ((shiftFunctorAdd' D m (b - m) b (by lia)).app T.obj₁)).2
          (h _ ((t.mem_heart_iff _).2 ⟨t.isLE_shift T.obj₁ m m 0, t.isGE_shift T.obj₁ m m 0⟩) a
            (b - m) hb)
    have key₀ := (bijective_map_iff_of_iso F (.refl _) ((shiftFunctorZero D ℤ).app _)).1 (key 0)
    exact bijective_map_to hF hT (ih (m + 2) _ h₃' (by lia)).2 key₀ (ih (m + 1) _ h₃ (by lia))
      (key 1).1

/-- The middle object of a distinguished triangle can be replaced by an isomorphic object. -/
private theorem exists_distTriang_of_iso {T : Triangle D} (hT : T ∈ distTriang D) {X : D}
    (e : T.obj₂ ≅ X) : ∃ (f : T.obj₁ ⟶ X) (g : X ⟶ T.obj₃) (h : T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang D := by
  obtain ⟨X₁, X₂, X₃, f, g, h⟩ := T
  exact ⟨f ≫ e.hom, e.inv ≫ g, h, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp) (by simp))⟩

/-- Let `F` be a t-exact functor that maps the first two maps of a distinguished triangle to the
first two maps of a distinguished triangle. Let `P` be a class of cells: every object that is
bounded above by `0` is an extension of an object that is bounded above by `-1` by a cell. If `F` is
bijective on the maps from `K⟦a⟧` to `Y⟦b⟧` for all cells `K`, all objects `Y` of the heart and all
`a ≤ b`, then `F` is bijective on the maps from an object that is bounded above to an object that is
bounded below. -/
theorem bijective_map_of_isLE_of_isGE {F : D ⥤ E} {t : TStructure D} {t' : TStructure E}
    (P : ObjectProperty D)
    (hF : ∀ T ∈ distTriang D, ∃ δ, Triangle.mk (F.map T.mor₁) (F.map T.mor₂) δ ∈ distTriang E)
    (hle : ∀ X n, t.IsLE X n → t'.IsLE (F.obj X) n)
    (hge : ∀ X n, t.IsGE X n → t'.IsGE (F.obj X) n) (hP : ∀ K, P K → t.IsLE K 0)
    (hX : ∀ X, t.IsLE X 0 → ∃ (K Z : D) (f : K ⟶ X) (g : X ⟶ Z) (h : Z ⟶ K⟦(1 : ℤ)⟧),
      P K ∧ t.IsLE Z (-1) ∧ Triangle.mk f g h ∈ distTriang D)
    (h : ∀ K Y, P K → t.heart Y → ∀ a b : ℤ, a ≤ b →
      Function.Bijective (F.map : (K⟦a⟧ ⟶ Y⟦b⟧) → _))
    {X Y : D} {m n : ℤ} [t.IsLE X n] [t.IsGE Y m] : Function.Bijective (F.map : (X ⟶ Y) → _) := by
  have := additive_of_exists_distTriang hF
  replace hX (X : D) (n : ℤ) (hn : t.IsLE X n) : ∃ (K Z : D) (f : K⟦-n⟧ ⟶ X) (g : X ⟶ Z)
      (h : Z ⟶ K⟦-n⟧⟦(1 : ℤ)⟧), P K ∧ t.IsLE Z (n - 1) ∧ Triangle.mk f g h ∈ distTriang D := by
    obtain ⟨K, Z, f, g, h, hK, hZ, hT⟩ := hX (X⟦n⟧) (t.isLE_shift X n n 0)
    obtain ⟨f', g', h', hT'⟩ :=
      exists_distTriang_of_iso (Triangle.shift_distinguished _ hT (-n))
        ((shiftFunctorCompIsoId D n (-n) (by lia)).app X)
    exact ⟨K, Z⟦-n⟧, f', g', h', hK, t.isLE_shift Z (-1) (-n) (n - 1), hT'⟩
  suffices H : ∀ (k : ℕ) (n m : ℤ) (X Y : D), t.IsLE X n → t.IsGE Y m → n - m < k →
      Function.Bijective (F.map : (X ⟶ Y) → _) from
    H (n - m + 1).toNat n m X Y inferInstance inferInstance (by lia)
  intro k
  induction k with
  | zero => exact fun n m X Y hX hY hk ↦ bijective_of_lt hle hge hX hY (by lia)
  | succ k ih =>
    have cell (K Y : D) (hK : P K) (m a : ℤ) (hY : t.IsGE Y m) :
        Function.Bijective (F.map : (K⟦a⟧ ⟶ Y) → _) :=
      bijective_from_cell hF hle hge (hP K hK) (h K · hK) a (-a - m + 1).toNat m Y hY (by lia)
    have inj (n m : ℤ) (X Y : D) (hX' : t.IsLE X n) (hY : t.IsGE Y m) (hk : n - m < ↑(k + 1)) :
        Function.Injective (F.map : (X ⟶ Y) → _) := by
      obtain ⟨K, Z, f, g, h, hK, hZ, hT⟩ := hX X n hX'
      exact injective_map_from hF hT
        ((bijective_map_iff_of_iso F ((shiftFunctorAdd' D (-n) 1 _ rfl).app K) (.refl _)).1
          (cell K Y hK m _ hY)).2 (ih (n - 1) m Z Y hZ hY (by lia)).1 (cell K Y hK m _ hY).1
    intro n m X Y hX' hY hk
    refine ⟨inj n m X Y hX' hY hk, ?_⟩
    obtain ⟨K, Z, f, g, h, hK, hZ, hT⟩ := hX X n hX'
    exact surjective_map_from hF hT (ih (n - 1) m Z Y hZ hY (by lia)).2 (cell K Y hK m _ hY).2
      (inj n m (Z⟦(-1 : ℤ)⟧) Y (t.isLE_shift Z (n - 1) (-1) n) hY hk)

end HigherAlgebra.Triangulated
