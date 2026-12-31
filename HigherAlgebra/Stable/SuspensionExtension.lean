module

public import HigherAlgebra.Pointed.SuspensionFunctor
public import HigherAlgebra.Stable.SuspensionObjects
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import HigherAlgebra.Limits.ProductDiagrams
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Stable.ShiftFunctors
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# Extension of functors along suspensions

Let `C` and `D` be stable quasicategories. Let `P` be a class of objects of `C` that contains the
zero objects and the suspensions of its objects. Suppose that every object of `C` has an iterated
suspension in `P`. We extend functors from the full subcategory on `P` to `C`.

A functor preserves suspensions (`PreservesSuspensions`) if it sends suspension squares to
suspension squares. The main theorem `exists_extension_preservesSuspensions` says that families of
functors which preserve suspensions extend from `P` to `C`, relative to a given extension of a
subfamily. This is a lifting property against all monomorphisms.

For the proof let `Pₙ` be the class of the objects whose `n`-th suspension lies in `P`. A functor
`F` on `Pₙ` is extended to `Pₙ₊₁` by the loop objects of `F(Σx)`. The suspension squares of `x` give
the values that are already prescribed, and squares over the values at the vertex 11 can be extended
from any subcomplex. The new functor preserves suspensions, because its composite with the
suspension functor of `D` is homotopic to `F ∘ Σ`. In the end the extensions are glued.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceLeft_uncurry)
open HigherAlgebra.Limits HigherAlgebra.Pointed
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

/-- Let `j : X ⟶ C` be a map, for example the inclusion of a full subcategory. A map `F : X ⟶ D`
preserves suspensions if it sends each square of `X` that is a suspension square in `C` to a
suspension square of `D`. A suspension square is a cofiber sequence with a zero object at the
vertex 10. -/
@[expose] def PreservesSuspensions {X C D : SSet.{u}} (j : X ⟶ C) (F : X ⟶ D) : Prop :=
  ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsCofiberSequence (σ ≫ j) →
    IsZero C ((σ ≫ j).app (op ⦋0⦌) (squareShapeVertex 1 0)) →
      IsCofiberSequence (σ ≫ F) ∧ IsZero D ((σ ≫ F).app (op ⦋0⦌) (squareShapeVertex 1 0))

private abbrev Sq : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ Δ[1]

private noncomputable abbrev ev (i j : Fin 2) (C : SSet.{u}) : (ihom Sq.{u}).obj C ⟶ C :=
  evalAtVertex (squareShapeVertex i j) C

/-- A square is a suspension square. -/
private def Susp {C : SSet.{u}} (σ : Sq.{u} ⟶ C) : Prop :=
  IsCofiberSequence σ ∧ IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))

/-- The square that is a vertex of the function complex. -/
private noncomputable abbrev square {X C : SSet.{u}} (r : X ⟶ (ihom Sq.{u}).obj C) (x : X _⦋0⦌) :
    Sq.{u} ⟶ C :=
  (SSet.functionSpaceVertexEquiv _ C).symm (r.app (op ⦋0⦌) x)

/-! ### Suspension squares -/

section Squares

variable {C D : SSet.{u}}

/-- An object `y` is a suspension of `x` if and only if there is a suspension square from `x` to
`y`. -/
theorem isSuspension_iff_exists_isSuspensionSquare {x y : C _⦋0⦌} :
    IsSuspension x y ↔ ∃ q, IsSuspensionSquare x y q := by
  rw [(SSet.functionSpaceVertexEquiv _ C).surjective.exists]
  simp only [isSuspensionSquare_iff, Equiv.symm_apply_apply,
    evalAtVertex_app_functionSpaceVertexEquiv]
  rfl

/-- The suspension functor takes each object to a suspension of it. -/
theorem _root_.HigherAlgebra.Pointed.IsSuspensionSection.isSuspension
    {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    (hs : IsSuspensionSection s) (x : C _⦋0⦌) :
    IsSuspension x ((suspension s).app (op ⦋0⦌) x) :=
  isSuspension_iff_exists_isSuspensionSquare.2 ⟨_, hs.isSuspensionSquare x⟩

private theorem exists_isSuspensionSquare_iff {q : ((ihom Sq.{u}).obj C) _⦋0⦌} :
    (∃ X S, IsSuspensionSquare X S q) ↔ Susp ((SSet.functionSpaceVertexEquiv _ C).symm q) := by
  obtain ⟨σ, rfl⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective q
  simp only [isSuspensionSquare_iff, Equiv.symm_apply_apply,
    evalAtVertex_app_functionSpaceVertexEquiv]
  exact ⟨fun ⟨_, _, h, h', _⟩ ↦ ⟨h, h'⟩, fun h ↦ ⟨_, _, h.1, h.2, rfl, rfl⟩⟩

variable [C.Quasicategory] [D.Quasicategory]

private theorem Susp.congr {σ τ : Sq.{u} ⟶ C} (hσ : Susp σ) (h : AreHomotopic σ τ) : Susp τ :=
  ⟨⟨isZero_of_nonempty_iso hσ.1.1 (h.iso_app_zero _),
    (isPushoutSquare_iff_of_areHomotopic h).1 hσ.1.2⟩,
    isZero_of_nonempty_iso hσ.2 (h.iso_app_zero _)⟩

private theorem susp_comp_iff {F : C ⟶ D} (hF : SSet.categoricalEquivalences F)
    (σ : Sq.{u} ⟶ C) : Susp (σ ≫ F) ↔ Susp σ :=
  and_congr (and_congr (isZero_app_iff_of_categoricalEquivalences hF _)
    (isPushoutSquare_comp_iff_of_categoricalEquivalences hF σ))
      (isZero_app_iff_of_categoricalEquivalences hF _)

variable {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

private theorem categoricalEquivalences_suspension (hC : IsStable C) (hs : IsSuspensionSection s) :
    SSet.categoricalEquivalences (suspension s) := by
  obtain ⟨t, ht⟩ := exists_isLoopSection hC.1 hC.hasFiber
  exact (SSet.categoricalEquivalences_iff_exists_inverse _).2 ⟨loopFunctor t,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (hC.areHomotopic_suspension_comp_loopFunctor hs ht),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (hC.areHomotopic_loopFunctor_comp_suspension hs ht)⟩

/-- In a family of suspension squares, the vertex 11 is the suspension of the vertex 00. -/
private theorem areHomotopic_suspension (hC : IsStable C) (hs : IsSuspensionSection s)
    {K : SSet.{u}} (G : K ⟶ (ihom Sq.{u}).obj C) (hG : ∀ x, Susp (square G x)) :
    AreHomotopic (G ≫ ev 1 1 C) ((G ≫ ev 0 0 C) ≫ suspension s) := by
  have h₁ := range_le_suspensionSquares G fun x ↦ exists_isSuspensionSquare_iff.2 (hG x)
  have h₂ := range_le_suspensionSquares ((G ≫ ev 0 0 C) ≫ s) fun x ↦
    ⟨_, _, hs.isSuspensionSquare _⟩
  have := (areHomotopic_of_comp_trivialKanFibration
    (trivialKanFibrations_suspensionSquares hC.1 hC.hasCofiber)
    (f := SSet.Subcomplex.lift _ h₁) (g := SSet.Subcomplex.lift _ h₂) (by
      rw [SSet.Subcomplex.lift_ι_assoc, SSet.Subcomplex.lift_ι_assoc, Category.assoc,
        hs.comp_evalAtVertex_zero_zero, Category.comp_id])).comp_right
      ((suspensionSquares C).ι ≫ ev 1 1 C)
  rwa [SSet.Subcomplex.lift_ι_assoc, SSet.Subcomplex.lift_ι_assoc, Category.assoc] at this

end Squares

/-! ### Families of squares -/

section Families

variable {X Y A B D : SSet.{u}}

/-- Apply a family of functors to a family of squares. -/
private noncomputable def applyFamily (r : X ⟶ (ihom Sq.{u}).obj Y) (F : Y ⊗ B ⟶ D) :
    X ⊗ B ⟶ (ihom Sq.{u}).obj D :=
  curry ((α_ Sq.{u} X B).inv ≫ uncurry r ▷ B ≫ F)

private theorem applyFamily_ev (r : X ⟶ (ihom Sq.{u}).obj Y) (F : Y ⊗ B ⟶ D) (i j : Fin 2) :
    applyFamily r F ≫ ev i j D = (r ≫ ev i j Y) ▷ B ≫ F := by
  rw [comp_evalAtVertex, comp_evalAtVertex, applyFamily, uncurry_curry]
  simp only [← Category.assoc]
  congr 1

private theorem square_applyFamily (r : X ⟶ (ihom Sq.{u}).obj Y) (F : Y ⊗ B ⟶ D)
    (z : (X ⊗ B) _⦋0⦌) : square (applyFamily r F) z = square r z.1 ≫ sliceLeft F z.2 := by
  rw [square, square, ← sliceLeft_uncurry, ← sliceLeft_uncurry, applyFamily, uncurry_curry]
  simp only [sliceLeft, ← Category.assoc]
  congr 1

private theorem whiskerRight_applyFamily {X' : SSet.{u}} (k : X' ⟶ X)
    (r : X ⟶ (ihom Sq.{u}).obj Y) (F : Y ⊗ B ⟶ D) :
    k ▷ B ≫ applyFamily r F = applyFamily (k ≫ r) F := by
  apply uncurry_injective
  simp only [applyFamily, uncurry_natural_left, uncurry_curry]
  simp

private theorem whiskerLeft_applyFamily (r : X ⟶ (ihom Sq.{u}).obj Y) (i : A ⟶ B)
    (F : Y ⊗ B ⟶ D) : X ◁ i ≫ applyFamily r F = applyFamily r (Y ◁ i ≫ F) := by
  rw [applyFamily, applyFamily, ← curry_natural_left, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc]

private theorem applyFamily_map {Y' : SSet.{u}} (r : X ⟶ (ihom Sq.{u}).obj Y) (k : Y ⟶ Y')
    (F : Y' ⊗ B ⟶ D) : applyFamily (r ≫ (ihom Sq.{u}).map k) F = applyFamily r (k ▷ B ≫ F) := by
  rw [applyFamily, applyFamily, uncurry_natural_right, comp_whiskerRight, Category.assoc]

/-- The members of the restriction of a family of functors along a map `k` are the restrictions of
its members. -/
theorem sliceLeft_whiskerRight (k : X ⟶ Y) (F : Y ⊗ B ⟶ D) (b : B _⦋0⦌) :
    sliceLeft (k ▷ B ≫ F) b = k ≫ sliceLeft F b := by
  simp only [sliceLeft, ← Category.assoc]
  congr 1

end Families

/-! ### One step of the extension -/

section Step

variable {C D : SSet.{u}} {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

/-- Data for the extension from `U` to `V`. The suspension squares of the objects of `U` and `V`
lie in `U` and `V`, and the suspensions of the objects of `V` lie in `U`. -/
private structure Step (s : C ⟶ (ihom Sq.{u}).obj C) (U V : C.Subcomplex) where
  le : U ≤ V
  rU : (U : SSet.{u}) ⟶ (ihom Sq.{u}).obj (U : SSet.{u})
  rV : (V : SSet.{u}) ⟶ (ihom Sq.{u}).obj (V : SSet.{u})
  hU : rU ≫ (ihom Sq).map U.ι = U.ι ≫ s
  hV : rV ≫ (ihom Sq).map V.ι = V.ι ≫ s
  g : (V : SSet.{u}) ⟶ (U : SSet.{u})
  hg : g ≫ U.ι = V.ι ≫ suspension s

private theorem comp_ev {U : C.Subcomplex} {r : (U : SSet.{u}) ⟶ (ihom Sq.{u}).obj (U : SSet.{u})}
    (hr : r ≫ (ihom Sq).map U.ι = U.ι ≫ s) (i j : Fin 2) :
    (r ≫ ev i j _) ≫ U.ι = U.ι ≫ s ≫ ev i j C := by
  rw [← reassoc_of% hr]
  rfl

private theorem comp_ev_zero (hs : IsSuspensionSection s) {U : C.Subcomplex}
    {r : (U : SSet.{u}) ⟶ (ihom Sq.{u}).obj (U : SSet.{u})}
    (hr : r ≫ (ihom Sq).map U.ι = U.ι ≫ s) : r ≫ ev 0 0 _ = 𝟙 _ := by
  apply (cancel_mono U.ι).1
  rw [comp_ev hr, hs.comp_evalAtVertex_zero_zero, Category.comp_id, Category.id_comp]

private theorem susp_square (hs : IsSuspensionSection s) {U : C.Subcomplex}
    {r : (U : SSet.{u}) ⟶ (ihom Sq.{u}).obj (U : SSet.{u})}
    (hr : r ≫ (ihom Sq).map U.ι = U.ι ≫ s) (x : (U : SSet.{u}) _⦋0⦌) :
    Susp (square r x ≫ U.ι) := by
  have h : square r x ≫ U.ι = square s x.1 := by
    have h₁ : square (r ≫ (ihom Sq).map U.ι) x = square r x ≫ U.ι := by
      rw [square, square, ← sliceLeft_uncurry, ← sliceLeft_uncurry, uncurry_natural_right]
      simp only [sliceLeft, Category.assoc]
    rw [← h₁, hr]
    rfl
  rw [h]
  exact exists_isSuspensionSquare_iff.1 ⟨_, _, hs.isSuspensionSquare _⟩

namespace Step

variable {U V : C.Subcomplex}

private theorem g_comp (e : Step s U V) :
    e.g ≫ SSet.Subcomplex.homOfLE e.le = e.rV ≫ ev 1 1 _ := by
  apply (cancel_mono V.ι).1
  rw [comp_ev e.hV, Category.assoc, SSet.Subcomplex.homOfLE_ι, e.hg]
  rfl

private theorem comp_g (e : Step s U V) :
    SSet.Subcomplex.homOfLE e.le ≫ e.g = e.rU ≫ ev 1 1 _ := by
  apply (cancel_mono U.ι).1
  rw [comp_ev e.hU, Category.assoc, e.hg, ← Category.assoc, SSet.Subcomplex.homOfLE_ι]
  rfl

private theorem r_comp (e : Step s U V) :
    e.rU ≫ (ihom Sq).map (SSet.Subcomplex.homOfLE e.le) =
      SSet.Subcomplex.homOfLE e.le ≫ e.rV := by
  have : Mono ((ihom Sq.{u}).map V.ι) := inferInstance
  apply (cancel_mono ((ihom Sq.{u}).map V.ι)).1
  rw [Category.assoc, Category.assoc, e.hV, ← Functor.map_comp, SSet.Subcomplex.homOfLE_ι, e.hU,
    SSet.Subcomplex.homOfLE_ι_assoc]

variable [C.Quasicategory] [D.Quasicategory]

/-- A family `G` of suspension squares on `V` over `F ∘ Σ`, where `F` preserves suspensions on `U`,
gives a functor on `V` that preserves suspensions. -/
private theorem preservesSuspensions (hC : IsStable C) (hD : IsStable D)
    (hs : IsSuspensionSection s) (e : Step s U V) (G : (V : SSet.{u}) ⟶ (ihom Sq.{u}).obj D)
    (hG : ∀ x, Susp (square G x)) (F : (U : SSet.{u}) ⟶ D) (hF : PreservesSuspensions U.ι F)
    (h : G ≫ ev 1 1 D = e.g ≫ F) : PreservesSuspensions V.ι (G ≫ ev 0 0 D) := by
  obtain ⟨t, ht⟩ := exists_isSuspensionSection hD.1 hD.hasCofiber
  intro σ hσ hσ'
  have h₁ : Susp ((σ ≫ e.g) ≫ U.ι) := by
    rw [Category.assoc, e.hg, ← Category.assoc]
    exact (susp_comp_iff (categoricalEquivalences_suspension hC hs) _).2 ⟨hσ, hσ'⟩
  have h₂ : Susp ((σ ≫ e.g) ≫ F) := hF _ h₁.1 h₁.2
  have h₃ := areHomotopic_suspension hD ht (σ ≫ G) fun x ↦ hG (σ.app _ x)
  rw [Category.assoc, h, ← Category.assoc] at h₃
  have h₄ := (susp_comp_iff (categoricalEquivalences_suspension hD ht) _).1 (h₂.congr h₃)
  rwa [Category.assoc] at h₄

/-- Extension of a family of functors from `U` to `V`, relative to a subfamily on `V`. -/
private theorem exists_extension (hC : IsStable C) (hD : IsStable D) (hs : IsSuspensionSection s)
    (e : Step s U V) {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (a : (V : SSet.{u}) ⊗ A ⟶ D)
    (b : (U : SSet.{u}) ⊗ B ⟶ D) (w : SSet.Subcomplex.homOfLE e.le ▷ A ≫ a = _ ◁ i ≫ b)
    (ha : ∀ x, PreservesSuspensions V.ι (sliceLeft a x))
    (hb : ∀ x, PreservesSuspensions U.ι (sliceLeft b x)) :
    ∃ c : (V : SSet.{u}) ⊗ B ⟶ D, _ ◁ i ≫ c = a ∧ SSet.Subcomplex.homOfLE e.le ▷ B ≫ c = b ∧
      ∀ x, PreservesSuspensions V.ι (sliceLeft c x) := by
  let k := SSet.Subcomplex.homOfLE e.le
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) k i
  have hm : Mono pp.ι := SSet.mono_pushoutProduct pp
  let T₀ : pp.pt ⟶ (ihom Sq.{u}).obj D :=
    pp.isPushout.desc (applyFamily e.rV a) (applyFamily e.rU b) (by
      change k ▷ _ ≫ applyFamily e.rV a = _ ◁ i ≫ applyFamily e.rU b
      rw [whiskerRight_applyFamily, ← e.r_comp, applyFamily_map, w, whiskerLeft_applyFamily])
  have t₁ : pp.inl ≫ T₀ = applyFamily e.rV a := pp.isPushout.inl_desc _ _ _
  have t₂ : pp.inr ≫ T₀ = applyFamily e.rU b := pp.isPushout.inr_desc _ _ _
  have s₁ : pp.inl ≫ pp.ι = _ ◁ i := pp.inl_ι
  have s₂ : pp.inr ≫ pp.ι = k ▷ _ := pp.inr_ι
  have hz (z : pp.pt _⦋0⦌) : Susp (square T₀ z) := by
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := Limits.Types.eq_or_eq_of_isPushout
      (pp.isPushout.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) z
    · have h : square T₀ (pp.inl.app _ y) = square (applyFamily e.rV a) y := by
        rw [← t₁]
        rfl
      have h' := susp_square hs e.hV y.1
      exact h ▸ square_applyFamily e.rV a y ▸ ha _ _ h'.1 h'.2
    · have h : square T₀ (pp.inr.app _ y) = square (applyFamily e.rU b) y := by
        rw [← t₂]
        rfl
      have h' := susp_square hs e.hU y.1
      exact h ▸ square_applyFamily e.rU b y ▸ hb _ _ h'.1 h'.2
  have hT : T₀ ≫ ev 1 1 D = pp.ι ≫ e.g ▷ B ≫ b := by
    apply pp.isPushout.hom_ext
    · rw [reassoc_of% t₁, reassoc_of% s₁, applyFamily_ev, ← e.g_comp, comp_whiskerRight,
        Category.assoc, w, whisker_exchange_assoc]
    · rw [reassoc_of% t₂, reassoc_of% s₂, applyFamily_ev, ← e.comp_g, comp_whiskerRight,
        Category.assoc]
  let T₁ : pp.pt ⟶ (suspensionSquares D : SSet.{u}) := SSet.Subcomplex.lift T₀
    (range_le_suspensionSquares T₀ fun z ↦ exists_isSuspensionSquare_iff.2 (hz z))
  have hT₁ : T₁ ≫ (suspensionSquares D).ι = T₀ := SSet.Subcomplex.lift_ι _ _
  have hr := hD.trivialKanFibrations_suspensionSquares_one_one
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr
  have := hr pp.ι hm
  have sq : CommSq T₁ pp.ι ((suspensionSquares D).ι ≫ ev 1 1 D) (e.g ▷ B ≫ b) :=
    ⟨by rw [reassoc_of% hT₁, hT]⟩
  let T := sq.lift ≫ (suspensionSquares D).ι
  have h₂ : pp.ι ≫ T = T₀ := by rw [sq.fac_left_assoc, hT₁]
  have h₃ : T ≫ ev 1 1 D = e.g ▷ B ≫ b := by rw [Category.assoc, sq.fac_right]
  refine ⟨T ≫ ev 0 0 D, ?_, ?_, fun x ↦ ?_⟩
  · rw [← s₁, Category.assoc, reassoc_of% h₂, reassoc_of% t₁, applyFamily_ev,
      comp_ev_zero hs e.hV, id_whiskerRight, Category.id_comp]
  · change k ▷ B ≫ _ = _
    rw [← s₂, Category.assoc, reassoc_of% h₂, reassoc_of% t₂, applyFamily_ev,
      comp_ev_zero hs e.hU, id_whiskerRight, Category.id_comp]
  · refine e.preservesSuspensions hC hD hs (sliceLeft T x) (fun y ↦ ?_) _ (hb x) ?_
    · have h := isSuspensionSquare_of_mem (sq.lift.app _ (y, x))
      have h' : (sliceLeft T x).app _ y = (sq.lift.app _ (y, x)).1 :=
        (sliceLeft_app_zero T y x).trans rfl
      rw [← h'] at h
      exact exists_isSuspensionSquare_iff.1 ⟨_, _, h⟩
    · rw [← sliceLeft_whiskerRight, ← h₃]
      rfl

end Step

end Step

/-! ### The classes of the objects with a suspension in `P` -/

section Tower

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
  {P : ObjectProperty C.HomotopyCategory}

omit [C.Quasicategory] in
/-- Let `F` be a functor that preserves suspensions. Then `F` sends the suspension of a square to a
fiber sequence if and only if it sends the square to a fiber sequence. -/
theorem PreservesSuspensions.isFiberSequence_suspension_comp_iff (hD : IsStable D)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    (hs : IsSuspensionSection s) {F : C ⟶ D} (hF : PreservesSuspensions (𝟙 C) F)
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsFiberSequence ((σ ≫ suspension s) ≫ F) ↔ IsFiberSequence (σ ≫ F) := by
  obtain ⟨t, ht⟩ := exists_isSuspensionSection hD.1 hD.hasCofiber
  have h := areHomotopic_suspension hD ht (s ≫ (ihom Sq.{u}).map F) fun x ↦ by
    have e : square (s ≫ (ihom Sq.{u}).map F) x = square s x ≫ F := by
      rw [square, square, ← sliceLeft_uncurry, ← sliceLeft_uncurry, uncurry_natural_right]
      simp only [sliceLeft, Category.assoc]
    have h' := exists_isSuspensionSquare_iff.1 ⟨_, _, hs.isSuspensionSquare x⟩
    rw [e]
    exact hF _ (by rw [Category.comp_id]; exact h'.1) (by rw [Category.comp_id]; exact h'.2)
  have e₀ : (s ≫ (ihom Sq.{u}).map F) ≫ ev 0 0 D = F := by
    change (s ≫ ev 0 0 C) ≫ F = F
    rw [hs.comp_evalAtVertex_zero_zero, Category.id_comp]
  have e₁ : (s ≫ (ihom Sq.{u}).map F) ≫ ev 1 1 D = suspension s ≫ F := rfl
  rw [e₀, e₁] at h
  rw [Category.assoc, isFiberSequence_iff_of_areHomotopic (h.comp_left σ), ← Category.assoc,
    isFiberSequence_comp_iff_of_categoricalEquivalences (categoricalEquivalences_suspension hD ht)]

/-- If `y` is the suspension of `x`, then `x` lies in `P[-(n + 1)]` if and only if `y` lies in
`P[-n]`. -/
theorem IsSuspension.shift_neg_succ_iff (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms)
    {x y : C _⦋0⦌} (h : IsSuspension x y) (n : ℕ) :
    shift P (-(n + 1 : ℕ)) (mk x) ↔ shift P (-n) (mk y) := by
  rw [← h.shift_one_iff hC (isClosedUnderIsomorphisms_shift hC hP _), shift_shift hC hP]
  norm_num

omit [C.Quasicategory] in
private theorem square_suspensionSection {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    (hs : IsSuspensionSection s) (x : C _⦋0⦌) :
    Susp (square s x) ∧ (square s x).app (op ⦋0⦌) (squareShapeVertex 0 0) = x ∧
      (square s x).app (op ⦋0⦌) (squareShapeVertex 1 1) = (suspension s).app (op ⦋0⦌) x := by
  have h := hs.isSuspensionSquare x
  obtain ⟨-, -, h₀, h₁⟩ := isSuspensionSquare_iff.1 h
  obtain ⟨ρ, hρ⟩ := (SSet.functionSpaceVertexEquiv _ C).surjective (s.app _ x)
  rw [← hρ, evalAtVertex_app_functionSpaceVertexEquiv] at h₀ h₁
  refine ⟨exists_isSuspensionSquare_iff.1 ⟨_, _, h⟩, ?_⟩
  rw [square, ← hρ, Equiv.symm_apply_apply]
  exact ⟨h₀, h₁⟩

private theorem shift_antitone (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms)
    (h₁ : shift P 1 ≤ P) : Antitone (shift P) := by
  refine antitone_int_of_succ_le fun n ↦ ?_
  have := shift_mono h₁ n
  rwa [shift_shift hC hP, add_comm] at this

/-- Suppose that `P` is closed under suspension and that every object is a shift of an object of
`P`. Then the image of a simplicial set with finitely many vertices lies in some `P[-n]`. -/
theorem exists_range_le_fullSubcategory_shift (hC : IsStable C)
    (hP : P.IsClosedUnderIsomorphisms) (h₁ : shift P 1 ≤ P)
    (hb : ∀ x : C _⦋0⦌, ∃ n : ℤ, shift P n (mk x)) {K : SSet.{u}} [Finite (K _⦋0⦌)] (f : K ⟶ C) :
    ∃ n : ℕ, SSet.Subcomplex.range f ≤ fullSubcategory C (shift P (-n)) := by
  choose N hN using hb
  obtain ⟨n, hn⟩ := (Set.finite_range fun x : K _⦋0⦌ ↦ (N (f.app _ x)).natAbs).bddAbove
  refine ⟨n, range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_⟩
  have := hn ⟨x, rfl⟩
  exact shift_antitone hC hP h₁ (by dsimp only at this; lia) _ (hN (f.app _ x))

private theorem shift_neg_of_isZero (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms)
    (h₀ : ∀ z, IsZero C z → P (mk z)) (n : ℕ) {z : C _⦋0⦌} (hz : IsZero C z) :
    shift P (-n) (mk z) := by
  obtain ⟨s, hs⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  induction n generalizing z with
  | zero => simpa only [Nat.cast_zero, neg_zero, shift_zero hC hP] using h₀ z hz
  | succ n ih =>
    exact ((hs.isSuspension z).shift_neg_succ_iff hC hP n).2 (ih
      ((isZero_app_iff_of_categoricalEquivalences (categoricalEquivalences_suspension hC hs) z).2
        hz))

omit [C.Quasicategory] in
/-- The suspension squares of the objects of a class lie in it. -/
private theorem exists_restrict {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    (hs : IsSuspensionSection s) (R : ObjectProperty C.HomotopyCategory)
    (h₀ : ∀ z, IsZero C z → R (mk z))
    (h₁ : ∀ x, R (mk x) → R (mk ((suspension s).app (op ⦋0⦌) x))) :
    ∃ r : (fullSubcategory C R : SSet.{u}) ⟶ (ihom Sq.{u}).obj (fullSubcategory C R : SSet.{u}),
      r ≫ (ihom Sq).map (fullSubcategory C R).ι = (fullSubcategory C R).ι ≫ s := by
  have hr : SSet.Subcomplex.range (uncurry ((fullSubcategory C R).ι ≫ s)) ≤
      fullSubcategory C R := by
    refine range_le_fullSubcategory_of_vertices R _ ?_
    rintro ⟨q, x⟩
    have hx : R (mk x.1) := (mem_fullSubcategory_obj_zero _ _).1 x.2
    have e : (uncurry ((fullSubcategory C R).ι ≫ s)).app _ (q, x) = (square s x.1).app _ q := by
      rw [← sliceLeft_app_zero, sliceLeft_uncurry]
      rfl
    obtain ⟨h, h₀₀, h₁₁⟩ := square_suspensionSection hs x.1
    rw [e]
    obtain ⟨a, b⟩ := q
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective a
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective b
    change R (mk ((square s x.1).app _ (squareShapeVertex i j)))
    fin_cases i <;> fin_cases j
    · exact h₀₀.symm ▸ hx
    · exact h₀ _ h.1.1
    · exact h₀ _ h.2
    · exact h₁₁.symm ▸ h₁ _ hx
  refine ⟨curry (SSet.Subcomplex.lift _ hr), ?_⟩
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, SSet.Subcomplex.lift_ι]

private theorem exists_step (hC : IsStable C) (hP : P.IsClosedUnderIsomorphisms)
    (h₁ : shift P 1 ≤ P) (h₀ : ∀ z, IsZero C z → P (mk z))
    {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s) (n : ℕ) :
    Nonempty (Step s (fullSubcategory C (shift P (-n)))
      (fullSubcategory C (shift P (-(n + 1 : ℕ))))) := by
  have h (n : ℕ) (x : C _⦋0⦌) := (hs.isSuspension x).shift_neg_succ_iff hC hP n
  have h' (n : ℕ) : shift P (-n) ≤ shift P (-(n + 1 : ℕ)) := shift_antitone hC hP h₁ (by lia)
  have hr (n : ℕ) := exists_restrict hs (shift P (-n)) (fun z ↦ shift_neg_of_isZero hC hP h₀ n)
    fun x hx ↦ (h n x).1 (h' n _ hx)
  obtain ⟨rU, hU⟩ := hr n
  obtain ⟨rV, hV⟩ := hr (n + 1)
  exact ⟨⟨fun _ _ hx v ↦ h' n _ (hx v), rU, rV, hU, hV, SSet.Subcomplex.lift _
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (h n _).1 ((mem_fullSubcategory_obj_zero _ _).1 x.2)), SSet.Subcomplex.lift_ι _ _⟩⟩

omit [C.Quasicategory] [D.Quasicategory] in
/-- Families of maps on an increasing sequence of subcomplexes can be glued. -/
private theorem exists_glue {B : SSet.{u}} (U : ℕ → C.Subcomplex) (hU : ∀ n, U n ≤ U (n + 1))
    (hc : ∀ (m) (x : C.obj m), ∃ n, x ∈ (U n).obj m) (c : ∀ n, (U n : SSet.{u}) ⊗ B ⟶ D)
    (w : ∀ n, SSet.Subcomplex.homOfLE (hU n) ▷ B ≫ c (n + 1) = c n) :
    ∃ f : C ⊗ B ⟶ D, ∀ n, (U n).ι ▷ B ≫ f = c n := by
  have hm : Monotone U := monotone_nat_of_le_succ hU
  have key (n k : ℕ) (hnk : n ≤ k) (m) (b : B.obj m) (x : C.obj m) (hx : x ∈ (U n).obj m) :
      (c k).app m (⟨x, hm hnk _ hx⟩, b) = (c n).app m (⟨x, hx⟩, b) := by
    induction k, hnk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [← ih, ← w k]
      rfl
  have key' (n k : ℕ) (m) (b : B.obj m) (x : C.obj m) (hx : x ∈ (U n).obj m)
      (hx' : x ∈ (U k).obj m) : (c k).app m (⟨x, hx'⟩, b) = (c n).app m (⟨x, hx⟩, b) := by
    rw [← key n _ (le_max_left n k) m b x hx, ← key k _ (le_max_right n k) m b x hx']
  choose N hN using hc
  let f : C ⊗ B ⟶ D :=
    { app m := ↾fun z ↦ (c (N m z.1)).app m (⟨z.1, hN m z.1⟩, z.2)
      naturality m m' g := by
        ext ⟨x, b⟩
        exact (key' _ _ m' (B.map g b) (C.map g x) ((U _).map g (hN m x)) _).trans
          (ConcreteCategory.congr_hom ((c (N m x)).naturality g)
            ((⟨x, hN m x⟩, b) : ((U (N m x) : SSet.{u}) ⊗ B).obj m)) }
  refine ⟨f, fun n ↦ ?_⟩
  ext m ⟨x, b⟩
  exact key' _ _ m b x.1 x.2 _

/-- **Extension along suspensions.** Let `C` and `D` be stable. Let `P` be a class of objects of
`C` that contains the zero objects and is closed under suspension, and suppose that every object of
`C` is a shift of an object of `P`. Let `i : A ⟶ B` be a monomorphism. Then a family of functors
`P ⟶ D` over `B` and a family of functors `C ⟶ D` over `A` which agree on `P` over `A` have a
common extension to a family of functors `C ⟶ D` over `B`. All these functors are required to
preserve suspensions. -/
theorem exists_extension_preservesSuspensions (hC : IsStable C) (hD : IsStable D)
    (hP : P.IsClosedUnderIsomorphisms) (h₁ : shift P 1 ≤ P) (h₀ : ∀ z, IsZero C z → P (mk z))
    (hb : ∀ x : C _⦋0⦌, ∃ n : ℤ, shift P n (mk x)) {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (a : C ⊗ A ⟶ D) (b : (fullSubcategory C P : SSet.{u}) ⊗ B ⟶ D)
    (w : (fullSubcategory C P).ι ▷ A ≫ a = _ ◁ i ≫ b)
    (ha : ∀ x, PreservesSuspensions (𝟙 C) (sliceLeft a x))
    (hb' : ∀ x, PreservesSuspensions (fullSubcategory C P).ι (sliceLeft b x)) :
    ∃ c : C ⊗ B ⟶ D, C ◁ i ≫ c = a ∧ (fullSubcategory C P).ι ▷ B ≫ c = b ∧
      ∀ x, PreservesSuspensions (𝟙 C) (sliceLeft c x) := by
  obtain ⟨s, hs⟩ := exists_isSuspensionSection hC.1 hC.hasCofiber
  let U (n : ℕ) : C.Subcomplex := fullSubcategory C (shift P (-n))
  let e (n : ℕ) : Step s (U n) (U (n + 1)) := (exists_step hC hP h₁ h₀ hs n).some
  have h (m) (x : C.obj m) : ∃ n, x ∈ (U n).obj m := by
    induction m using Opposite.rec with | op m =>
    induction m using SimplexCategory.rec with | _ m =>
    obtain ⟨n, hn⟩ := exists_range_le_fullSubcategory_shift hC hP h₁ hb (SSet.yonedaEquiv.symm x)
    exact ⟨n, hn _ ⟨SSet.stdSimplex.objEquiv.symm (𝟙 _), SSet.yonedaEquiv.apply_symm_apply x⟩⟩
  -- We replace `P` by the equal class `shift P (-0)`.
  suffices key : ∀ (b : (U 0 : SSet.{u}) ⊗ B ⟶ D), (U 0).ι ▷ A ≫ a = _ ◁ i ≫ b →
      (∀ x, PreservesSuspensions (U 0).ι (sliceLeft b x)) →
      ∃ c : C ⊗ B ⟶ D, C ◁ i ≫ c = a ∧ (U 0).ι ▷ B ≫ c = b ∧
        ∀ x, PreservesSuspensions (𝟙 C) (sliceLeft c x) by
    have hU : U 0 = fullSubcategory C P := by
      simp only [U, Nat.cast_zero, neg_zero, shift_zero hC hP]
    rw [hU] at key
    exact key b w hb'
  clear b w hb'
  intro b w hb'
  let X (n : ℕ) := {c : (U n : SSet.{u}) ⊗ B ⟶ D //
    (U n).ι ▷ A ≫ a = _ ◁ i ≫ c ∧ ∀ x, PreservesSuspensions (U n).ι (sliceLeft c x)}
  have step n (c : X n) : ∃ c' : X (n + 1),
      SSet.Subcomplex.homOfLE (e n).le ▷ B ≫ c'.1 = c.1 := by
    obtain ⟨c', k₁, k₂, k₃⟩ := (e n).exists_extension hC hD hs i ((U (n + 1)).ι ▷ A ≫ a) c.1
      (by rw [← comp_whiskerRight_assoc, SSet.Subcomplex.homOfLE_ι]; exact c.2.1)
      (fun x σ hσ ↦ by
        rw [sliceLeft_whiskerRight, ← Category.assoc]
        exact ha x _ (by rwa [Category.comp_id])) c.2.2
    exact ⟨⟨c', k₁.symm, k₃⟩, k₂⟩
  choose g hg using step
  let c : ∀ n, X n := fun n ↦ Nat.rec ⟨b, w, hb'⟩ g n
  obtain ⟨f, hf⟩ := exists_glue U (fun n ↦ (e n).le) h (fun n ↦ (c n).1) fun n ↦ hg n (c n)
  refine ⟨f, ?_, hf 0, fun x σ hσ hσ' ↦ ?_⟩
  · ext m ⟨x, y⟩
    obtain ⟨n, hx⟩ := h m x
    have h₂ := (c n).2.1
    rw [← hf n, whisker_exchange_assoc] at h₂
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ m)
      ((⟨x, hx⟩, y) : ((U n : SSet.{u}) ⊗ A).obj m)).symm
  · obtain ⟨n, hn⟩ := exists_range_le_fullSubcategory_shift hC hP h₁ hb σ
    rw [Category.comp_id] at hσ hσ'
    have h₂ := (c n).2.2 x (SSet.Subcomplex.lift σ hn) (by rwa [SSet.Subcomplex.lift_ι])
      (by rwa [SSet.Subcomplex.lift_ι])
    rwa [← hf n, sliceLeft_whiskerRight, SSet.Subcomplex.lift_ι_assoc] at h₂

end Tower

end HigherAlgebra.Stable
