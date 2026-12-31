module

public import HigherAlgebra.Quasicategory.FiberwiseRightAdjoints
public import HigherAlgebra.Spectra.Fiberwise
import HigherAlgebra.FiniteSpaces.PointedInduction
import HigherAlgebra.Presentable.StableFamilies
import HigherAlgebra.Quasicategory.SectionEquivalences
import HigherAlgebra.Spectra.FiberwiseFunctoriality
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations

/-!
# The universal property of the spectrum objects in the fibers

Let `p : X ⟶ S` and `q : E ⟶ S` be presentable fibrations of ∞-categories and suppose that the
fibers of `q` are stable. We consider the ∞-category of maps from `E` to `X` over `S` that preserve
Cartesian edges and have a left adjoint on each fiber. Let `u` be the evaluation of the spectrum
objects in the fibers of `p` at a zero-sphere. We show that composition with `u` is an equivalence
from the ∞-category of maps of this kind to `fiberwiseSpectra p` to the ∞-category of maps of this
kind to `X`.

The proof uses a section of the evaluation of the spectrum objects in the fibers of `q`. It gives a
family `T` of maps from `E` to `E` over `S`, indexed by the pointed finite spaces, whose value at
the zero-sphere is the identity. A map `g : E ⟶ X` is sent to the map from `E` to
`fiberwiseSpectra p` that corresponds to the family `T ≫ g`. This is a strict section of
composition with `u`. The other composite is equivalent to the identity. To show this, we compare
two maps from the spectrum objects in the fibers of `fiberwiseSpectra p` to `fiberwiseSpectra p`,
namely the evaluation at the zero-sphere and the composition with `u`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Quasicategory HigherAlgebra.Spectra
open HigherToposTheory.PresentableFibrations (IsPresentableFibration strictFiber)
open LeanFormalizations.Quasicategories (IsStableQuasicategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Presentable

variable {E X S : SSet.{u + 1}}

/-- The simplicial set of the maps from `E` to `X` over `S` that preserve Cartesian edges and have a
left adjoint on each fiber. -/
noncomputable abbrev rightAdjointsOver (q : E ⟶ S) (p : X ⟶ S) :
    (overMappingSpace (Over.mk q) (Over.mk p)).Subcomplex :=
  mapsOverSubcomplex q p (IsFiberwiseRightAdjoint q p)

local notation "P" => (Subcomplex.toSSet pointedFiniteSpaces)

variable {q : E ⟶ S} {p : X ⟶ S}

/-- The universal family of maps over `S` that are fiberwise right adjoints. -/
private noncomputable abbrev fam (q : E ⟶ S) (p : X ⟶ S) :
    E ⊗ (rightAdjointsOver q p : SSet.{u + 1}) ⟶ X :=
  mapsOverFamily q p (IsFiberwiseRightAdjoint q p)

/-- The value at a pointed finite space `x` of a map that corresponds to a family over `E`. -/
private theorem comp_eval_eq {B : SSet.{u + 1}} {t : E ⟶ fiberwiseSpectra q}
    {L : E ⊗ B ⟶ fiberwiseSpectra p} {f : E ⊗ B ⟶ X}
    (hL : P ◁ L ≫ fiberwiseSubdiagrams.ev P p (IsFiberSpectrum p) =
      (α_ P E B).inv ≫ ((P ◁ t ≫ fiberwiseSubdiagrams.ev P q (IsFiberSpectrum q)) ▷ B) ≫ f) (x) :
    L ≫ fiberwiseSpectra.eval p x = ((t ≫ fiberwiseSpectra.eval q x) ▷ B) ≫ f := by
  have h : lift (SSet.const x) (𝟙 (E ⊗ B)) ≫ (α_ P E B).inv = lift (SSet.const x) (𝟙 E) ▷ B := by
    ext1
    · ext1 <;> simp
    · simp
  rw [fiberwiseSubdiagrams.comp_eval, fiberwiseSubdiagrams.comp_eval, hL, reassoc_of% h,
    ← comp_whiskerRight_assoc]

/-- The family of maps that is given by composition with a section of the spectrum objects. -/
private theorem exists_transpose [S.Quasicategory] (hp : IsPresentableFibration.{u, u + 1} p)
    (hq : IsPresentableFibration.{u, u + 1} q) (hqs : ∀ s, IsStableQuasicategory (strictFiber q s))
    {t : E ⟶ fiberwiseSpectra q}
    (ht : ∀ x, IsFiberwiseRightAdjoint q q (t ≫ fiberwiseSpectra.eval q x)) :
    ∃ τ : (rightAdjointsOver q p : SSet.{u + 1}) ⟶
        (rightAdjointsOver q (fiberwiseSpectra.proj p) : SSet.{u + 1}),
      P ◁ (E ◁ τ ≫ fam q (fiberwiseSpectra.proj p)) ≫
          fiberwiseSubdiagrams.ev P p (IsFiberSpectrum p) =
        (α_ P E _).inv ≫ ((P ◁ t ≫ fiberwiseSubdiagrams.ev P q (IsFiberSpectrum q)) ▷ _) ≫
          fam q p := by
  let T := P ◁ t ≫ fiberwiseSubdiagrams.ev P q (IsFiberSpectrum q)
  obtain ⟨z⟩ := HigherAlgebra.FiniteSpaces.nonempty_zeroSphere.{u}
  have w₀ : fiberwiseSpectra.eval q z.1 ≫ q = fiberwiseSpectra.proj q :=
    fiberwiseSubdiagrams.eval_comp z.1
  have hT : T ≫ q = snd _ _ ≫ q := by
    rw [Category.assoc, fiberwiseSubdiagrams.ev_comp, whiskerLeft_snd_assoc]
    change _ ≫ t ≫ fiberwiseSpectra.proj q = _
    rw [← w₀, ← Category.assoc t, (ht z.1).choose]
  obtain ⟨L, hL, hLp⟩ := fiberwiseSubdiagrams.exists_lift (Q := IsFiberSpectrum p)
    ((α_ P E _).inv ≫ (T ▷ _) ≫ fam q p) (fst _ _ ≫ q) (by
      rw [Category.assoc, Category.assoc, mapsOverFamily_comp, whiskerRight_fst_assoc, hT]
      simp) fun a ↦ by
    have h : lift (𝟙 P) (SSet.const a) ≫ (α_ P E _).inv ≫ (T ▷ _) ≫ fam q p =
        (lift (𝟙 P) (SSet.const (t.app (op ⦋0⦌) a.1)) ≫
          fiberwiseSubdiagrams.ev P q (IsFiberSpectrum q)) ≫
            lift (𝟙 E) (SSet.const a.2) ≫ fam q p := by
      have h₁ : lift (𝟙 P) (SSet.const a) ≫ (α_ P E _).inv =
          lift (lift (𝟙 P) (SSet.const a.1)) (SSet.const a.2) := by
        ext1
        · ext1
          · simp
          · simp only [Category.assoc, associator_inv_fst_snd, lift_snd_assoc, lift_fst, lift_snd]
            rfl
        · simp only [Category.assoc, associator_inv_snd, lift_snd_assoc, lift_snd]
          rfl
      rw [reassoc_of% h₁, lift_whiskerRight_assoc, ← Category.assoc _ (lift _ _) (fam q p),
        comp_lift, Category.comp_id, SSet.comp_const, lift_whiskerLeft_assoc, SSet.const_comp]
    rw [h]
    exact IsFiberSpectrum.comp (fiberwiseSubdiagrams.prop_ev _) (prop_mapsOverFamily a.2)
  obtain ⟨τ, hτ⟩ := exists_whiskerLeft_mapsOverFamily
    (Q := IsFiberwiseRightAdjoint q (fiberwiseSpectra.proj p)) L hLp fun b ↦ by
    refine isFiberwiseRightAdjoint_of_forall_eval hp hq hqs fun x ↦ ?_
    rw [Category.assoc, comp_eval_eq hL]
    have h : lift (𝟙 E) (SSet.const b) ≫ (t ≫ fiberwiseSpectra.eval q x) ▷ _ ≫ fam q p =
        (t ≫ fiberwiseSpectra.eval q x) ≫ lift (𝟙 E) (SSet.const b) ≫ fam q p := by
      rw [lift_whiskerRight_assoc, Category.id_comp, ← Category.assoc _ (lift _ _), comp_lift,
        Category.comp_id, SSet.comp_const]
    rw [h]
    exact (ht x).comp (prop_mapsOverFamily b)
  exact ⟨τ, by rw [hτ, hL]⟩

/-- Let `t` be a strict section of `F : A ⟶ B` and let `j : A ⟶ C` be a functor such that functors
to `A` are equivalent if their composites with `j` are. Suppose that there is a functor `h : A ⟶ Z`
and functors `e₁, e₂ : Z ⟶ C` such that `h ≫ e₁ = j` and `h ≫ e₂ = F ≫ t ≫ j`. If `e₂` is an
equivalence, then so is `F`. -/
private theorem categoricalEquivalences_of_section {A B C Z : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] [C.Quasicategory] [Z.Quasicategory] {F : A ⟶ B} {t : B ⟶ A}
    (ht : t ≫ F = 𝟙 B) {j : A ⟶ C}
    (hj : ∀ f g : A ⟶ A, AreHomotopic (f ≫ j) (g ≫ j) → AreHomotopic f g) {h : A ⟶ Z}
    {e₁ e₂ : Z ⟶ C} (h₁ : h ≫ e₁ = j) (h₂ : h ≫ e₂ = F ≫ t ≫ j)
    (he : SSet.categoricalEquivalences e₂) : SSet.categoricalEquivalences F := by
  have k₁ : AreHomotopic ((F ≫ t) ≫ h) h := by
    refine areHomotopic_of_comp_categoricalEquivalences he ?_
    rw [Category.assoc, h₂, Category.assoc, reassoc_of% ht]
    exact .refl _
  have k₂ : AreHomotopic (F ≫ t) (𝟙 A) := by
    refine hj _ _ ?_
    have := k₁.comp_right e₁
    rwa [Category.assoc, h₁, ← Category.id_comp j] at this
  refine (categoricalEquivalences_iff_exists_inverse F).2 ⟨t,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 k₂, by rw [ht]⟩

/-- Let `p` and `q` be presentable fibrations and suppose that the fibers of `q` are stable.
Composition with the evaluation of the spectrum objects in the fibers of `p` at a zero-sphere is an
equivalence between the maps from `q` that preserve Cartesian edges and have a left adjoint on each
fiber. -/
theorem exists_categoricalEquivalences_rightAdjointsOver [E.Quasicategory] [X.Quasicategory]
    [S.Quasicategory] (hp : IsPresentableFibration.{u, u + 1} p)
    (hq : IsPresentableFibration.{u, u + 1} q) (hqs : ∀ s, IsStableQuasicategory (strictFiber q s))
    (z : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x}) :
    ∃ (ψ : (rightAdjointsOver q (fiberwiseSpectra.proj p) : SSet.{u + 1}) ⟶
          (rightAdjointsOver q p : SSet.{u + 1}))
        (τ : (rightAdjointsOver q p : SSet.{u + 1}) ⟶
          (rightAdjointsOver q (fiberwiseSpectra.proj p) : SSet.{u + 1})),
      E ◁ ψ ≫ mapsOverFamily _ _ _ =
          mapsOverFamily _ _ _ ≫ fiberwiseSpectra.eval p z.1 ∧
        τ ≫ ψ = 𝟙 _ ∧ SSet.categoricalEquivalences ψ := by
  let σ := fiberwiseSpectra.proj p
  have hσ := fiberwiseSpectra.isPresentableFibration_proj hp
  have hu : IsFiberwiseRightAdjoint σ p (fiberwiseSpectra.eval p z.1) :=
    fiberwiseSpectra.isFiberwiseRightAdjoint_eval hp z.1
  obtain ⟨t, ht, htx⟩ := exists_section_eval hq hqs z
  obtain ⟨τ, hτ⟩ := exists_transpose hp hq hqs htx
  obtain ⟨τ', hτ'⟩ := exists_transpose hσ hq hqs htx
  obtain ⟨ψ, hψ⟩ := exists_whiskerLeft_mapsOverFamily (a := q) (p := p)
    (Q := IsFiberwiseRightAdjoint q p) (fam q σ ≫ fiberwiseSpectra.eval p z.1)
    (by rw [Category.assoc, hu.choose, mapsOverFamily_comp]) fun b ↦ by
      rw [← Category.assoc]
      exact (prop_mapsOverFamily b).comp hu
  have hz : E ◁ τ ≫ fam q σ ≫ fiberwiseSpectra.eval p z.1 = fam q p := by
    rw [← Category.assoc, comp_eval_eq hτ, ht, id_whiskerRight, Category.id_comp]
  have hz' : E ◁ τ' ≫ fam q (fiberwiseSpectra.proj σ) ≫ fiberwiseSpectra.eval σ z.1 = fam q σ := by
    rw [← Category.assoc, comp_eval_eq hτ', ht, id_whiskerRight, Category.id_comp]
  have hτψ : τ ≫ ψ = 𝟙 _ := by
    apply mapsOverSubcomplex_hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hψ, hz, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  refine ⟨ψ, τ, hψ, hτψ, ?_⟩
  have hσσ := fiberwiseSpectra.isPresentableFibration_proj hσ
  have := hp.innerFibration
  have := hσ.innerFibration
  have := hσσ.innerFibration
  have := quasicategory_of_innerFibration σ
  have := quasicategory_of_innerFibration (fiberwiseSpectra.proj σ)
  have := quasicategory_mapsOverSubcomplex q p (IsFiberwiseRightAdjoint q p)
  have := quasicategory_mapsOverSubcomplex q σ (IsFiberwiseRightAdjoint q σ)
  have := quasicategory_mapsOverSubcomplex q σ fun _ ↦ True
  have := quasicategory_mapsOverSubcomplex q (fiberwiseSpectra.proj σ) fun _ ↦ True
  obtain ⟨V, hV, hVp⟩ := fiberwiseSpectra.exists_map hu
  obtain ⟨e₂, he₂, he₂'⟩ := exists_categoricalEquivalences_mapsOverSubcomplex q
    hσσ.isCartesian.quasicategoryIsofibrations hσ.isCartesian.quasicategoryIsofibrations hVp
      (fiberwiseSpectra.categoricalEquivalences_of_whiskerLeft_ev hp z hV hVp)
  obtain ⟨e₁, he₁⟩ := exists_whiskerLeft_mapsOverFamily (a := q) (p := σ) (Q := fun _ ↦ True)
    (mapsOverFamily q (fiberwiseSpectra.proj σ) (fun _ ↦ True) ≫ fiberwiseSpectra.eval σ z.1)
    (by rw [Category.assoc]; exact (congrArg (_ ≫ ·) (fiberwiseSubdiagrams.eval_comp z.1)).trans
          mapsOverFamily_comp) fun _ ↦ trivial
  obtain ⟨j, hj, hjh⟩ := exists_mapsOverSubcomplex_inclusion q σ (IsFiberwiseRightAdjoint q σ)
  obtain ⟨j', hj', -⟩ := exists_mapsOverSubcomplex_inclusion q (fiberwiseSpectra.proj σ)
    (IsFiberwiseRightAdjoint q (fiberwiseSpectra.proj σ))
  refine categoricalEquivalences_of_section hτψ hjh (h := τ' ≫ j') (e₁ := e₁) (e₂ := e₂) ?_ ?_ he₂'
  · apply mapsOverSubcomplex_hom_ext
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [he₁, reassoc_of% hj', hj]
    exact hz'
  · apply mapsOverSubcomplex_hom_ext
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [he₂, reassoc_of% hj', hj]
    refine fiberwiseSubdiagrams.hom_ext ?_ ?_
    · have h : fam q σ ≫ fiberwiseSpectra.proj p = fst _ _ ≫ q := mapsOverFamily_comp
      have h' : fam q (fiberwiseSpectra.proj σ) ≫ fiberwiseSpectra.proj σ = fst _ _ ≫ q :=
        mapsOverFamily_comp
      refine Eq.trans (b := fst _ _ ≫ q) ?_ (Eq.symm ?_)
      · change (_ ≫ _ ≫ V) ≫ fiberwiseSpectra.proj p = _
        rw [Category.assoc, Category.assoc, hVp, h', whiskerLeft_fst_assoc]
      · change (_ ≫ _ ≫ _) ≫ fiberwiseSpectra.proj p = _
        rw [Category.assoc, Category.assoc, h, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc]
    · rw [← Category.assoc (E ◁ τ'), MonoidalCategory.whiskerLeft_comp, Category.assoc, hV,
        ← Category.assoc, hτ', MonoidalCategory.whiskerLeft_comp, Category.assoc (P ◁ E ◁ ψ), hτ,
        associator_inv_naturality_right_assoc, whisker_exchange_assoc, hψ, Category.assoc,
        Category.assoc]

end HigherAlgebra.Presentable
