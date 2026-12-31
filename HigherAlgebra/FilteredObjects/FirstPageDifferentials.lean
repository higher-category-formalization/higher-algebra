module

public import HigherAlgebra.FilteredObjects.FirstPage
public import HigherAlgebra.GappedObjects.AssociatedSpectralSequence

/-!
# The differentials of the first page and the boundary maps

Let `Y` be a gapped object of a stable quasicategory, indexed by the integers, and let `G` be a
homological functor. The object `(p, q)` of the first page of the spectral sequence of `Y` is the
homology in degree `p + q` of the layer `Y(p - 1, p)`. Under this identification the differential
of the first page is induced by the boundary map between two layers
(`IsGapped.factorThruImage_comp_d`). If `Y` is also defined at a least element `-∞`, then
isomorphisms from the first page to a chain complex induce isomorphisms from the homology of the
layers which are compatible with the boundary maps (`IsGapped.map_boundary_comp_of_page_d_comp`).
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open CategoryTheory.Abelian HigherAlgebra.FilteredObjects HigherAlgebra.Homology
open HigherAlgebra.Pointed HigherAlgebra.Stable
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.GappedObjects

/-- The restriction of a family of boundary maps along an order-preserving map. -/
theorem IsBoundary.exists_map {C : SSet.{u}} {I J : Type u} [PartialOrder I]
    [PartialOrder J] {Y : nerve (OrderedPairs I) ⟶ C}
    {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    {d : ∀ a b : OrderedPairs I, a.1.2 = b.1.1 → (mk (Y.app _ (nerveEquiv.symm b)) ⟶
      (SSet.mapHomotopyCategory (suspension s)).obj (mk (Y.app _ (nerveEquiv.symm a))))}
    (hd : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
      IsBoundary s Y hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl)) (f : J →o I) :
    ∃ d' : ∀ a b : OrderedPairs J, a.1.2 = b.1.1 →
        (mk ((OrderedPairs.map f ≫ Y).app _ (nerveEquiv.symm b)) ⟶
          (SSet.mapHomotopyCategory (suspension s)).obj
            (mk ((OrderedPairs.map f ≫ Y).app _ (nerveEquiv.symm a)))),
      (∀ {i j k : J} (hij : i ≤ j) (hjk : j ≤ k), IsBoundary s (OrderedPairs.map f ≫ Y) hij hjk
        (d' ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl)) ∧
      ∀ a b h, d' a b h = d ⟨(f a.1.1, f a.1.2), f.monotone a.2⟩
        ⟨(f b.1.1, f b.1.2), f.monotone b.2⟩ (congrArg f h) :=
  ⟨_, fun hij hjk ↦ (isBoundary_map_iff f hij hjk).2 (hd _ _), fun _ _ _ ↦ rfl⟩

/-- The differentials of the first page are the boundary maps, up to desuspension. -/
theorem IsGapped.factorThruImage_comp_d {C : SSet.{u}} [C.Quasicategory]
    {Y : nerve (OrderedPairs (ULift.{u} ℤ)) ⟶ C} (hY : IsGapped Y)
    {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (hs : IsSuspensionSection s)
    [HasShift C.HomotopyCategory ℤ] [Preadditive C.HomotopyCategory]
    [HasZeroObject C.HomotopyCategory]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
    [Pretriangulated C.HomotopyCategory]
    {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      SSet.mapHomotopyCategory (suspension s)} (H : IsSuspensionTriangulation s ι)
    {d : ∀ a b : OrderedPairs (ULift.{u} ℤ), a.1.2 = b.1.1 → (mk (Y.app _ (nerveEquiv.symm b)) ⟶
      (SSet.mapHomotopyCategory (suspension s)).obj (mk (Y.app _ (nerveEquiv.symm a))))}
    (hd : ∀ {i j k : ULift.{u} ℤ} (hij : i ≤ j) (hjk : j ≤ k),
      IsBoundary s Y hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl))
    {A : Type*} [Category* A] [Abelian A] (G : C.HomotopyCategory ⥤ A) [G.IsHomological] (q : ℤ)
    {S : SpectralSequence A SpectralObject.homologicalShape 1} {u}
    (hS : ((hY.spectralObject hs H d hd).homology G).IsAssociated ⟨ULift.up, fun _ _ h ↦ h⟩ S u)
    (p : ℕ) :
    factorThruImage (((hY.spectralObject hs H d hd).homology G).transition ⟨ULift.up, fun _ _ h ↦ h⟩
        1 le_rfl (p + 1 : ℕ) q) ≫ (u 1 le_rfl (p + 1 : ℕ) q).inv ≫
          (S.page 1 le_rfl).d (((p + 1 : ℕ) : ℤ), q) ((p : ℤ), q) ≫ (u 1 le_rfl p q).hom =
      ((CategoryTheory.shiftFunctor C.HomotopyCategory (-((p + 1 : ℕ) + q)) ⋙ G).map
        (d (.int (p - 1) p (by omega)) (.int ((p + 1 : ℕ) - 1) (p + 1 : ℕ) (by omega))
          (congrArg ULift.up (by omega))) ≫ (desuspension ι G (by omega)).hom.app _) ≫
        factorThruImage (((hY.spectralObject hs H d hd).homology G).transition
          ⟨ULift.up, fun _ _ h ↦ h⟩ 1 le_rfl p q) := by
  have h₀ : (p : ℤ) = ((p + 1 : ℕ) : ℤ) - 1 := by omega
  refine ((hY.isImageDifferential_iff hs H hd G _ le_rfl h₀ (by omega)).1
    (hS.1 1 le_rfl _ q p q h₀ (by omega))).1.trans ?_
  have e {X Y Z : C.HomotopyCategory} {B : A} (n : ℤ) (x : X ⟶ Y) (y : Y ⟶ Z)
      (z : G.obj (Z⟦n⟧) ⟶ B) : G.map ((x ≫ y)⟦n⟧') ≫ z = G.map (x⟦n⟧') ≫ G.map (y⟦n⟧') ≫ z := by
    simp only [Functor.map_comp, Category.assoc]
  exact (congrArg (· ≫ _) (e _ _ _ _))

section

variable {C : SSet.{u}} [C.Quasicategory]
  {Y : nerve (OrderedPairs (WithBot (ULift.{u} ℤ))) ⟶ C}
    {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}
    [HasShift C.HomotopyCategory ℤ] [Preadditive C.HomotopyCategory]
    [HasZeroObject C.HomotopyCategory]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
    [Pretriangulated C.HomotopyCategory]
    {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      SSet.mapHomotopyCategory (suspension s)}

/-- The inclusion of the integers, without the new least element. -/
abbrev withoutBot : ULift.{u} ℤ →o WithBot (ULift.{u} ℤ) :=
  ⟨WithBot.some, fun _ _ h ↦ WithBot.coe_le_coe.2 h⟩

/-- The integers as an ordered set in the universe `u`. -/
abbrev liftInt : ℤ →o ULift.{u} ℤ := ⟨ULift.up, fun _ _ h ↦ h⟩

/-- If isomorphisms from the first page to a chain complex are compatible with the differentials,
then so are the induced isomorphisms from the layers. -/
theorem IsGapped.map_boundary_comp_of_page_d_comp (hY : IsGapped Y) (hs : IsSuspensionSection s)
    (H : IsSuspensionTriangulation s ι)
    {d : ∀ a b : OrderedPairs (WithBot (ULift.{u} ℤ)), a.1.2 = b.1.1 →
      (mk (Y.app _ (nerveEquiv.symm b)) ⟶ (SSet.mapHomotopyCategory (suspension s)).obj
        (mk (Y.app _ (nerveEquiv.symm a))))}
    {d₁ : ∀ a b : OrderedPairs (ULift.{u} ℤ), a.1.2 = b.1.1 →
      (mk ((OrderedPairs.map withoutBot ≫ Y).app _ (nerveEquiv.symm b)) ⟶
        (SSet.mapHomotopyCategory (suspension s)).obj
          (mk ((OrderedPairs.map withoutBot ≫ Y).app _ (nerveEquiv.symm a))))}
    (hd₁ : ∀ {i j k : ULift.{u} ℤ} (hij : i ≤ j) (hjk : j ≤ k),
      IsBoundary s (OrderedPairs.map withoutBot ≫ Y) hij hjk (d₁ ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl))
    (hd₂ : ∀ a b h, d₁ a b h = d ⟨(withoutBot a.1.1, withoutBot a.1.2), withoutBot.monotone a.2⟩
        ⟨(withoutBot b.1.1, withoutBot b.1.2), withoutBot.monotone b.2⟩ (congrArg withoutBot h))
    {A : Type*} [Category* A] [Abelian A] (G : C.HomotopyCategory ⥤ A) [G.IsHomological] (q : ℤ)
    {S : SpectralSequence A SpectralObject.homologicalShape 1} {u}
    (hS : (((hY.map withoutBot).spectralObject hs H d₁ hd₁).homology G).IsAssociated
      liftInt S u) (N : ChainComplex A ℕ)
    (Θ : ∀ p : ℕ, (((hY.map withoutBot).spectralObject hs H d₁ hd₁).homology G).imagePage liftInt
      1 le_rfl p q ≅ N.X p)
    (hΘ : ∀ p : ℕ, (S.page 1 le_rfl).d (((p + 1 : ℕ) : ℤ), q) ((p : ℤ), q) ≫
      (u 1 le_rfl p q).hom ≫ (Θ p).hom =
        (u 1 le_rfl (p + 1 : ℕ) q).hom ≫ (Θ (p + 1)).hom ≫ N.d (p + 1) p) (p : ℕ) :
    (CategoryTheory.shiftFunctor C.HomotopyCategory (-((p + 1 : ℕ) + q)) ⋙ G).map
        (d (layerPair p) (layerPair (p + 1)) (layerPair_succ p)) ≫
      (desuspension ι G (by lia)).hom.app _ ≫ factorThruImage
        ((((hY.map withoutBot).spectralObject hs H d₁ hd₁).homology G).transition liftInt
          1 le_rfl p q) ≫ (Θ p).hom =
      (factorThruImage
        ((((hY.map withoutBot).spectralObject hs H d₁ hd₁).homology G).transition liftInt
          1 le_rfl (p + 1 : ℕ) q) ≫ (Θ (p + 1)).hom) ≫ N.d (p + 1) p := by
  have h₁ := IsGapped.factorThruImage_comp_d (hY.map withoutBot) hs H hd₁ G q hS p
  rw [hd₂] at h₁
  have h₂ := congrArg (· ≫ (Θ p).hom) h₁
  have h₃ := congrArg (factorThruImage
    ((((hY.map withoutBot).spectralObject hs H d₁ hd₁).homology G).transition liftInt
      1 le_rfl (p + 1 : ℕ) q) ≫ (u 1 le_rfl (p + 1 : ℕ) q).inv ≫ ·) (hΘ p)
  simp only [Iso.inv_hom_id_assoc] at h₃
  refine Eq.trans ?_ (Eq.trans h₂.symm (Eq.trans ?_ (h₃.trans (Category.assoc _ _ _).symm)))
  · exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

end

end HigherAlgebra.GappedObjects
