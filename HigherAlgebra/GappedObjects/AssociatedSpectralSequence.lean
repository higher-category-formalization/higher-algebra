module

public import HigherAlgebra.GappedObjects.IntegerIndices
public import HigherAlgebra.GappedObjects.Transformations
public import HigherAlgebra.Homology.SpectralSequenceReindexing
import HigherAlgebra.Homology.SpectralSequenceMaps

/-!
# Spectral sequences associated to a gapped object

Let `F` be a gapped object in a stable quasicategory, indexed by a partially ordered set `I`, let
`G` be a homological functor from the homotopy category to an abelian category, and let `s` be a
monotone map from the integers to `I`. The homology of the spectral object of `F` has associated
spectral sequences. We describe them by equations for the boundary maps of `F`, where the boundary
maps are given by any predicate that holds for them only.

We also compare the spectral object of `F` with the spectral object of the restriction of `F` along
an order-preserving map. They have the same associated spectral sequences.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory Opposite
open HigherToposTheory HigherAlgebra.Pointed HigherAlgebra.Quasicategories HigherAlgebra.Stable
open CartesianMonoidalCategory (lift)
open CategoryTheory.Abelian.SpectralObject
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.GappedObjects

variable {I J : Type u} [PartialOrder I] [PartialOrder J] {C : SSet.{u}} [C.Quasicategory]
  {F : nerve (OrderedPairs I) ⟶ C} {σ : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C}

omit [C.Quasicategory] in
/-- The morphisms between the values of the restriction of `F` are morphisms between values of
`F`. -/
theorem valueHom_map (f : J →o I) (F : nerve (OrderedPairs I) ⟶ C) {a b : OrderedPairs J}
    (h : a ≤ b) : valueHom (OrderedPairs.map f ≫ F) h =
      valueHom F (p := ⟨(f a.1.1, f a.1.2), f.monotone a.2⟩)
        (q := ⟨(f b.1.1, f b.1.2), f.monotone b.2⟩) ⟨f.monotone h.1, f.monotone h.2⟩ :=
  congrArg SSet.HomotopyCategory.homMk (SSet.Edge.ext
    (congrArg (F.app _) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))))

/-- The boundary maps of a gapped object form a family that is indexed by the pairs `a` and `b` such
that the second entry of `a` is equal to the first entry of `b`. -/
theorem IsGapped.exists_isBoundary (hF : IsGapped F) (hσ : IsSuspensionSection σ) :
    ∃ d : ∀ a b : OrderedPairs I, a.1.2 = b.1.1 → (mk (F.app _ (nerveEquiv.symm b)) ⟶
        (mapHomotopyCategory (suspension σ)).obj (mk (F.app _ (nerveEquiv.symm a)))),
      ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
        IsBoundary σ F hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl) := by
  have key (a b : OrderedPairs I) (h : a.1.2 = b.1.1) : ∃ θ : mk (F.app _ (nerveEquiv.symm b)) ⟶
      (mapHomotopyCategory (suspension σ)).obj (mk (F.app _ (nerveEquiv.symm a))),
      ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (ha : a = ⟨(i, j), hij⟩) (hb : b = ⟨(j, k), hjk⟩),
        IsBoundary σ F hij hjk (cast (by rw [ha, hb]) θ) := by
    obtain ⟨⟨i, j⟩, hij⟩ := a
    obtain ⟨⟨_, k⟩, hjk⟩ := b
    obtain rfl : j = _ := h
    obtain ⟨θ, hθ, -⟩ := hF.existsUnique_isBoundary hσ hij hjk
    refine ⟨θ, fun _ _ ha hb ↦ ?_⟩
    cases ha
    cases hb
    exact hθ
  choose d hd using key
  exact ⟨d, fun hij hjk ↦ hd _ _ rfl hij hjk rfl rfl⟩

/-- For gapped objects indexed by the integers, the boundary maps are described by homotopies from
the squares of `i ≤ j ≤ k` to suspension squares. -/
theorem IsGapped.exists_homotopy_int_iff {F : nerve (OrderedPairs (ULift.{u} ℤ)) ⟶ C}
    (hF : IsGapped F) (hσ : IsSuspensionSection σ)
    {d : ∀ a b : OrderedPairs (ULift.{u} ℤ), a.1.2 = b.1.1 → (mk (F.app _ (nerveEquiv.symm b)) ⟶
      (mapHomotopyCategory (suspension σ)).obj (mk (F.app _ (nerveEquiv.symm a))))}
    (hd : ∀ {i j k : ULift.{u} ℤ} (hij : i ≤ j) (hjk : j ≤ k),
      IsBoundary σ F hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl))
    (a b : OrderedPairs (ULift.{u} ℤ)) (h : a.1.2 = b.1.1) (θ) :
    (∃ (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k), a = .int i j hij ∧ b = .int j k hjk ∧
      ∃ N : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C,
        SSet.ι₀ ≫ N = cornerSquare F (i := ⟨i⟩) (j := ⟨j⟩) (k := ⟨k⟩) hij hjk ∧
        SSet.ι₁ ≫ N = (SSet.functionSpaceVertexEquiv _ C).symm
          (σ.app _ (F.app _ (nerveEquiv.symm a))) ∧
        lift (SSet.const (squareShapeVertex 0 0)) (𝟙 _) ≫ N =
          SSet.const (F.app _ (nerveEquiv.symm a)) ∧
        Represents (lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ N) θ) ↔ θ = d a b h := by
  simp only [← squareIsoNerve_hom_comp_intCorners]
  constructor
  · rintro ⟨i, j, k, hij, hjk, rfl, rfl, hN⟩
    exact (hF.existsUnique_isBoundary hσ _ _).unique
      ((isBoundary_iff_exists_homotopy_int σ hij hjk).2 hN) (hd _ _)
  · rintro rfl
    obtain ⟨⟨⟨i⟩, ⟨j⟩⟩, hij⟩ := a
    obtain ⟨⟨⟨_⟩, ⟨k⟩⟩, hjk⟩ := b
    cases h
    exact ⟨i, j, k, hij, hjk, rfl, rfl, (isBoundary_iff_exists_homotopy_int σ hij hjk).1 (hd _ _)⟩

variable [Preadditive C.HomotopyCategory] [HasZeroObject C.HomotopyCategory]
  [HasShift C.HomotopyCategory ℤ] [∀ n : ℤ, (shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory]
  {e : shiftFunctor C.HomotopyCategory (1 : ℤ) ≅ mapHomotopyCategory (suspension σ)}
  (hF : IsGapped F) (hσ : IsSuspensionSection σ) (H : IsSuspensionTriangulation σ e)
  {d : ∀ a b : OrderedPairs I, a.1.2 = b.1.1 → (mk (F.app _ (nerveEquiv.symm b)) ⟶
    (mapHomotopyCategory (suspension σ)).obj (mk (F.app _ (nerveEquiv.symm a))))}
  (hd : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
    IsBoundary σ F hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl))
  {A : Type*} [Category* A] [Abelian A] (G : C.HomotopyCategory ⥤ A) [G.IsHomological]
  {B : ∀ a b : OrderedPairs I, (mk (F.app _ (nerveEquiv.symm b)) ⟶
    (mapHomotopyCategory (suspension σ)).obj (mk (F.app _ (nerveEquiv.symm a)))) → Prop}
  (hB : ∀ (a b : OrderedPairs I) (h : a.1.2 = b.1.1) (θ), B a b θ ↔ θ = d a b h) (s : ℤ →o I)
  {S : SpectralSequence A homologicalShape 1}

include hB in
/-- Let `B` be a predicate that holds for the boundary maps of `F` only. A spectral sequence is
associated to the homology of the spectral object of `F` if and only if its differentials satisfy
the equations for all maps with the property `B`, and its structure isomorphisms are induced by the
maps between the values of `F`. -/
theorem IsGapped.isAssociated_iff {u : ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), (S.page r h).X (p, q) ≅
      ((hF.spectralObject hσ H d hd).homology G).imagePage s r h p q} :
    let X := (hF.spectralObject hσ H d hd).homology G
    let c {n n' : ℤ} (hn : n' = n - 1) {a b : OrderedPairs I}
        (θ : mk (F.app _ (nerveEquiv.symm b)) ⟶
          (mapHomotopyCategory (suspension σ)).obj (mk (F.app _ (nerveEquiv.symm a)))) :=
      G.map ((θ ≫ e.inv.app _)⟦-n⟧') ≫
        G.map ((shiftFunctorAdd' C.HomotopyCategory (1 : ℤ) (-n) (-n') (by lia)).inv.app
          (mk (F.app _ (nerveEquiv.symm a))))
    X.IsAssociated s S u ↔
      (∀ (r : ℤ) (h : 1 ≤ r) (p q p' q' : ℤ) (hp : p' = p - r) (hq : q' = q + r - 1),
        let x := (u r h p q).inv ≫ (S.page r h).d (p, q) (p', q') ≫ (u r h p' q').hom
        (∀ θ, B ⟨(s (p' - r), s p'), s.monotone (by lia)⟩
            ⟨(s (p - r), s p), s.monotone (by lia)⟩ θ →
          Limits.factorThruImage (X.transition s r h p q) ≫ x =
            c (show p' + q' = p + q - 1 by lia) θ ≫
              Limits.factorThruImage (X.transition s r h p' q')) ∧
        ∀ θ, B ⟨(s (p' - 1), s (p' + r - 1)), s.monotone (by lia)⟩
            ⟨(s (p - 1), s (p + r - 1)), s.monotone (by lia)⟩ θ →
          x ≫ Limits.image.ι (X.transition s r h p' q') =
            Limits.image.ι (X.transition s r h p q) ≫ c (show p' + q' = p + q - 1 by lia) θ) ∧
      ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), X.IsImageHomologyIso s r h p q
        (S := (S.page r h).sc (p, q)) (u r h p q)
        ((u (r + 1) (by lia) p q).symm ≪≫ (S.iso r (r + 1) (p, q) rfl h).symm) := by
  refine and_congr_left fun _ ↦ forall_congr' fun r ↦ forall_congr' fun h ↦ forall_congr' fun p ↦
    forall_congr' fun q ↦ forall_congr' fun p' ↦ forall_congr' fun q' ↦ forall_congr' fun hp ↦
      forall_congr' fun hq ↦ ?_
  refine (hF.isImageDifferential_iff hσ H hd G s h hp hq).trans (and_congr ?_ ?_)
  · exact ⟨fun h _ hθ ↦ (hB _ _ (congrArg s hp) _).1 hθ ▸ h, fun h ↦ h _ ((hB _ _ _ _).2 rfl)⟩
  · exact ⟨fun h _ hθ ↦ (hB _ _ (congrArg s (by lia)) _).1 hθ ▸ h,
      fun h ↦ h _ ((hB _ _ _ _).2 rfl)⟩

/-! ### Restriction of the indices -/

section Restriction

variable (f : J →o I)

variable {d' : ∀ a b : OrderedPairs J, a.1.2 = b.1.1 →
    (mk ((OrderedPairs.map f ≫ F).app _ (nerveEquiv.symm b)) ⟶
      (mapHomotopyCategory (suspension σ)).obj
        (mk ((OrderedPairs.map f ≫ F).app _ (nerveEquiv.symm a))))}
  (hd' : ∀ {i j k : J} (hij : i ≤ j) (hjk : j ≤ k),
    IsBoundary σ (OrderedPairs.map f ≫ F) hij hjk (d' ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl))

/-- The spectral object of the restriction of `F` along `f` with the indices `s i` and the spectral
object of `F` with the indices `f (s i)` have the same objects. -/
@[expose] noncomputable def IsGapped.indexIso (s : ℤ →o J) :
    (((hF.map f).spectralObject hσ H d' hd').homology G).IndexIso s
      ((hF.spectralObject hσ H d hd).homology G) (f.comp s) where
  iso _ _ _ _ := Iso.refl _
  map_comp n i j i' j' h h' hi hj := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg (fun φ ↦ G.map (φ⟦n⟧')) (valueHom_map f F _)
  connecting_comp n n' hn i j j' k hij hjk h := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    subst h
    refine ((hF.map f).homology_spectralObject_connecting hσ H hd' _ _ _ G n n' hn).trans
      (Eq.trans ?_ (hF.homology_spectralObject_connecting hσ H hd _ _ _ G n n' hn).symm)
    have : d' ⟨(s i, s j), s.monotone hij⟩ ⟨(s j, s k), s.monotone hjk⟩ rfl =
        d ⟨(f (s i), f (s j)), f.monotone (s.monotone hij)⟩
          ⟨(f (s j), f (s k)), f.monotone (s.monotone hjk)⟩ rfl :=
      (hF.existsUnique_isBoundary hσ _ _).unique
        ((isBoundary_map_iff f (s.monotone hij) (s.monotone hjk)).1 (hd' _ _)) (hd _ _)
    exact congrArg (fun φ ↦ G.map ((φ ≫ e.inv.app _)⟦n⟧') ≫ _) this

end Restriction

/-! ### Isomorphic gapped objects -/

section Isomorphism

variable {F' : nerve (OrderedPairs I) ⟶ C} (hF' : IsGapped F')
  {d' : ∀ a b : OrderedPairs I, a.1.2 = b.1.1 → (mk (F'.app _ (nerveEquiv.symm b)) ⟶
    (mapHomotopyCategory (suspension σ)).obj (mk (F'.app _ (nerveEquiv.symm a))))}
  (hd' : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
    IsBoundary σ F' hij hjk (d' ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl))
  {S' : SpectralSequence A homologicalShape 1}

/-- Let `θ` be an isomorphism between the gapped objects `F` and `F'` in the homotopy category of
functors. Then exactly one isomorphism between associated spectral sequences is compatible with the
components of `θ` on every page. -/
theorem IsGapped.existsUnique_iso (θ : functorHomotopyObj F ⟶ functorHomotopyObj F') [IsIso θ]
    {u : ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), (S.page r h).X (p, q) ≅
      ((hF.spectralObject hσ H d hd).homology G).imagePage s r h p q}
    {u' : ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), (S'.page r h).X (p, q) ≅
      ((hF'.spectralObject hσ H d' hd').homology G).imagePage s r h p q}
    (hS : ((hF.spectralObject hσ H d hd).homology G).IsAssociated s S u)
    (hS' : ((hF'.spectralObject hσ H d' hd').homology G).IsAssociated s S' u') :
    let X := (hF.spectralObject hσ H d hd).homology G
    let X' := (hF'.spectralObject hσ H d' hd').homology G
    let c (n : ℤ) (a : OrderedPairs I) := G.map ((natTransComponent θ (nerveEquiv.symm a))⟦-n⟧')
    ∃! Φ : S ≅ S', ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ),
      let φ := (u r h p q).inv ≫ (Φ.hom.hom r h).f (p, q) ≫ (u' r h p q).hom
      Limits.factorThruImage (X.transition s r h p q) ≫ φ =
          c (p + q) ⟨(s (p - r), s p), s.monotone (by lia)⟩ ≫
            Limits.factorThruImage (X'.transition s r h p q) ∧
        φ ≫ Limits.image.ι (X'.transition s r h p q) =
          Limits.image.ι (X.transition s r h p q) ≫
            c (p + q) ⟨(s (p - 1), s (p + r - 1)), s.monotone (by lia)⟩ := by
  let := Functor.ShiftSequence.tautological G ℤ
  let E := (Triangulated.SpectralObject.mapHomologicalFunctorFunctor G I).mapIso
    (hF.spectralObjectIso θ hF' hσ H hd hd')
  refine (existsUnique_congr fun Φ ↦ ?_).1 (existsUnique_iso_isInducedMap hS hS' E)
  refine ⟨fun h r hr p q ↦ ⟨isInducedMap_iff.1 h r hr p q, ?_⟩,
    fun h ↦ isInducedMap_iff.2 fun r hr p q ↦ (h r hr p q).1⟩
  exact (congrArg (· ≫ _) (h r hr p q)).trans (imagePageMap_ι s E.hom r hr p q)

end Isomorphism

end HigherAlgebra.GappedObjects
