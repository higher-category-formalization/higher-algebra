module

public import HigherAlgebra.FilteredObjects.LayerMaps
public import HigherAlgebra.GappedObjects.AssociatedSpectralSequence
public import HigherAlgebra.GappedObjects.FilteredObjects
public import HigherAlgebra.Homology.SuspendedNormalization
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
public import Mathlib.AlgebraicTopology.MooreComplex
import HigherAlgebra.DoldKan.SplitNormalization
import HigherAlgebra.FilteredObjects.LayerIsolation
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Quasicategories.SimplexVertices

/-!
# The first page of the spectral sequence of a simplicial object

Let `X` be a simplicial object of a stable quasicategory with associated functor `F`, and let `Y` be
its gapped object, so that `Y(p - 1, p)` is the layer of degree `p`. Let `G` be an additive functor
from the homotopy category to an abelian category, and let `q` be an integer. We compare the objects
`G(Y(p - 1, p)[-(p + q)])` with the terms of the normalized Moore complex of the simplicial object
`G(X[-q])`.

There is exactly one family of isomorphisms, for all `X`, `F`, `Y` and `p`, which is natural, which
is compatible with the differentials, and which is given by the map from `X 0` to `Y(⊥, 0)` in
degree `0` (`IsFirstPageIso`, `existsUnique_isFirstPageIso`).

* For the existence we use the maps from the layers to the suspensions of `X p`.
* We prove the uniqueness by induction on `p`. By naturality we can replace `X` by a simplicial
  object for which the boundary map from the layer of degree `p + 1` to the suspension of the layer
  of degree `p` is an isomorphism. Then the compatibility with the differential determines the
  isomorphism in degree `p + 1`.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open HigherToposTheory hiding homotopySimplicialObject
open HigherAlgebra.DoldKan (homotopySimplicialObject)
open HigherAlgebra.GappedObjects HigherAlgebra.Homology HigherAlgebra.Nerve HigherAlgebra.Pointed
open HigherAlgebra.Quasicategories HigherAlgebra.Stable
open AlgebraicTopology (normalizedMooreComplex)
open HigherToposTheory.CohomologyProductFunctoriality (homotopyCategoryFunctor)
open HigherToposTheory.ColimitPreservingBifunctors (sliceRight)
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open LeanFormalizations.Quasicategories (IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.FilteredObjects

variable {C : SSet.{u}} [C.Quasicategory]

omit [C.Quasicategory] in
/-- The arrow from `F(0, [0]) = X 0` to `F(0, [-1]) = Y(⊥, 0)` gives a morphism of the homotopy
category. -/
private theorem IsFilteredBy.exists_represents {X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C} {F Y}
    (h : IsFilteredBy X F Y) : ∃ a : mk (X.app _ (nerveEquiv.symm (AsSmall.up.obj (op ⦋0⦌)))) ⟶
      mk (Y.app _ (nerveEquiv.symm (pairFromBot ⟨(0 : ℕ)⟩))), Represents
        (SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map
          (show nonemptyInclusion.obj ⟨(0, op ⦋0⦌), le_refl 0⟩ ⟶ row.obj 0 from
            ObjectProperty.homMk (𝟙 0, (WithInitial.starInitial.to _).op)))).edge ≫ F) a := by
  obtain ⟨hF, D, hD, hY⟩ := h
  have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 (op ⦋0⦌))
    (nerveEquiv.symm (AsSmall.up.obj ⟨(0, op ⦋0⦌), le_refl 0⟩))
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hD.1 (op ⦋0⦌))
    (nerveEquiv.symm (AsSmall.up.obj 0))
  rw [← hY.2] at h₁
  refine Quasicategories.exists_represents _ ?_ ?_
  · exact (congrArg (F.app (op ⦋0⦌)) ((edge_app_zero _).trans
      (ComposableArrows.ext₀ rfl))).trans (h₀.trans
        (congrArg (X.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
  · exact (congrArg (F.app (op ⦋0⦌)) ((edge_app_one _).trans
      (ComposableArrows.ext₀ rfl))).trans (h₁.symm.trans
        (congrArg (Y.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))

variable {s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} [HasShift C.HomotopyCategory ℤ]
  (ι : shiftFunctor C.HomotopyCategory (1 : ℤ) ≅ mapHomotopyCategory (suspension s))
  {A : Type*} [Category* A] [Abelian A] (G : C.HomotopyCategory ⥤ A)

/-- A family of isomorphisms `Θ` from the objects `G(Y(p - 1, p)[-(p + q)])` to the terms of the
normalized Moore complex of `G(X[-q])`, for all simplicial objects `X` with gapped object `Y`, which
has the following three properties.
* `zero`: In degree `0`, the composition of the map from `X 0` to `Y(⊥, 0)`, the map to `Y(-1, 0)`
  and the isomorphism is the identity of `G((X 0)[-q])`.
* `comp_d`: The isomorphisms send the boundary maps of `Y` to the differentials of the Moore
  complex.
* `naturality`: The isomorphisms are natural for compatible transformations of `F` and `Y`. -/
structure IsFirstPageIso (q : ℤ) (Θ : ∀ X F Y, IsFilteredBy X F Y → ∀ p : ℕ,
    (shiftFunctor C.HomotopyCategory (-(p + q)) ⋙ G).obj
      (mk (Y.app _ (nerveEquiv.symm (layerPair p)))) ≅ ((normalizedMooreComplex A).obj
        (homotopySimplicialObject X ⋙ shiftFunctor C.HomotopyCategory (-q) ⋙ G)).X p) : Prop where
  zero {X F Y} (h : IsFilteredBy X F Y)
    (a : mk (X.app _ (nerveEquiv.symm (AsSmall.up.obj (op ⦋0⦌)))) ⟶
      mk (Y.app _ (nerveEquiv.symm (pairFromBot ⟨(0 : ℕ)⟩))))
    (ha : Represents (SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map
      (show nonemptyInclusion.obj ⟨(0, op ⦋0⦌), le_refl 0⟩ ⟶ row.obj 0 from
        ObjectProperty.homMk (𝟙 0, (WithInitial.starInitial.to _).op)))).edge ≫ F) a) :
    (shiftFunctor C.HomotopyCategory (-((0 : ℕ) + q)) ⋙ G).map (a ≫ valueHom Y
      (show pairFromBot _ ≤ layerPair 0 from ⟨bot_le, le_rfl⟩)) ≫ (Θ X F Y h 0).hom ≫
        (AlgebraicTopology.NormalizedMooreComplex.objX (homotopySimplicialObject X ⋙
          shiftFunctor C.HomotopyCategory (-q) ⋙ G) 0).arrow =
      (eqToHom (by simp) : shiftFunctor C.HomotopyCategory (-((0 : ℕ) + q)) ⋙ G ⟶
        shiftFunctor C.HomotopyCategory (-q) ⋙ G).app _
  comp_d {X F Y} (h : IsFilteredBy X F Y)
    {d : ∀ a b : OrderedPairs (WithBot (ULift.{u} ℤ)), a.1.2 = b.1.1 →
      (mk (Y.app _ (nerveEquiv.symm b)) ⟶ (mapHomotopyCategory (suspension s)).obj
        (mk (Y.app _ (nerveEquiv.symm a))))}
    (hd : ∀ {i j k : WithBot (ULift.{u} ℤ)} (hij : i ≤ j) (hjk : j ≤ k),
      IsBoundary s Y hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl)) (p : ℕ) :
    (shiftFunctor C.HomotopyCategory (-((p + 1 : ℕ) + q)) ⋙ G).map
        (d (layerPair p) (layerPair (p + 1)) (layerPair_succ p)) ≫
      (desuspension ι G (by lia)).hom.app _ ≫ (Θ X F Y h p).hom =
        (Θ X F Y h (p + 1)).hom ≫ ((normalizedMooreComplex A).obj (homotopySimplicialObject X ⋙
          shiftFunctor C.HomotopyCategory (-q) ⋙ G)).d (p + 1) p
  naturality {X F Y X' F' Y'} (h : IsFilteredBy X F Y) (h' : IsFilteredBy X' F' Y')
    (α : SSet.Homotopy F F') (β : SSet.Homotopy Y Y')
    (hαβ : smallNerveMap row ▷ Δ[1] ≫ α.h = (sequenceToInt ≫ pairsFromBot _) ▷ Δ[1] ≫ β.h)
    (τ : homotopySimplicialObject X ⟶ homotopySimplicialObject X')
    (hτ : ∀ m : ℕ, Represents (sliceRight α.h (nerveEquiv.symm (AsSmall.up.obj
        (nonemptyInclusion.obj ⟨(m, op ⦋m⦌), le_refl m⟩)))) (τ.app (op ⦋m⦌))) (p : ℕ) :
    (shiftFunctor C.HomotopyCategory (-(p + q)) ⋙ G).map (natTransComponent (natTransHom β)
        (nerveEquiv.symm (layerPair p))) ≫ (Θ X' F' Y' h' p).hom =
      (Θ X F Y h p).hom ≫ ((normalizedMooreComplex A).map
        (Functor.whiskerRight τ (shiftFunctor C.HomotopyCategory (-q) ⋙ G))).f p

/-! ### Uniqueness -/

private theorem isIso_eqToHom_app {D E : Type*} [Category* D] [Category* E] {F F' : D ⥤ E}
    (h : F = F') (X : D) : IsIso ((eqToHom h).app X) := by
  subst h
  exact inferInstanceAs (IsIso (𝟙 _))

omit [Abelian A] in
private theorem hom_eq_of_comp_eq {X Y Z V : A} {g : X ⟶ Y} {t t' : Y ≅ Z} {m : Z ⟶ V} {i : X ⟶ V}
    (hm : Mono m) (hi : IsIso i) (h : g ≫ t.hom ≫ m = i) (h' : g ≫ t'.hom ≫ m = i) :
    t.hom = t'.hom := by
  have : IsSplitEpi m := ⟨⟨inv i ≫ g ≫ t.hom, by simp [h]⟩⟩
  have : IsIso m := isIso_of_mono_of_isSplitEpi m
  have h₁ : g = i ≫ inv m ≫ t.inv := by simp [← h]
  have : IsIso g := h₁ ▸ inferInstance
  rw [← cancel_mono m, ← cancel_epi g, h, h']

omit [Abelian A] in
private theorem hom_eq_of_comp_d {P Q Q' M N : A} {d : P ⟶ Q} {a : Q ⟶ Q'} {t t' : P ≅ M}
    {w w' : Q' ≅ N} {n : M ⟶ N} (hd : IsIso d) (ha : IsIso a) (hw : w.hom = w'.hom)
    (h : d ≫ a ≫ w.hom = t.hom ≫ n) (h' : d ≫ a ≫ w'.hom = t'.hom ≫ n) : t.hom = t'.hom := by
  have : n = t.inv ≫ d ≫ a ≫ w.hom := by simp [h]
  have : IsIso n := this ▸ inferInstance
  rw [← cancel_mono n, ← h, hw, h']

section

variable [Preadditive C.HomotopyCategory] [Limits.HasZeroObject C.HomotopyCategory]
  [∀ n : ℤ, (shiftFunctor C.HomotopyCategory n).Additive] [Pretriangulated C.HomotopyCategory]

/-- If the value of a gapped object at `(i, k)` is zero, then the boundary map from the value at
`(j, k)` to the suspension of the value at `(i, j)` is an isomorphism. -/
private theorem isIso_of_isBoundary {I : Type u} [PartialOrder I] {Y : nerve (OrderedPairs I) ⟶ C}
    (hY : IsGapped Y) (H : IsSuspensionTriangulation s ι)
    {d : ∀ a b : OrderedPairs I, a.1.2 = b.1.1 →
      (mk (Y.app _ (nerveEquiv.symm b)) ⟶ (mapHomotopyCategory (suspension s)).obj
        (mk (Y.app _ (nerveEquiv.symm a))))}
    (hd : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k),
      IsBoundary s Y hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl)) {a b : OrderedPairs I}
    (h : a.1.2 = b.1.1)
    (h₀ : IsZero C (Y.app _ (nerveEquiv.symm ⟨(a.1.1, b.1.2), a.2.trans (h.trans_le b.2)⟩))) :
    IsIso (d a b h) := by
  obtain ⟨⟨i, j⟩, hij⟩ := a
  obtain ⟨⟨_, k⟩, hjk⟩ := b
  cases h
  have hT := (H _ _ _ _ _ _).1 ⟨_, hY.representsCofiberSequence hij hjk, hd hij hjk⟩
  have h₁ := (Pretriangulated.Triangle.isZero₂_iff_isIso₃ _ hT).1 (isZero_homotopyCategory h₀)
  have h₂ : IsIso (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl ≫ ι.inv.app _) := h₁
  exact IsIso.of_isIso_comp_right _ (ι.inv.app _)

/-- Two families of isomorphisms with the properties of `IsFirstPageIso` are equal. -/
private theorem eq_of_isFirstPageIso (hC : IsStable C) (hs : IsSuspensionSection s)
    (H : IsSuspensionTriangulation s ι) {q : ℤ} {Θ Θ'} (h : IsFirstPageIso ι G q Θ)
    (h' : IsFirstPageIso ι G q Θ') : Θ = Θ' := by
  suffices key : ∀ (p : ℕ) X F Y (h : IsFilteredBy X F Y),
      (Θ X F Y h p).hom = (Θ' X F Y h p).hom from
    funext fun X ↦ funext fun F ↦ funext fun Y ↦ funext fun h' ↦ funext fun p ↦
      Iso.ext (key p X F Y h')
  intro p
  induction p with
  | zero =>
    intro X F Y hD
    obtain ⟨a, ha⟩ := hD.exists_represents
    have h₁ := isIso_eqToHom_app (show shiftFunctor C.HomotopyCategory (-((0 : ℕ) + q)) ⋙ G =
      shiftFunctor C.HomotopyCategory (-q) ⋙ G by simp)
        (mk (X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj (op ⦋0⦌)))))
    exact hom_eq_of_comp_eq (Subobject.arrow_mono _) h₁ (h.zero hD a ha)
      (h'.zero hD a ha)
  | succ p ih =>
    intro X F Y hD
    obtain ⟨hF, D, hD', hY⟩ := id hD
    obtain ⟨X', F', D', Y', hF', hD'', hY', hz, α, β, hαβ, hβ⟩ := exists_isolated_layer hC hF
      (D := D) ⟨hD'.1, fun h ↦ hD'.2 _ h⟩ hY (show (0 : ℤ) ≤ (p + 1 : ℕ) - 1 by lia)
        (sub_add_cancel _ 1)
    have h₀ : IsFilteredBy X' F' Y' := ⟨hF', D', ⟨hD''.1, fun _ h ↦ hD''.2 h⟩, hY'⟩
    obtain ⟨τ, hτ⟩ := hF'.exists_natTrans hF α
    obtain ⟨d, hd⟩ := hY'.1.exists_isBoundary hs
    have hd' : IsIso (d (layerPair p) (layerPair (p + 1)) (layerPair_succ p)) :=
      isIso_of_isBoundary ι hY'.1 H hd _ (hz _ (by lia) _)
    have e := hom_eq_of_comp_d (inferInstance : IsIso ((shiftFunctor C.HomotopyCategory
      (-((p + 1 : ℕ) + q)) ⋙ G).map (d (layerPair p) (layerPair (p + 1)) (layerPair_succ p))))
      inferInstance (ih X' F' Y' h₀) (h.comp_d h₀ hd p) (h'.comp_d h₀ hd p)
    have h₁ := h.naturality h₀ hD α β hαβ τ hτ (p + 1)
    have h₂ := h'.naturality h₀ hD α β hαβ τ hτ (p + 1)
    rw [e] at h₁
    have : IsIso (natTransComponent (natTransHom β) (nerveEquiv.symm (layerPair (p + 1)))) := hβ _
    exact (cancel_epi _).1 (h₁.trans h₂.symm)

/-! ### Existence -/

private theorem isIso_valueHom_of_isZero {I : Type u} [PartialOrder I]
    {Y : nerve (OrderedPairs I) ⟶ C} (hY : IsGapped Y) (hs : IsSuspensionSection s)
    (H : IsSuspensionTriangulation s ι) {i j k : I} (hij : i ≤ j) (hjk : j ≤ k)
    (h₀ : IsZero C (Y.app _ (nerveEquiv.symm ⟨(i, j), hij⟩))) :
    IsIso (valueHom Y (p := ⟨(i, k), hij.trans hjk⟩) (q := ⟨(j, k), hjk⟩) ⟨hij, le_rfl⟩) := by
  obtain ⟨d, hd, -⟩ := hY.existsUnique_isBoundary hs hij hjk
  have hT := (H _ _ _ _ _ _).1 ⟨_, hY.representsCofiberSequence hij hjk, hd⟩
  exact (Pretriangulated.Triangle.isZero₁_iff_isIso₂ _ hT).1 (isZero_homotopyCategory h₀)

omit [HasShift C.HomotopyCategory ℤ] [Limits.HasZeroObject C.HomotopyCategory]
  [Preadditive C.HomotopyCategory] [∀ n : ℤ, (shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory] in
private theorem isIso_valueHom_of_eq {I : Type u} [PartialOrder I] (Y : nerve (OrderedPairs I) ⟶ C)
    {a b : OrderedPairs I} (h : a = b) : IsIso (valueHom Y h.le) := by
  subst h
  rw [valueHom_refl]
  infer_instance

private theorem IsFilteredBy.isIso_valueHom_stagePair {X F Y} (h : IsFilteredBy (C := C) X F Y)
    (hs : IsSuspensionSection s) (H : IsSuspensionTriangulation s ι) (n : ℕ) :
    IsIso (valueHom Y (stagePair_le n)) := by
  obtain ⟨-, D, ⟨-, hD⟩, hY⟩ := h
  cases n with
  | zero =>
    refine isIso_valueHom_of_isZero ι hY.1 hs H (i := ⊥)
      (j := ((⟨((0 : ℕ) : ℤ) - 1⟩ : ULift.{u} ℤ) : WithBot (ULift.{u} ℤ)))
      (k := ((⟨((0 : ℕ) : ℤ)⟩ : ULift.{u} ℤ) : WithBot (ULift.{u} ℤ))) bot_le (layerPair 0).2 ?_
    have h₁ := hD (((0 : ℕ) : ℤ) - 1) (by simp)
    rw [← hY.2] at h₁
    exact (congrArg (IsZero C) (congrArg (Y.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))).mpr h₁
  | succ n =>
    have e : stagePair.{u} (n + 1) = layerPair (n + 1) := by
      refine Subtype.ext (Prod.ext ?_ rfl)
      exact congrArg (fun n : ℤ ↦ ((⟨n⟩ : ULift.{u} ℤ) : WithBot (ULift.{u} ℤ))) (by lia)
    exact isIso_valueHom_of_eq Y e

private theorem comp_eq_comp_of_mono {P P' M M' V V' W W' : A} {b : P ⟶ P'} {θ : P ⟶ M}
    {θ' : P' ⟶ M'} {n : M ⟶ M'} {i : M ⟶ V} {i' : M' ⟶ V'} {t : V ⟶ V'} {l : P ⟶ W} {l' : P' ⟶ W'}
    {u : W ⟶ V} {u' : W' ⟶ V'} {t' : W ⟶ W'} {ε : ℤ} (hi : Mono i') (h₁ : b ≫ l' = l ≫ t')
    (h₂ : t' ≫ u' = u ≫ t) (h₃ : n ≫ i' = i ≫ t) (h : θ ≫ i = ε • l ≫ u)
    (h' : θ' ≫ i' = ε • l' ≫ u') : b ≫ θ' = θ ≫ n := by
  rw [← cancel_mono i', Category.assoc, Category.assoc, h', h₃, reassoc_of% h,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, reassoc_of% h₁, h₂, Category.assoc]

/-- There is a family of isomorphisms with the properties of `IsFirstPageIso`. -/
private theorem exists_isFirstPageIso [G.Additive] (hC : IsStable C) (hs : IsSuspensionSection s)
    (H : IsSuspensionTriangulation s ι) (q : ℤ) : ∃ Θ, IsFirstPageIso ι G q Θ := by
  have : (mapHomotopyCategory (suspension s)).Additive := Functor.additive_of_iso ι
  have : Limits.HasFiniteProducts C.HomotopyCategory :=
    hasFiniteProducts_of_has_binary_and_terminal
  have key (X F Y) (h : IsFilteredBy (C := C) X F Y) :
      ∃ l : ∀ p, mk (Y.app _ (nerveEquiv.symm (layerPair p))) ⟶
          (functorPower (mapHomotopyCategory (suspension s)) p).obj
            (homotopySimplicialObject X _⦋p⦌),
        (∀ p, IsLayerMap s X F Y p (l p)) ∧
      ∃ Θ : ∀ p : ℕ, (shiftFunctor C.HomotopyCategory (-(p + q)) ⋙ G).obj
          (mk (Y.app _ (nerveEquiv.symm (layerPair p)))) ≅ ((normalizedMooreComplex A).obj
            (homotopySimplicialObject X ⋙ shiftFunctor C.HomotopyCategory (-q) ⋙ G)).X p,
        (∀ p, (Θ p).hom ≫ (AlgebraicTopology.NormalizedMooreComplex.objX
            (homotopySimplicialObject X ⋙ shiftFunctor C.HomotopyCategory (-q) ⋙ G) p).arrow =
          (-1 : ℤ) ^ (p * (p + 1) / 2) • (shiftFunctor C.HomotopyCategory (-(p + q)) ⋙ G).map
            (l p) ≫ (iteratedDesuspension ι G q p).hom.app _) ∧
        ∀ {d : ∀ a b : OrderedPairs (WithBot (ULift.{u} ℤ)), a.1.2 = b.1.1 →
          (mk (Y.app _ (nerveEquiv.symm b)) ⟶ (mapHomotopyCategory (suspension s)).obj
            (mk (Y.app _ (nerveEquiv.symm a))))}
          (_ : ∀ {i j k : WithBot (ULift.{u} ℤ)} (hij : i ≤ j) (hjk : j ≤ k),
            IsBoundary s Y hij hjk (d ⟨(i, j), hij⟩ ⟨(j, k), hjk⟩ rfl)) (p : ℕ),
          (shiftFunctor C.HomotopyCategory (-((p + 1 : ℕ) + q)) ⋙ G).map
              (d (layerPair p) (layerPair (p + 1)) (layerPair_succ p)) ≫
            (desuspension ι G (by lia)).hom.app _ ≫ (Θ p).hom =
              (Θ (p + 1)).hom ≫ ((normalizedMooreComplex A).obj (homotopySimplicialObject X ⋙
                shiftFunctor C.HomotopyCategory (-q) ⋙ G)).d (p + 1) p := by
    obtain ⟨S, l, hl, hk, hd⟩ := h.exists_isLayerMap hC hs (h.isIso_valueHom_stagePair ι hs H)
    obtain ⟨-, D, -, hY⟩ := id h
    obtain ⟨d, hd'⟩ := hY.1.exists_isBoundary hs
    obtain ⟨Θ, hΘ, hΘ'⟩ := exists_iso_normalizedMooreComplex ι G q
      (DoldKan.Normalization.ofSplitting S) hk (hd hd')
    refine ⟨l, hl, Θ, hΘ, fun {d'} h' p ↦ ?_⟩
    have e : d' = d := by
      funext a b hab
      obtain ⟨⟨i, j⟩, hij⟩ := a
      obtain ⟨⟨_, k⟩, hjk⟩ := b
      cases hab
      exact (hY.1.existsUnique_isBoundary hs hij hjk).unique (h' _ _) (hd' _ _)
    exact e ▸ hΘ' p
  choose l hl Θ hΘ hd using key
  refine ⟨Θ, ⟨fun {X F Y} h a ha ↦ ?_, fun h _ h' p ↦ hd _ _ _ h h' p,
    fun {X F Y X' F' Y'} h h' α β hαβ τ hτ p ↦ ?_⟩⟩
  · have h₁ := (hl _ _ _ h 0).comp_comp_eq_id ha
    have h₂ : ((-1 : ℤ) ^ (0 * (0 + 1) / 2)) = 1 := by norm_num
    have h₃ := hΘ _ _ _ h 0
    rw [h₂, one_smul] at h₃
    have h₄ := congrArg (shiftFunctor C.HomotopyCategory (-((0 : ℕ) + q)) ⋙ G).map
      ((Category.assoc _ _ _).trans h₁)
    have h₅ := (Functor.map_comp _ _ _).symm.trans (h₄.trans (CategoryTheory.Functor.map_id _ _))
    exact (congrArg (_ ≫ ·) h₃).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₅).trans (Category.id_comp _)))
  · have h₁ := (hl _ _ _ h p).comp_eq_comp hC hs (hl _ _ _ h' p)
      (h.isIso_valueHom_stagePair ι hs H p) α β hαβ (hτ p)
    have h₂ := congrArg (shiftFunctor C.HomotopyCategory (-(p + q)) ⋙ G).map h₁
    rw [Functor.map_comp, Functor.map_comp] at h₂
    exact comp_eq_comp_of_mono (Subobject.arrow_mono _) h₂
      ((iteratedDesuspension ι G q p).hom.naturality (τ.app (op ⦋p⦌)))
      (HomologicalComplex.congr_hom ((AlgebraicTopology.inclusionOfMooreComplex A).naturality
        (Functor.whiskerRight τ (shiftFunctor C.HomotopyCategory (-q) ⋙ G))) p)
      (hΘ _ _ _ h p) (hΘ _ _ _ h' p)

/-- **The first page of the spectral sequence of a simplicial object.** There is exactly one natural
family of isomorphisms from the objects `G(Y(p - 1, p)[-(p + q)])` to the terms of the normalized
Moore complex of `G(X[-q])` which is compatible with the differentials and which is given by the map
from `X 0` to `Y(⊥, 0)` in degree `0`. -/
theorem existsUnique_isFirstPageIso [G.Additive] (hC : IsStable C) (hs : IsSuspensionSection s)
    (H : IsSuspensionTriangulation s ι) (q : ℤ) : ∃! Θ, IsFirstPageIso ι G q Θ := by
  obtain ⟨Θ, h⟩ := exists_isFirstPageIso ι G hC hs H q
  exact ⟨Θ, h, fun _ h' ↦ eq_of_isFirstPageIso ι G hC hs H h' h⟩

end

end HigherAlgebra.FilteredObjects
