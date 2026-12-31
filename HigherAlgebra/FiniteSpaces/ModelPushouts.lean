module

public import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherAlgebra.FiniteSpaces.Subdivision
import HigherToposTheory.Chapter2.SimplicialCylinderAttachment
import HigherToposTheory.Chapter1.LocalizedKanMaps
import LeanFormalizations.Quasicategories.ExInfinityFibrant
import LeanFormalizations.Quasicategories.ExInfinityWeakEquivalence
import LeanFormalizations.Quasicategories.KanPushoutGluing
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# Finite models of pushouts

Represent the two arrows on finite models and replace both by mapping
cylinders. The cylinder homotopies turn commutativity in the homotopy
category into strictly commuting maps to a fibrant span.
-/

open CategoryTheory Limits MonoidalCategory SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.FiniteSpaces

/-- The simplicial set is isomorphic to a finite simplicial set in the
Kan homotopy category. No fibrancy of either object is required. -/
@[expose] public def HasFiniteModel (X : SSet.{u}) : Prop :=
  ∃ K : SSet.{u}, K.Finite ∧
    Nonempty (toKanHomotopyCategory.obj K ≅ toKanHomotopyCategory.obj X)

private theorem finitePushout {A B C : SSet.{u}} [A.Finite] [B.Finite] [C.Finite]
    (f : A ⟶ B) (g : A ⟶ C) : (pushout f g).Finite := by
  apply SSet.finite_of_isColimit (pushoutIsPushout f g)
  rintro (_ | _ | _) <;> dsimp <;> infer_instance

-- Thicken the finite target along the homotopy witnessing commutativity.
private theorem finiteCylinder {K L Y : SSet.{u}} [K.Finite] [L.Finite] [Y.KanComplex]
    (p : K ⟶ L) (b : L ⟶ Y) (u : K ⟶ Y) (hb : IsIso (toKanHomotopyCategory.map b))
    (h : toKanHomotopyCategory.map p ≫ toKanHomotopyCategory.map b =
      toKanHomotopyCategory.map u) :
    ∃ (T : SSet.{u}) (_ : T.Finite) (i : K ⟶ T) (_ : Mono i) (v : T ⟶ Y),
      IsIso (toKanHomotopyCategory.map v) ∧ i ≫ v = u := by
  rw [← Functor.map_comp] at h
  obtain ⟨H⟩ := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).mp h
  let sq := IsPushout.of_hasPushout (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) p
  let v := sq.desc H.h b H.h₀
  refine ⟨_, finitePushout _ p, _, mono_terminalFace_of_isPushout sq, v, ?_, ?_⟩
  · have hι : SSet.anodyneExtensions (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) :=
      leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyneExtensions_initialCylinderEndpoint K)
    have ht := isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (SSet.anodyneExtensions.of_isPushout sq.flip hι)
    have hc : IsIso (toKanHomotopyCategory.map (pushout.inr _ p) ≫
        toKanHomotopyCategory.map v) := by
      rw [← Functor.map_comp, show pushout.inr _ p ≫ v = b from sq.inr_desc _ _ _]
      exact hb
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map (pushout.inr _ p)) _
  · rw [Category.assoc, show pushout.inl _ p ≫ v = H.h from sq.inl_desc _ _ _]
    exact H.h₁

private theorem modelMap {X : SSet.{u}} [X.KanComplex] (h : HasFiniteModel X) :
    ∃ (K : SSet.{u}) (_ : K.Finite) (v : K ⟶ X),
      IsIso (toKanHomotopyCategory.map v) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := h
  obtain ⟨v, hv⟩ := surjective_map_into_kan_of_geometric_localization
    (X := K) (Y := X) toKanHomotopyCategory e.hom
  exact ⟨K, hK, v, hv.symm ▸ e.isIso_hom⟩

-- A finite span with a pointwise weak equivalence to the given span.
-- Both upper attaching maps are monomorphisms after the cylinder construction.
private theorem finiteSpan {A B C : SSet.{u}} [A.KanComplex] [B.KanComplex] [C.KanComplex]
    (f : A ⟶ B) (g : A ⟶ C) (ha : HasFiniteModel A)
    (hb : HasFiniteModel B) (hc : HasFiniteModel C) :
    ∃ (K L M : SSet.{u}) (_ : K.Finite) (_ : L.Finite) (_ : M.Finite)
      (p : K ⟶ L) (q : K ⟶ M) (_ : Mono p) (_ : Mono q)
      (a : K ⟶ A) (b : L ⟶ B) (c : M ⟶ C),
      IsIso (toKanHomotopyCategory.map a) ∧ IsIso (toKanHomotopyCategory.map b) ∧
      IsIso (toKanHomotopyCategory.map c) ∧ p ≫ b = a ≫ f ∧ q ≫ c = a ≫ g := by
  obtain ⟨K, _, a, _⟩ := modelMap ha
  obtain ⟨L, _, b, _⟩ := modelMap hb
  obtain ⟨M, _, c, _⟩ := modelMap hc
  let F := toKanHomotopyCategory.{u}
  obtain ⟨T, _, w, p, q, hw, hp, hq⟩ :=
    exists_finite_span_approximation (F.map (a ≫ f) ≫ inv (F.map b))
      (F.map (a ≫ g) ≫ inv (F.map c))
  have hf : F.map p ≫ F.map b = F.map ((w ≫ a) ≫ f) := by
    rw [← hp, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.assoc, F.map_comp w]
  have hg : F.map q ≫ F.map c = F.map ((w ≫ a) ≫ g) := by
    rw [← hq, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.assoc, F.map_comp w]
  obtain ⟨U, hU, i, hi, v, hv, e⟩ := finiteCylinder p b _ inferInstance hf
  obtain ⟨V, hV, j, hj, z, hz, d⟩ := finiteCylinder q c _ inferInstance hg
  have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp hw
  exact ⟨T, U, V, inferInstance, hU, hV, i, j, hi, hj, w ≫ a, v, z,
    by rw [Functor.map_comp]; infer_instance, hv, hz, e, d⟩

private theorem modelEx {X : SSet.{u}} (hx : HasFiniteModel X) :
    HasFiniteModel (exInfinity.obj X) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hx
  have := isIso_toKanHomotopyCategory_map_exInfinityUnit X
  exact ⟨K, hK, ⟨e ≪≫ asIso (toKanHomotopyCategory.map (exInfinityUnit.app X))⟩⟩

/-- A pushout along a monomorphism has a finite model if each member of
the span does. Only one attaching map has to be monic. -/
public theorem HasFiniteModel.of_isPushout {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D} [Mono f]
    (sq : IsPushout f g i j) (ha : HasFiniteModel A)
    (hb : HasFiniteModel B) (hc : HasFiniteModel C) : HasFiniteModel D := by
  let F := exInfinity.{u}
  let : (F.obj A).KanComplex := kanComplex_exInfinity A
  let : (F.obj B).KanComplex := kanComplex_exInfinity B
  let : (F.obj C).KanComplex := kanComplex_exInfinity C
  let : Mono (F.map f) := F.map_mono f
  -- We compare both pushouts to the pushout of the fibrant span.
  obtain ⟨K, L, M, _, _, _, p, q, _, _, a, b, c, ha', hb', hc', hf, hg⟩ :=
    finiteSpan (F.map f) (F.map g) (modelEx ha) (modelEx hb) (modelEx hc)
  let m := pushout.map p q (F.map f) (F.map g) b c a hf hg
  have hm : IsIso (toKanHomotopyCategory.map m) :=
    isIso_toKanHomotopyCategory_map_pushout_map p q (F.map f) (F.map g)
      a b c hf hg ha' hb' hc'
  let η := exInfinityUnit.{u}
  have he : f ≫ η.app B ≫ pushout.inl (F.map f) (F.map g) =
      g ≫ η.app C ≫ pushout.inr (F.map f) (F.map g) := by
    have ef : f ≫ η.app B = η.app A ≫ F.map f := η.naturality f
    have eg : g ≫ η.app C = η.app A ≫ F.map g := η.naturality g
    rw [← Category.assoc, ← Category.assoc, ef, eg, Category.assoc, Category.assoc,
      pushout.condition]
  let n := sq.desc _ _ he
  have hn : IsIso (toKanHomotopyCategory.map n) :=
    isIso_toKanHomotopyCategory_map_of_isPushout sq (IsPushout.of_hasPushout (F.map f) (F.map g))
      (η.app A) (η.app B) (η.app C) n (η.naturality f) (η.naturality g)
      (sq.inl_desc _ _ he) (sq.inr_desc _ _ he)
      (isIso_toKanHomotopyCategory_map_exInfinityUnit A)
      (isIso_toKanHomotopyCategory_map_exInfinityUnit B)
      (isIso_toKanHomotopyCategory_map_exInfinityUnit C)
  exact ⟨_, finitePushout p q, ⟨asIso (toKanHomotopyCategory.map m) ≪≫
    (asIso (toKanHomotopyCategory.map n)).symm⟩⟩

end HigherAlgebra.FiniteSpaces
