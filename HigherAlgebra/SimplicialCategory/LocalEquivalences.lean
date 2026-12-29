module

public import HigherToposTheory.Chapter1.KanModelStructure
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter1.WeakSaturationMinimality
import HigherToposTheory.Chapter1.BousfieldLocalEquivalences
import HigherToposTheory.Chapter1.EnrichedDiagramLimits
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter4.QuillenTheoremA
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Local equivalences in a simplicial category

Let `C` be a simplicial category that is tensored and cotensored over simplicial sets, and let `J`
be a class of maps of `C`. An object `Z` is local if `Z ⟶ ⊤` has the right lifting property for
`J`. A map `A ⟶ B` is a local equivalence if `Map(B, Z) ⟶ Map(A, Z)` is a weak homotopy equivalence
for all local objects `Z`.

The structure `LocalizationData T cof J` lists conditions on a class `cof` of maps, which will be
the cofibrations of a model structure, and on `J`. The main condition is that
`Map(B, Z) ⟶ Map(A, Z)` is a Kan fibration for every map `A ⟶ B` in `cof` and every local object
`Z`. Under these conditions we prove that the maps in `cof` that are local equivalences are weakly
saturated, that local equivalences are stable under pushout along maps in `cof`, and that `cof` and
the local equivalences are compatible with the tensor.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet MonoidalCategory
open HigherToposTheory Functor MonoidalClosed
open LeanFormalizations.Quasicategories (toKanHomotopyCategory
  anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map)
open scoped Simplicial SSet.modelCategoryQuillen

universe w u

namespace HigherAlgebra.SimplicialCategory

attribute [local instance] KanModelStructure.originalKanModel

noncomputable section

variable {C : Type u} [Category.{w} C] [EnrichedOrdinaryCategory SSet.{w} C]

/-- The map `Map(Y, Z) ⟶ Map(X, Z)` given by `f : X ⟶ Y`. -/
abbrev precomp {X Y : C} (f : X ⟶ Y) (Z : C) : (Y ⟶[SSet.{w}] Z) ⟶ (X ⟶[SSet.{w}] Z) :=
  eHomWhiskerRight SSet.{w} f Z

/-- Precomposition with a composite. -/
theorem precomp_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (W : C) :
    precomp (f ≫ g) W = precomp g W ≫ precomp f W := eHomWhiskerRight_comp _ _ _ _

/-- Precomposition with an identity. -/
theorem precomp_id (X W : C) : precomp (𝟙 X) W = 𝟙 _ := eHomWhiskerRight_id _ _ _

variable (T : SimplicialTensorCotensor (C := C))

include T in
/-- A pushout square gives a pullback square of mapping spaces. -/
theorem isPullback_precomp {A A' B B' : C} {f : A ⟶ B} {g : A ⟶ A'} {h : B ⟶ B'} {k : A' ⟶ B'}
    (sq : IsPushout f g h k) (Z : C) : IsPullback (precomp h Z) (precomp k Z) (precomp f Z)
      (precomp g Z) := by
  have n1 {X Y : C} (i : X ⟶ Y) {K : SSet.{w}} (t : (T.tensor.obj Y).obj K ⟶ Z) :
      T.tensorHom.homEquiv ((T.tensor.map i).app K ≫ t) = T.tensorHom.homEquiv t ≫ precomp i Z :=
    T.tensorHom.homEquiv_naturality_one i t
  have n2 {X Y : C} (i : X ⟶ Y) {K : SSet.{w}} (t : K ⟶ (Y ⟶[SSet.{w}] Z)) :
      (T.tensor.map i).app K ≫ T.tensorHom.homEquiv.symm t =
        T.tensorHom.homEquiv.symm (t ≫ precomp i Z) := by
    rw [Equiv.eq_symm_apply, n1]; congr 1; exact Equiv.apply_symm_apply _ _
  refine ⟨⟨by rw [← precomp_comp, ← precomp_comp, sq.w]⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun s ↦ T.tensorHom.homEquiv
      ((sq.map (T.tensor.flip.obj s.pt)).desc (T.tensorHom.homEquiv.symm s.fst)
        (T.tensorHom.homEquiv.symm s.snd) ?_)) ?_ ?_ ?_⟩⟩
  · exact (n2 f _).trans ((congrArg _ s.condition).trans (n2 g _).symm)
  · intro s
    refine (n1 h _).symm.trans ?_
    refine (congrArg _ ((sq.map (T.tensor.flip.obj s.pt)).inl_desc _ _ _)).trans ?_
    exact Equiv.apply_symm_apply _ _
  · intro s
    refine (n1 k _).symm.trans ?_
    refine (congrArg _ ((sq.map (T.tensor.flip.obj s.pt)).inr_desc _ _ _)).trans ?_
    exact Equiv.apply_symm_apply _ _
  · intro s m h1 h2
    apply T.tensorHom.homEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply (sq.map (T.tensor.flip.obj s.pt)).hom_ext
    · refine Eq.trans ?_ ((sq.map (T.tensor.flip.obj s.pt)).inl_desc _ _ _).symm
      exact (n2 h _).trans (congrArg _ h1)
    · refine Eq.trans ?_ ((sq.map (T.tensor.flip.obj s.pt)).inr_desc _ _ _).symm
      exact (n2 k _).trans (congrArg _ h2)

private theorem comparison_aux {X P Q Z : C} {K L : SSet.{w}} (j : K ⟶ L) (m : P ⟶ Q)
    (a : K ⟶ (X ⟶[SSet.{w}] P)) (b : L ⟶ (X ⟶[SSet.{w}] Q))
    (h : a ≫ eHomWhiskerLeft SSet.{w} X m = j ≫ b) :
    K ◁ precomp m Z ≫ (a ⊗ₘ 𝟙 (P ⟶[SSet.{w}] Z)) ≫ eComp SSet.{w} X P Z =
      j ▷ (Q ⟶[SSet.{w}] Z) ≫ (b ⊗ₘ 𝟙 (Q ⟶[SSet.{w}] Z)) ≫ eComp SSet.{w} X Q Z := by
  rw [tensorHom_id, tensorHom_id, ← comp_whiskerRight_assoc, ← h, comp_whiskerRight_assoc,
    EnrichedFunctorCategory.eComp_middle, whisker_exchange_assoc]

/-- The map `Map(X ⊗ K, Z) ⟶ Map(X, Z) ^ K`. This is
`HigherToposTheory.SimplicialTensorCotensor.tensorMappingComparison`. We repeat the definition,
because the body of that definition is not exported and `comparison_naturality` uses it. -/
private abbrev comparison (X : C) (K : SSet.{w}) (Z : C) :
    ((T.tensor.obj X).obj K ⟶[SSet.{w}] Z) ⟶ (ihom K).obj (X ⟶[SSet.{w}] Z) :=
  curry (((T.tensorHom.adj X).unit.app K ⊗ₘ 𝟙 ((T.tensor.obj X).obj K ⟶[SSet.{w}] Z)) ≫
    eComp SSet.{w} X ((T.tensor.obj X).obj K) Z)

private instance comparison_isIso (X : C) (K : SSet.{w}) (Z : C) : IsIso (comparison T X K Z) :=
  T.isIso_tensor X Z K

private theorem comparison_naturality (X Z : C) {K L : SSet.{w}} (j : K ⟶ L) :
    precomp ((T.tensor.obj X).map j) Z ≫ comparison T X K Z =
      comparison T X L Z ≫ (MonoidalClosed.pre j).app (X ⟶[SSet.{w}] Z) := by
  apply uncurry_injective
  have hu : (T.tensorHom.adj X).unit.app K ≫
      eHomWhiskerLeft SSet.{w} X ((T.tensor.obj X).map j) = j ≫ (T.tensorHom.adj X).unit.app L :=
    ((T.tensorHom.adj X).unit.naturality j).symm
  have h1 : uncurry (comparison T X L Z ≫ (MonoidalClosed.pre j).app (X ⟶[SSet.{w}] Z)) =
      (j ▷ _) ≫ uncurry (comparison T X L Z) := by
    rw [MonoidalClosed.uncurry_pre_app]
  have h2 (K : SSet.{w}) : uncurry (comparison T X K Z) = (((T.tensorHom.adj X).unit.app K) ⊗ₘ
      𝟙 (((T.tensor.obj X).obj K) ⟶[SSet.{w}] Z)) ≫ eComp SSet.{w} X ((T.tensor.obj X).obj K) Z :=
    uncurry_curry _
  rw [h1, uncurry_natural_left, h2, h2]
  exact comparison_aux j _ _ _ hu

section Local

variable [HasTerminal C]

/-- An object `Z` is local for `J` if `Z ⟶ ⊤` has the right lifting property for `J`. -/
def IsLocal (J : MorphismProperty C) (Z : C) : Prop := J.rlp (terminal.from Z)

/-- The maps that induce weak homotopy equivalences on mapping spaces into local objects. -/
def localEquivalences (J : MorphismProperty C) : MorphismProperty C := fun _ _ f ↦
  ∀ Z, IsLocal J Z → simplicialGeometricWeakEquivalences (precomp f Z)

variable {J : MorphismProperty C}

/-- A map is a local equivalence if and only if it induces isomorphisms in the homotopy category of
Kan complexes on the mapping spaces into local objects. -/
theorem localEquivalences_iff {A B : C} (f : A ⟶ B) : localEquivalences J f ↔
    ∀ Z, IsLocal J Z → IsIso (toKanHomotopyCategory.map (precomp f Z)) :=
  forall₂_congr fun _ _ ↦ simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _

instance : (localEquivalences J).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    rw [localEquivalences_iff] at *
    intro Z hZ
    have := hf Z hZ; have := hg Z hZ
    rw [precomp_comp, Functor.map_comp]; infer_instance
  of_postcomp f g hg hfg := by
    rw [localEquivalences_iff] at *
    intro Z hZ
    have h1 := hg Z hZ; have h2 := hfg Z hZ
    rw [precomp_comp, Functor.map_comp] at h2
    exact (isIso_comp_left_iff _ _).1 h2
  of_precomp f g hf hfg := by
    rw [localEquivalences_iff] at *
    intro Z hZ
    have h1 := hf Z hZ; have h2 := hfg Z hZ
    rw [precomp_comp, Functor.map_comp] at h2
    exact (isIso_comp_right_iff _ _).1 h2

/-- Identities are local equivalences. -/
theorem localEquivalences_id (X : C) : localEquivalences J (𝟙 X) := by
  rw [localEquivalences_iff]; intro Z _; rw [precomp_id]; infer_instance

/-- Isomorphisms are local equivalences. -/
theorem localEquivalences_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : localEquivalences J f := by
  rw [localEquivalences_iff]; intro Z _
  have : IsIso (precomp f Z) := ⟨precomp (inv f) Z, by
    rw [← precomp_comp, IsIso.inv_hom_id, precomp_id],
    by rw [← precomp_comp, IsIso.hom_inv_id, precomp_id]⟩
  infer_instance

/-- If `p` has a section `s` and `p ≫ s` is a local equivalence, then `p` is a local equivalence. -/
theorem localEquivalences_of_section {X Y : C} (p : X ⟶ Y) (s : Y ⟶ X) (h : s ≫ p = 𝟙 Y)
    (h' : localEquivalences J (p ≫ s)) :
    localEquivalences J p := by
  have h0 := localEquivalences_id (J := J) Y
  rw [← h] at h0
  rw [localEquivalences_iff] at *
  intro Z hZ
  have h1 := h0 Z hZ
  have h2 := h' Z hZ
  rw [precomp_comp, Functor.map_comp] at h1 h2
  let a := toKanHomotopyCategory.map (precomp p Z)
  let b := toKanHomotopyCategory.map (precomp s Z)
  have h1' : IsIso (a ≫ b) := h1
  have h2' : IsIso (b ≫ a) := h2
  have : IsSplitMono a := ⟨⟨⟨b ≫ inv (a ≫ b), by rw [← Category.assoc]; exact IsIso.hom_inv_id _⟩⟩⟩
  have : IsSplitEpi a := ⟨⟨⟨inv (b ≫ a) ≫ b, by rw [Category.assoc]; exact IsIso.inv_hom_id _⟩⟩⟩
  exact isIso_of_mono_of_isSplitEpi a

end Local

section Tensor

variable [HasFiniteColimits C]

/-- The map `B ⊗ K ⊔ A ⊗ L ⟶ B ⊗ L`, with the pushout over `A ⊗ K`, for `i : A ⟶ B` and `j : K ⟶ L`.
This is `HigherToposTheory.SimplicialTensorCotensor.pushoutProduct` without a model structure on
`C`. -/
abbrev pushoutTensor {A B : C} {K L : SSet.{w}} (i : A ⟶ B) (j : K ⟶ L) :=
  (PushoutObjObj.ofHasPushout T.tensor i j).ι

/-- The pushout-product of `i` and `j` lifts against `p` if and only if `j` lifts against the map
`Map(B, X) ⟶ Map(A, X) ×_{Map(A, Y)} Map(B, Y)`. This is
`HigherToposTheory.SimplicialTensorCotensor.hasLiftingProperty_mappingComparison` without a model
structure on `C`. -/
theorem pushoutTensor_hasLift_iff_mapping {A B X Y : C} {K L : SSet.{w}} (i : A ⟶ B) (j : K ⟶ L)
    (p : X ⟶ Y) :
    HasLiftingProperty (pushoutTensor T i j) p ↔
      HasLiftingProperty j (PullbackObjObj.ofHasPullback (eHomFunctor SSet.{w} C) i p).π :=
  T.tensorHom.hasLiftingProperty_iff _ _

/-- Conditions on `cof` and `J` under which `cof` and the local equivalences are the cofibrations
and the weak equivalences of a model structure. -/
structure LocalizationData [HasTerminal C] (cof J : MorphismProperty C) : Prop where
  /-- The maps in `J` are local equivalences in `cof`. -/
  le : J ≤ cof ⊓ localEquivalences J
  /-- A map in `cof` induces Kan fibrations on the mapping spaces into local objects. -/
  fibration_precomp : ∀ {A B : C} (i : A ⟶ B), cof i → ∀ Z, IsLocal J Z → Fibration (precomp i Z)
  /-- The class `cof` is stable under pushout-products with monomorphisms. -/
  pushoutTensor_mem : ∀ {A B : C} {K L : SSet.{w}} (i : A ⟶ B) (j : K ⟶ L), cof i → Mono j →
    cof (pushoutTensor T i j)
  /-- Every object is cofibrant. -/
  initial_mem : ∀ X : C, cof (initial.to X)
  /-- The class `cof` is defined by a left lifting property. -/
  eq_rlp_llp : cof = cof.rlp.llp

end Tensor

variable [HasFiniteColimits C] [HasFiniteLimits C]

/-- The pushout-product of `i` and `j` lifts against `X ⟶ ⊤` if and only if `j` lifts against
`Map(B, X) ⟶ Map(A, X)`. This is
`HigherToposTheory.SimplicialTensorCotensor.hasLiftingProperty_pushoutProduct_terminal_iff` without
a model structure on `C`. -/
theorem pushoutTensor_hasLift_iff_precomp {A B X : C} {K L : SSet.{w}} (i : A ⟶ B) (j : K ⟶ L) :
    HasLiftingProperty (pushoutTensor T i j) (terminal.from X) ↔
      HasLiftingProperty j (precomp i X) := by
  have : ((eHomFunctor SSet.{w} C).obj (op A)).IsRightAdjoint := (T.tensorHom.adj A).isRightAdjoint
  have : ((eHomFunctor SSet.{w} C).obj (op B)).IsRightAdjoint := (T.tensorHom.adj B).isRightAdjoint
  exact T.tensorHom.hasLiftingProperty_iff _
    (PullbackObjObj.ofIsTerminal (eHomFunctor SSet.{w} C) i (terminal.from X) terminalIsTerminal)

/-- The pushout-product of `i` and `j` lifts against `p : X ⟶ Y` if and only if `i` lifts against
`X ^ L ⟶ X ^ K ×_{Y ^ K} Y ^ L`. This is
`HigherToposTheory.SimplicialTensorCotensor.hasLiftingProperty_cotensorComparison` without a model
structure on `C`. -/
theorem pushoutTensor_hasLift_iff_cotensor {A B X Y : C} {K L : SSet.{w}} (i : A ⟶ B) (j : K ⟶ L)
    (p : X ⟶ Y) :
    HasLiftingProperty (pushoutTensor T i j) p ↔
      HasLiftingProperty i (PullbackObjObj.ofHasPullback T.cotensor j p).π :=
  T.tensorCotensor.hasLiftingProperty_iff (PushoutObjObj.ofHasPushout T.tensor i j).flip _

variable {T} {cof J : MorphismProperty C}

namespace LocalizationData
variable (H : LocalizationData T cof J)
include H

/-- A map in `cof` is a local equivalence if and only if it induces trivial Kan fibrations on the
mapping spaces into local objects. -/
theorem localEquivalences_iff_rlp {A B : C} (i : A ⟶ B) (hi : cof i) : localEquivalences J i ↔
    ∀ Z, IsLocal J Z → (monomorphisms SSet.{w}).rlp (precomp i Z) := by
  refine forall₂_congr fun Z hZ ↦ ?_
  have := H.fibration_precomp i hi Z hZ
  exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).symm

/-- The mapping spaces into a local object are Kan complexes. -/
theorem kanComplex_mapping (X Z : C) (hZ : IsLocal J Z) :
    (X ⟶[SSet.{w}] Z).KanComplex := by
  have h1 := H.fibration_precomp _ (H.initial_mem X) Z hZ
  have ht : IsTerminal ((⊥_ C) ⟶[SSet.{w}] Z) := by
    refine IsTerminal.ofUniqueHom (fun K ↦ T.tensorHom.homEquiv
      ((initialIsInitial.isInitialObj (T.tensor.flip.obj K)).to Z)) fun K m ↦ ?_
    apply T.tensorHom.homEquiv.symm.injective
    exact (initialIsInitial.isInitialObj (T.tensor.flip.obj K)).hom_ext _ _
  have : IsFibrant ((⊥_ C) ⟶[SSet.{w}] Z) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) ht).2 inferInstance
  exact isFibrant_of_fibration (precomp (initial.to X) Z)

/-- The class `cof` is weakly saturated. -/
theorem isWeaklySaturated : IsWeaklySaturated.{w} cof := by
  rw [H.eq_rlp_llp]; infer_instance

/-- For a monomorphism `K ⟶ L` the map `X ⊗ K ⟶ X ⊗ L` is in `cof`. -/
theorem tensor_map_mem (X : C) {K L : SSet.{w}} (j : K ⟶ L) (hj : Mono j) :
    cof ((T.tensor.obj X).map j) := by
  have := H.isWeaklySaturated
  let P := PushoutObjObj.ofIsInitialLeft T.tensor (initial.to X) j initialIsInitial
  let Q := PushoutObjObj.ofHasPushout T.tensor (initial.to X) j
  let e := Q.isPushout.isoIsPushout _ _ P.isPushout
  have w : e.hom ≫ P.ι = Q.ι := by
    apply Q.hom_ext <;> simp [e]
  let e' : Arrow.mk Q.ι ≅ Arrow.mk P.ι :=
    Arrow.isoMk e (Iso.refl _) (by simpa using w)
  exact (cof.arrow_mk_iso_iff e').1 (H.pushoutTensor_mem _ j (H.initial_mem X) hj)

/-- If `A ⟶ B` is in `cof`, then so is `A ⊗ K ⟶ B ⊗ K`. -/
theorem tensor_map_app_mem {A B : C} (i : A ⟶ B) (hi : cof i) (K : SSet.{w}) :
    cof ((T.tensor.map i).app K) := by
  have := H.isWeaklySaturated
  let I := (⊥ : (Δ[0] : SSet.{w}).Subcomplex)
  let hI : IsInitial (I : SSet.{w}) := Subcomplex.isInitialBot
  let e0 := hI.uniqueUpToIso (initialIsInitial (C := SSet.{w}))
  have he : hI.to K = e0.hom ≫ initial.to K := hI.hom_ext _ _
  have hm : Mono (hI.to K) := by rw [he]; infer_instance
  let P := PushoutObjObj.ofIsInitialRight T.tensor i (hI.to K) hI
  let Q := PushoutObjObj.ofHasPushout T.tensor i (hI.to K)
  let e := Q.isPushout.isoIsPushout _ _ P.isPushout
  have w : e.hom ≫ P.ι = Q.ι := by
    apply Q.hom_ext <;> simp [e]
  let e' : Arrow.mk Q.ι ≅ Arrow.mk P.ι :=
    Arrow.isoMk e (Iso.refl _) (by simpa using w)
  exact (cof.arrow_mk_iso_iff e').1 (H.pushoutTensor_mem i _ hi hm)

/-- For an anodyne extension `K ⟶ L` the map `X ⊗ K ⟶ X ⊗ L` is a local equivalence. -/
theorem localEquivalences_tensor_map (X : C) {K L : SSet.{w}} (j : K ⟶ L)
    (hj : anodyneExtensions j) : localEquivalences J ((T.tensor.obj X).map j) := by
  intro Z hZ
  have := H.kanComplex_mapping X Z hZ
  have h : (monomorphisms SSet.{w}).rlp ((MonoidalClosed.pre j).app (X ⟶[SSet.{w}] Z)) :=
    hj.rlp_pre
  have h' := simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    (by rwa [trivialKanFibrations, ← SSet.rlp_monomorphisms])
  have i1 := comparison_isIso T X K Z
  have i2 := comparison_isIso T X L Z
  refine (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff (Arrow.isoMk (f := Arrow.mk _)
    (g := Arrow.mk _) (@asIso _ _ _ _ (comparison T X L Z) i2)
      (@asIso _ _ _ _ (comparison T X K Z) i1) ?_)).2 h'
  exact (comparison_naturality T X Z j).symm

/-- The maps in `cof` that are local equivalences are defined by a left lifting property. -/
theorem exists_eq_llp : ∃ P : MorphismProperty C, cof ⊓ localEquivalences J = P.llp := by
  refine ⟨fun X Y p ↦ cof.rlp p ∨ ∃ (Z : C) (_ : IsLocal J Z) (K L : SSet.{w}) (j : K ⟶ L)
    (_ : Mono j),
    Nonempty (Arrow.mk p ≅ Arrow.mk (PullbackObjObj.ofHasPullback T.cotensor j
      (terminal.from Z)).π), ?_⟩
  ext A B i
  constructor
  · rintro ⟨hc, hw⟩ X Y p (hp | ⟨Z, hZ, K, L, j, hj, ⟨e⟩⟩)
    · exact hp i hc
    · refine (HasLiftingProperty.iff_of_arrow_iso_right i e).2 ?_
      exact (pushoutTensor_hasLift_iff_cotensor T i j _).1
        ((pushoutTensor_hasLift_iff_precomp T i j).2
        ((H.localEquivalences_iff_rlp i hc).1 hw Z hZ j hj))
  · intro h
    have hc : cof i := by
      rw [H.eq_rlp_llp]
      exact fun X Y p hp ↦ h p (Or.inl hp)
    refine ⟨hc, (H.localEquivalences_iff_rlp i hc).2 fun Z hZ K L j hj ↦ ?_⟩
    exact (pushoutTensor_hasLift_iff_precomp T i j).1
      ((pushoutTensor_hasLift_iff_cotensor T i j _).2
      (h _ (Or.inr ⟨Z, hZ, K, L, j, hj, ⟨Iso.refl _⟩⟩)))

/-- The maps in `cof` that are local equivalences form a weakly saturated class. -/
theorem isWeaklySaturated_inf : IsWeaklySaturated.{w} (cof ⊓ localEquivalences J) := by
  obtain ⟨P, hP⟩ := H.exists_eq_llp
  rw [hP]; infer_instance

/-- The pushout of a local equivalence along a map in `cof` is a local equivalence. -/
theorem localEquivalences_of_isPushout {A B A' B' : C} {f : A ⟶ B} {g : A ⟶ A'} {h : B ⟶ B'}
    {k : A' ⟶ B'}
    (sq : IsPushout f g h k) (hf : cof f) (hg : localEquivalences J g) : localEquivalences J h := by
  intro Z hZ
  have := H.fibration_precomp f hf Z hZ
  have h1 := (isPullback_precomp T sq Z)
  exact (weakEquivalence_iff _).1 ((isRightProper_iff SSet.{w}).1 KanModelStructure.rightProper
    h1.flip this
    ((weakEquivalence_iff _).2 (hg Z hZ)))

/-- The pushout-product of a map in `cof` with an anodyne extension is a local equivalence in
`cof`. -/
theorem pushoutTensor_mem_of_anodyne {A B : C} (i : A ⟶ B) (hi : cof i) {K L : SSet.{w}} (j : K ⟶ L)
    (hj : anodyneExtensions j) : (cof ⊓ localEquivalences J) (pushoutTensor T i j) := by
  have hm : Mono j :=
    ((anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map _).1 hj).1
  have hi' := H.pushoutTensor_mem i j hi hm
  refine ⟨hi', ?_⟩
  have := H.isWeaklySaturated_inf
  let P := PushoutObjObj.ofHasPushout T.tensor i j
  have hP : (cof ⊓ localEquivalences J) P.inl :=
    (cof ⊓ localEquivalences J).of_isPushout P.isPushout
    ⟨H.tensor_map_mem A j hm, H.localEquivalences_tensor_map A j hj⟩
  exact (localEquivalences J).of_precomp P.inl P.ι hP.2
    (by rw [P.inl_ι]; exact H.localEquivalences_tensor_map B j hj)

/-- The pushout-product of a local equivalence in `cof` with a monomorphism is a local equivalence
in `cof`. -/
theorem pushoutTensor_mem_of_localEquivalences {A B : C} (i : A ⟶ B) (hi : cof i)
    (hw : localEquivalences J i) {K L : SSet.{w}} (j : K ⟶ L)
    (hj : Mono j) : (cof ⊓ localEquivalences J) (pushoutTensor T i j) := by
  have := H.isWeaklySaturated_inf
  refine ⟨H.pushoutTensor_mem i j hi hj, ?_⟩
  let P := PushoutObjObj.ofHasPushout T.tensor i j
  have ht (K : SSet.{w}) : (cof ⊓ localEquivalences J) ((T.tensor.map i).app K) :=
    ⟨H.tensor_map_app_mem i hi K, (H.localEquivalences_iff_rlp _ (H.tensor_map_app_mem i hi K)).2
      fun Z hZ ↦
      T.precomp_tensor_rlp_monomorphisms i K Z ((H.localEquivalences_iff_rlp i hi).1 hw Z hZ)⟩
  have hP : (cof ⊓ localEquivalences J) P.inr :=
    (cof ⊓ localEquivalences J).of_isPushout P.isPushout.flip (ht K)
  exact (localEquivalences J).of_precomp P.inr P.ι hP.2 (by rw [P.inr_ι]; exact (ht L).2)

end LocalizationData

end

end HigherAlgebra.SimplicialCategory
