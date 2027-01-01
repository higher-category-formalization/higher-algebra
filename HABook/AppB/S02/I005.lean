module

public import HASpec.AppB.S02.I005
import all HABook.AppB.S01.I009
import all HABook.AppB.S02.I007
import HigherAlgebra.MarkedSimplicialSet.LiftAdjunction
import HigherAlgebra.MarkedSimplicialSet.PatternLifting
import HigherAlgebra.ModelCategory.QuillenFibrantTest

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open HomotopicalAlgebra HigherAlgebra
open HigherAlgebra.SimplicialCategory (IsLocal)
open HigherToposTheory (IsLeftQuillenBifunctor IsLeftQuillenProductBifunctor MarkedSSet
  MarkedSSetOver PushoutProductModelAxiom simplicialLeftCone)
open scoped Simplicial

universe u

namespace HABook

variable {S S' : SSet.{u}}
  {M : Set ((Δ[1] : SSet.{u}) ⟶ S)} {T : Set ((Δ[2] : SSet.{u}) ⟶ S)}
  {A : Type u} {K : A → SSet.{u}} {p : ∀ α, simplicialLeftCone (K α) ⟶ S}
  {M' : Set ((Δ[1] : SSet.{u}) ⟶ S')} {T' : Set ((Δ[2] : SSet.{u}) ⟶ S')}
  {B : Type u} {L : B → SSet.{u}} {q : ∀ β, simplicialLeftCone (L β) ⟶ S'}

/-- Fixing the second factor of the product over the two bases gives a left adjoint. -/
private theorem isLeftAdjoint_externalProduct_flip_obj
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (Y : MarkedOver M') : ((externalProduct (M := M)).flip.obj Y).IsLeftAdjoint :=
  MarkedOver.isLeftAdjoint_of_forgetBase_iso hp.const_mem (hp.prod hq).const_mem _
    (tensorRight Y.obj.left) (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
      (Category.comp_id _).trans ((tensorHom_id f.hom.left _).symm.trans
        (Category.id_comp _).symm))

/-- Fixing the first factor of the product over the two bases gives a left adjoint. -/
private theorem isLeftAdjoint_externalProduct_obj
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    (X : MarkedOver M) : ((externalProduct (M' := M')).obj X).IsLeftAdjoint :=
  MarkedOver.isLeftAdjoint_of_forgetBase_iso hq.const_mem (hp.prod hq).const_mem _
    (tensorLeft X.obj.left) (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
      (Category.comp_id _).trans ((id_tensorHom _ f.hom.left).symm.trans
        (Category.id_comp _).symm))

/-- Proposition B.1.9 for an arbitrary choice of the pushout corner. -/
private theorem productAnodyne_corner
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) {X' Y' : MarkedOver M'} (g : X' ⟶ Y')
    (hf : MarkedOver.cofibrations M f) (hg : MarkedOver.cofibrations M' g)
    (h : patternAnodyne M T p f ∨ patternAnodyne M' T' q g)
    (P : externalProduct.PushoutObjObj f g) :
    productAnodyne (T := T) (T' := T') p q P.ι := by
  refine anodyne_of_markedCorner hp hq f g P (.ofHasPushout _ _ _) ?_
  rcases h with h | h
  · exact pushoutProduct_canonical_left hp hq f g h hg
  · exact pushoutProduct_canonical_right hp hq f g hf h

/-- The pushout corner of two cofibrations is a cofibration. -/
private theorem cofibrations_corner
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    {X Y : MarkedOver M} (f : X ⟶ Y) {X' Y' : MarkedOver M'} (g : X' ⟶ Y')
    (hf : MarkedOver.cofibrations M f) (hg : MarkedOver.cofibrations M' g)
    (P : externalProduct.PushoutObjObj f g) :
    MarkedOver.cofibrations (prodSimplices M M') P.ι := by
  let F := MarkedOver.underlying (prodSimplices M M')
  have := MarkedOver.underlying_isLeftAdjoint (hp.prod hq).const_mem
  have : Mono f.hom.left.hom := hf
  have : Mono g.hom.left.hom := hg
  let Q : (curriedTensor SSet.{u}).PushoutObjObj f.hom.left.hom g.hom.left.hom :=
    { pt := F.obj P.pt
      inl := F.map P.inl
      inr := F.map P.inr
      isPushout := by
        have H := P.isPushout.map F
        change IsPushout (f.hom.left.hom ⊗ₘ 𝟙 X'.obj.left.obj)
          (𝟙 X.obj.left.obj ⊗ₘ g.hom.left.hom) _ _ at H
        rwa [tensorHom_id, id_tensorHom] at H
      ι := F.map P.ι
      inl_ι := ((F.map_comp _ _).symm.trans (congrArg F.map P.inl_ι)).trans
        (id_tensorHom _ g.hom.left.hom)
      inr_ι := ((F.map_comp _ _).symm.trans (congrArg F.map P.inr_ι)).trans
        (tensorHom_id f.hom.left.hom _) }
  exact SSet.mono_pushoutProduct Q

/-- A left adjoint between marked slices preserves trivial cofibrations if it preserves cofibrations
and pattern-anodyne maps and sends trivial fibrations to weak equivalences. Its right adjoint then
preserves the local objects, which are the fibrant ones. -/
private theorem map_trivialCofibrations {U V : SSet.{u}}
    {N : Set ((Δ[1] : SSet.{u}) ⟶ U)} {R : Set ((Δ[2] : SSet.{u}) ⟶ U)}
    {C : Type u} {D : C → SSet.{u}} {r : ∀ γ, simplicialLeftCone (D γ) ⟶ U}
    {N' : Set ((Δ[1] : SSet.{u}) ⟶ V)} {R' : Set ((Δ[2] : SSet.{u}) ⟶ V)}
    {C' : Type u} {D' : C' → SSet.{u}} {r' : ∀ γ, simplicialLeftCone (D' γ) ⟶ V}
    [ModelCategory (MarkedOver N)] [ModelCategory (MarkedOver N')]
    (hc : ∀ ⦃X Y : MarkedOver N⦄ (i : X ⟶ Y), Cofibration i ↔ MarkedOver.cofibrations N i)
    (hc' : ∀ ⦃X Y : MarkedOver N'⦄ (i : X ⟶ Y), Cofibration i ↔ MarkedOver.cofibrations N' i)
    (hf : ∀ X : MarkedOver N, IsFibrant X ↔ IsLocal (patternAnodyne N R r) X)
    (hf' : ∀ X : MarkedOver N', IsFibrant X ↔ IsLocal (patternAnodyne N' R' r') X)
    (F : MarkedOver N ⥤ MarkedOver N') [F.IsLeftAdjoint]
    (hF : ∀ ⦃X Y : MarkedOver N⦄ (i : X ⟶ Y), MarkedOver.cofibrations N i →
      MarkedOver.cofibrations N' (F.map i))
    (hA : ∀ ⦃X Y : MarkedOver N⦄ (i : X ⟶ Y), patternAnodyne N R r i →
      patternAnodyne N' R' r' (F.map i))
    (ht : ∀ ⦃X Y : MarkedOver N⦄ (i : X ⟶ Y), trivialFibrations _ i → WeakEquivalence (F.map i))
    {X Y : MarkedOver N} (i : X ⟶ Y) (hi : trivialCofibrations _ i) :
    trivialCofibrations _ (F.map i) := by
  let adj := Adjunction.ofIsLeftAdjoint F
  refine (isQuillenAdjunction_of_fibrant_pullback adj (fun _ _ j hj ↦ ?_) ht fun Z hZ ↦ ?_).2 i hi
  · exact (cofibration_iff _).1 ((hc' _).2 (hF j ((hc j).1 ((cofibration_iff j).2 hj))))
  · refine (hf _).2 fun X Y j hj ↦ ⟨fun {a b} _ ↦ ?_⟩
    have := (hf' Z).1 hZ _ (hA j hj)
    have sq : CommSq ((adj.homEquiv _ _).symm a) (F.map j) (terminal.from Z) (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    refine ⟨⟨⟨adj.homEquiv _ _ sq.lift, ?_, terminal.hom_ext _ _⟩⟩⟩
    rw [← adj.homEquiv_naturality_left, sq.fac_left, Equiv.apply_symm_apply]

/-- The right lifting property for the cofibrations passes to a map over another base whose
underlying marked map is a base change. -/
private theorem rlp_of_isPullback {N : Set ((Δ[1] : SSet.{u}) ⟶ S)}
    {N' : Set ((Δ[1] : SSet.{u}) ⟶ S')}
    {X Y : MarkedOver N} (i : X ⟶ Y) {X' Y' : MarkedOver N'} (i' : X' ⟶ Y')
    {a : X'.obj.left ⟶ X.obj.left} {b : Y'.obj.left ⟶ Y.obj.left}
    (h : IsPullback a i'.hom.left i.hom.left b)
    (hi : (MarkedOver.cofibrations N).rlp i) : (MarkedOver.cofibrations N').rlp i' := by
  let W := (MorphismProperty.monomorphisms SSet.{u}).inverseImage MarkedSSet.forget
  exact (MarkedOver.rlp_inverseImage_forgetBase_iff W i').2 (W.rlp.of_isPullback h
    ((MarkedOver.rlp_inverseImage_forgetBase_iff W i).1 hi))

/-- A product with a fixed factor is a base change, in the first variable. -/
private theorem isPullback_fst_tensorHom {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {X Y : C} (f : X ⟶ Y) (Z : C) :
    IsPullback (fst X Z) (f ⊗ₘ 𝟙 Z) f (fst Y Z) :=
  ⟨⟨(tensorHom_fst f (𝟙 Z)).symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ lift s.fst (s.snd ≫ snd Y Z)) (fun _ ↦ lift_fst _ _)
    (fun s ↦ by
      apply CartesianMonoidalCategory.hom_ext <;> simp [s.condition])
    (fun s m h₁ h₂ ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · simpa using h₁
      · simp [← h₂])⟩⟩

/-- A product with a fixed factor is a base change, in the second variable. -/
private theorem isPullback_snd_tensorHom {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {X Y : C} (f : X ⟶ Y) (Z : C) :
    IsPullback (snd Z X) (𝟙 Z ⊗ₘ f) f (snd Z Y) :=
  ⟨⟨(tensorHom_snd (𝟙 Z) f).symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ lift (s.snd ≫ fst Z Y) s.fst) (fun _ ↦ lift_snd _ _)
    (fun s ↦ by
      apply CartesianMonoidalCategory.hom_ext <;> simp [s.condition])
    (fun s m h₁ h₂ ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · simp [← h₂]
      · simpa using h₁)⟩⟩

/-- The left Quillen property of the product, for any model structures with the specified
cofibrations and with the local objects as fibrant objects. -/
private theorem isLeftQuillenBifunctor_externalProduct
    (hp : IsCategoricalPattern S M T K p) (hq : IsCategoricalPattern S' M' T' L q)
    [ModelCategory (MarkedOver M)] [ModelCategory (MarkedOver M')]
    [ModelCategory (MarkedOver (prodSimplices M M'))]
    (hc : ∀ ⦃X Y : MarkedOver M⦄ (i : X ⟶ Y), Cofibration i ↔ MarkedOver.cofibrations M i)
    (hf : ∀ X : MarkedOver M, IsFibrant X ↔ IsLocal (patternAnodyne M T p) X)
    (hc' : ∀ ⦃X Y : MarkedOver M'⦄ (i : X ⟶ Y), Cofibration i ↔ MarkedOver.cofibrations M' i)
    (hf' : ∀ X : MarkedOver M', IsFibrant X ↔ IsLocal (patternAnodyne M' T' q) X)
    (hcP : ∀ ⦃X Y : MarkedOver (prodSimplices M M')⦄ (i : X ⟶ Y),
      Cofibration i ↔ MarkedOver.cofibrations _ i)
    (hfP : ∀ X : MarkedOver (prodSimplices M M'),
      IsFibrant X ↔ IsLocal (productAnodyne (T := T) (T' := T') p q) X) :
    IsLeftQuillenBifunctor (externalProduct (M := M) (M' := M')) := by
  have hr := isLeftAdjoint_externalProduct_flip_obj hp hq
  have hl := isLeftAdjoint_externalProduct_obj hp hq
  have rlpP {X Y : MarkedOver (prodSimplices M M')} (i : X ⟶ Y)
      (h : (MarkedOver.cofibrations _).rlp i) : WeakEquivalence i := by
    have : cofibrations _ = MarkedOver.cofibrations (prodSimplices M M') := by
      ext _ _ j
      exact (cofibration_iff j).symm.trans (hcP j)
    rw [← this, cofibrations_rlp] at h
    exact ((mem_trivialFibrations_iff i).1 h).2
  have rlpL {X Y : MarkedOver M} (i : X ⟶ Y) (h : trivialFibrations _ i) :
      (MarkedOver.cofibrations M).rlp i := by
    rw [← cofibrations_rlp] at h
    exact fun _ _ j hj ↦ h j ((cofibration_iff j).1 ((hc j).2 hj))
  have rlpR {X Y : MarkedOver M'} (i : X ⟶ Y) (h : trivialFibrations _ i) :
      (MarkedOver.cofibrations M').rlp i := by
    rw [← cofibrations_rlp] at h
    exact fun _ _ j hj ↦ h j ((cofibration_iff j).1 ((hc' j).2 hj))
  have initL (X : MarkedOver M) : MarkedOver.cofibrations M (initial.to X) :=
    MarkedOver.cofibrations_initial hp.const_mem X
  have initR (Y : MarkedOver M') : MarkedOver.cofibrations M' (initial.to Y) :=
    MarkedOver.cofibrations_initial hq.const_mem Y
  -- The product with a fixed object preserves trivial cofibrations in both variables.
  have left (Y : MarkedOver M') {X₀ X₁ : MarkedOver M} (i : X₀ ⟶ X₁)
      (hi : trivialCofibrations _ i) :
      trivialCofibrations _ ((externalProduct.flip.obj Y).map i) := by
    refine map_trivialCofibrations hc hcP hf hfP _ (fun _ _ j hj ↦ ?_) (fun _ _ j hj ↦ ?_)
      (fun X X' j hj ↦ rlpP _ ?_) i hi
    · exact cofibrations_corner hp hq j (initial.to Y) hj (initR Y)
        (.ofIsInitialRight externalProduct j _ initialIsInitial)
    · exact productAnodyne_corner hp hq j (initial.to Y)
        (patternAnodyne_le_cofibrations hp.const_mem _ hj) (initR Y) (.inl hj)
        (.ofIsInitialRight externalProduct j _ initialIsInitial)
    · refine rlp_of_isPullback j _ (a := fst _ _) (b := fst _ _) ?_ (rlpL j hj)
      exact isPullback_fst_tensorHom j.hom.left Y.obj.left
  have right (X : MarkedOver M) {Y₀ Y₁ : MarkedOver M'} (i : Y₀ ⟶ Y₁)
      (hi : trivialCofibrations _ i) :
      trivialCofibrations _ ((externalProduct.obj X).map i) := by
    refine map_trivialCofibrations hc' hcP hf' hfP _ (fun _ _ j hj ↦ ?_) (fun _ _ j hj ↦ ?_)
      (fun Y Y' j hj ↦ rlpP _ ?_) i hi
    · exact cofibrations_corner hp hq (initial.to X) j (initL X) hj
        (.ofIsInitialLeft externalProduct _ j initialIsInitial)
    · exact productAnodyne_corner hp hq (initial.to X) j (initL X)
        (patternAnodyne_le_cofibrations hq.const_mem _ hj) (.inr hj)
        (.ofIsInitialLeft externalProduct _ j initialIsInitial)
    · refine rlp_of_isPullback j _ (a := snd _ _) (b := snd _ _) ?_ (rlpR j hj)
      exact isPullback_snd_tensorHom j.hom.left X.obj.left
  refine ⟨fun X ↦ inferInstance, fun Y ↦ inferInstance, fun X₀ X₁ Y₀ Y₁ i j P hi hj ↦ ?_⟩
  have hP : Cofibration P.ι := (hcP _).2 (cofibrations_corner hp hq i j ((hc i).1 hi)
    ((hc' j).1 hj) P)
  refine ⟨hP, fun hw ↦ (mem_trivialCofibrations_iff _).2 ⟨hP, ?_⟩⟩
  rcases hw with hw | hw
  · have h₀ := left Y₀ i ((mem_trivialCofibrations_iff i).2 ⟨hi, hw⟩)
    have h₁ := left Y₁ i ((mem_trivialCofibrations_iff i).2 ⟨hi, hw⟩)
    have := ((mem_trivialCofibrations_iff _).1
      (MorphismProperty.of_isPushout P.isPushout.flip h₀)).2
    have h : WeakEquivalence (P.inr ≫ P.ι) := by
      rw [P.inr_ι]
      exact ((mem_trivialCofibrations_iff _).1 h₁).2
    exact weakEquivalence_of_precomp P.inr P.ι
  · have h₀ := right X₀ j ((mem_trivialCofibrations_iff j).2 ⟨hj, hw⟩)
    have h₁ := right X₁ j ((mem_trivialCofibrations_iff j).2 ⟨hj, hw⟩)
    have := ((mem_trivialCofibrations_iff _).1
      (MorphismProperty.of_isPushout P.isPushout h₀)).2
    have h : WeakEquivalence (P.inl ≫ P.ι) := by
      rw [P.inl_ι]
      exact ((mem_trivialCofibrations_iff _).1 h₁).2
    exact weakEquivalence_of_precomp P.inl P.ι

/-- Higher Algebra, Remark B.2.5. The product of marked simplicial sets over two categorical
patterns is a left Quillen bifunctor. -/
public theorem categoricalPatternProductLeftQuillen :
    HASpec.categoricalPatternProductLeftQuillen.{u} := by
  unfold HASpec.categoricalPatternProductLeftQuillen
  intro isPattern over models product S S' M T A K p M' T' B L q hP hP' edges triangles I shape
    diagram hProd comparison exterior F
  let _ : ModelCategory (MarkedOver M) := (models S M T A K p hP).choose
  let _ : ModelCategory (MarkedOver M') := (models S' M' T' B L q hP').choose
  let _ : ModelCategory (MarkedOver (prodSimplices M M')) :=
    (models (S ⨯ S') edges triangles I shape diagram hProd).choose
  have hp : IsCategoricalPattern S M T K p := hP
  have hq : IsCategoricalPattern S' M' T' L q := hP'
  have h₁ := (models S M T A K p hP).choose_spec.2.1
  have h₂ := (models S' M' T' B L q hP').choose_spec.2.1
  have h₃ := (models (S ⨯ S') edges triangles I shape diagram hProd).choose_spec.2.1
  have hd : diagram = prodPatternDiagram p q := by
    funext i
    rcases i with ⟨a, s'⟩ | ⟨s, b⟩ <;> rfl
  have hfib (X : MarkedOver (prodSimplices M M')) :
      HASpec.PatternFibrations.IsFibered edges triangles diagram X.obj ↔
        HASpec.PatternFibrations.IsFibered (prodSimplices M M') (prodSimplices T T')
          (prodPatternDiagram p q) X.obj := by rw [hd]; rfl
  have key := isLeftQuillenBifunctor_externalProduct hp hq h₁.1
    (fun X ↦ (h₁.2 X).trans (isLocal_iff_isFibered hp X).symm) h₂.1
    (fun X ↦ (h₂.2 X).trans (isLocal_iff_isFibered hq X).symm) h₃.1
    (fun X ↦ ((h₃.2 X).trans (hfib X)).trans (isLocal_iff_isFibered (hp.prod hq) X).symm)
  let F' : MarkedOver M × MarkedOver M' ⥤ MarkedOver (prodSimplices M M') := F
  have hbase (X : MarkedOver M) (Y : MarkedOver M') :
      (F'.obj (X, Y)).obj.hom.hom = productBase X Y := by
    change (X.obj.hom.hom ⊗ₘ Y.obj.hom.hom) ≫ comparison = productBase X Y
    apply Limits.prod.hom_ext
    · rw [Category.assoc, Limits.prod.lift_fst, tensorHom_fst]
      exact (Limits.prod.lift_fst _ _).symm
    · rw [Category.assoc, Limits.prod.lift_snd, tensorHom_snd]
      exact (Limits.prod.lift_snd _ _).symm
  have hmap {X X' : MarkedOver M} {Y Y' : MarkedOver M'} (f : X ⟶ X') (g : Y ⟶ Y') :
      (F'.map ((f, g) : (X, Y) ⟶ (X', Y'))).hom.left = f.hom.left ⊗ₘ g.hom.left := by
    change f.hom.left ▷ Y.obj.left ≫ X'.obj.left ◁ g.hom.left = _
    exact (tensorHom_def _ _).symm
  let a (X : MarkedOver M) (Y : MarkedOver M') :
      (externalProduct.obj X).obj Y ≅ ((Functor.curry.obj F').obj X).obj Y :=
    ObjectProperty.isoMk _ (Over.isoMk (Iso.refl _)
      (MarkedSSet.hom_ext ((Category.id_comp _).trans (hbase X Y))))
  have ha {X X' : MarkedOver M} {Y Y' : MarkedOver M'} (f : X ⟶ X') (g : Y ⟶ Y') :
      productMap f g ≫ (a X' Y').hom =
        (a X Y).hom ≫ F'.map ((f, g) : (X, Y) ⟶ (X', Y')) := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact (Category.comp_id (f.hom.left ⊗ₘ g.hom.left)).trans
      ((hmap f g).symm.trans (Category.id_comp _).symm)
  let e : externalProduct (M := M) (M' := M') ≅ Functor.curry.obj F' :=
    NatIso.ofComponents (fun X ↦ NatIso.ofComponents (a X) fun g ↦ ha (𝟙 X) g) fun f ↦ by
      ext Y : 2
      exact ha f (𝟙 Y)
  exact (HigherToposTheory.isLeftQuillenProductBifunctor_iff F').2 (key.of_iso e)

end HABook
