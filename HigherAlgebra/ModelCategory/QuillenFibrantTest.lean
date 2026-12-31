module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-!
# A Quillen criterion using fibrant objects

For change of base in slices, postcomposition preserves trivial fibrations
because the lifting test forgets the structure map to the base. This lets us
test the right adjoint only on fibrant objects. The proof compares right
homotopies after applying the left adjoint and localizing.
-/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory

namespace HigherAlgebra

universe u v u' v'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [ModelCategory C] [ModelCategory D] {F : C ⥤ D} {G : D ⥤ C}

/-- If the right adjoint takes the target to a fibrant object, agreement on the image
of a trivial cofibration makes the transposes right homotopic. Thus the original
maps become equal after localization. -/
private theorem map_eq_of_agree (adj : F ⊣ G)
    (ht : ∀ ⦃X Y : C⦄ (p : X ⟶ Y), trivialFibrations C p → WeakEquivalence (F.map p))
    {A B : C} (i : A ⟶ B) [Cofibration i] [WeakEquivalence i]
    {Z : D} [IsFibrant (G.obj Z)] (f g : F.obj B ⟶ Z)
    (eq : F.map i ≫ f = F.map i ≫ g) :
    (weakEquivalences D).Q.map f = (weakEquivalences D).Q.map g := by
  let L := (weakEquivalences D).Q
  let a := adj.homEquiv _ _ f
  let b := adj.homEquiv _ _ g
  have hab : i ≫ a = i ≫ b := by
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, eq]
  let P := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C)
    (prod.lift (𝟙 (G.obj Z)) (𝟙 (G.obj Z)))
  have : Fibration P.p := (fibration_iff _).2 P.hp
  have : WeakEquivalence P.i := (weakEquivalence_iff _).2 P.hi.2
  let p₀ := P.p ≫ prod.fst
  let p₁ := P.p ≫ prod.snd
  have h₀ : P.i ≫ p₀ = 𝟙 _ := by rw [← Category.assoc, P.fac, prod.lift_fst]
  have h₁ : P.i ≫ p₁ = 𝟙 _ := by rw [← Category.assoc, P.fac, prod.lift_snd]
  have : Fibration p₀ := by unfold p₀; infer_instance
  have : WeakEquivalence p₀ := weakEquivalence_of_precomp_of_fac h₀
  have : IsIso (L.map (F.map p₀)) := (weakEquivalence_iff_localization_isIso _).1
    (ht _ ((mem_trivialFibrations_iff _).2 ⟨inferInstance, inferInstance⟩))
  -- The two endpoint maps have a common section, which becomes invertible.
  have e₀ : L.map (F.map P.i) ≫ L.map (F.map p₀) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, h₀, F.map_id, L.map_id]
  have e₁ : L.map (F.map P.i) ≫ L.map (F.map p₁) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, h₁, F.map_id, L.map_id]
  have : IsIso (L.map (F.map P.i)) := IsIso.of_isIso_fac_right e₀
  have ep := (cancel_epi (L.map (F.map P.i))).1 (e₀.trans e₁.symm)
  let sq : CommSq (i ≫ a ≫ P.i) i P.p (prod.lift a b) := by
    constructor
    apply prod.hom_ext <;> simp only [Category.assoc, P.fac, prod.lift_fst,
      prod.lift_snd, Category.comp_id, hab]
  have ha : sq.lift ≫ p₀ = a := by rw [← Category.assoc, sq.fac_right, prod.lift_fst]
  have hb : sq.lift ≫ p₁ = b := by rw [← Category.assoc, sq.fac_right, prod.lift_snd]
  have hf : F.map a ≫ adj.counit.app Z = f := (adj.homEquiv _ _).symm_apply_apply f
  have hg : F.map b ≫ adj.counit.app Z = g := (adj.homEquiv _ _).symm_apply_apply g
  have hmap : L.map (F.map a) = L.map (F.map b) := by
    calc
      _ = L.map (F.map (sq.lift ≫ p₀)) := congrArg (fun t => L.map (F.map t)) ha.symm
      _ = L.map (F.map (sq.lift ≫ p₁)) := by
        rw [F.map_comp sq.lift p₀, F.map_comp sq.lift p₁, L.map_comp, L.map_comp, ep]
      _ = _ := congrArg (fun t => L.map (F.map t)) hb
  change L.map f = L.map g
  rw [← hf, ← hg, L.map_comp, L.map_comp, hmap]

/-- A left adjoint preserving cofibrations and sending trivial fibrations to weak
equivalences is left Quillen if the right adjoint preserves fibrant objects. -/
public theorem isQuillenAdjunction_of_fibrant_pullback (adj : F ⊣ G)
    (hc : ∀ ⦃X Y : C⦄ (i : X ⟶ Y), cofibrations C i → cofibrations D (F.map i))
    (ht : ∀ ⦃X Y : C⦄ (p : X ⟶ Y), trivialFibrations C p → WeakEquivalence (F.map p))
    (hf : ∀ Z : D, IsFibrant Z → IsFibrant (G.obj Z)) : IsQuillenAdjunction adj := by
  refine ⟨hc, fun {A B} i hi => ⟨hc i hi.1, (weakEquivalence_iff _).1 ?_⟩⟩
  obtain ⟨hi₁, hi₂⟩ := (mem_trivialCofibrations_iff i).1 hi
  let L := (weakEquivalences D).Q
  let R := MorphismProperty.factorizationData (trivialCofibrations D) (fibrations D)
    (terminal.from (F.obj A))
  let S := MorphismProperty.factorizationData (trivialCofibrations D) (fibrations D)
    (terminal.from (F.obj B))
  have : IsFibrant R.Z := (isFibrant_iff_of_isTerminal R.p terminalIsTerminal).2
    ((fibration_iff _).2 R.hp)
  have : IsFibrant S.Z := (isFibrant_iff_of_isTerminal S.p terminalIsTerminal).2
    ((fibration_iff _).2 S.hp)
  have : IsFibrant (G.obj R.Z) := hf _ inferInstance
  have : IsFibrant (G.obj S.Z) := hf _ inferInstance
  have : IsIso (L.map R.i) := Localization.inverts L (weakEquivalences D) _ R.hi.2
  have : IsIso (L.map S.i) := Localization.inverts L (weakEquivalences D) _ S.hi.2
  obtain ⟨hr₁, hr₂⟩ := (mem_trivialCofibrations_iff R.i).1 R.hi
  -- Extend the fibrant replacement of F(A) over F(i) by adjunction.
  let sq : CommSq (adj.homEquiv _ _ R.i) i (terminal.from _) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let r := (adj.homEquiv B R.Z).symm sq.lift
  have hr : F.map i ≫ r = R.i := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply, sq.fac_left]
  -- Compare this extension with the fibrant replacement of F(B). In the
  -- localization both composites with r are invertible, hence so is F(i).
  let sq' : CommSq (F.map i ≫ S.i) R.i (terminal.from _) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have he : L.map (r ≫ sq'.lift) = L.map S.i :=
    map_eq_of_agree adj ht i _ _ (by rw [← Category.assoc, hr, sq'.fac_left])
  have e₁ : IsIso (L.map (F.map i) ≫ L.map r) := by
    rw [← Functor.map_comp, hr]
    infer_instance
  have e₂ : IsIso (L.map r ≫ L.map sq'.lift) := by
    rw [← Functor.map_comp, he]
    infer_instance
  have : IsSplitMono (L.map r) :=
    .mk' ⟨L.map sq'.lift ≫ inv (L.map r ≫ L.map sq'.lift), by simp [← Category.assoc]⟩
  have : IsSplitEpi (L.map r) :=
    .mk' ⟨inv (L.map (F.map i) ≫ L.map r) ≫ L.map (F.map i), by simp⟩
  have : IsIso (L.map r) := isIso_of_mono_of_isSplitEpi _
  exact (weakEquivalence_iff_localization_isIso _).2
    (IsIso.of_isIso_comp_right _ (L.map r))

end HigherAlgebra
