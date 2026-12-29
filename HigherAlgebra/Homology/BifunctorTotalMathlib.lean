module

public import HigherAlgebra.Homology.BifunctorTotalAssociator
public import Mathlib.Algebra.Homology.BifunctorAssociator

/-!
# Existence of total complexes of biadditive functors

Mathlib defines the total complex `HomologicalComplex.mapBifunctor` of two complexes for a functor
`F : C₁ ⥤ C₂ ⥤ D`. For nonnegatively graded chain complexes we show the following.

* The total complexes exist if `D` has finite coproducts.
* They form a `BifunctorTotalData`, for `F` and for a functor `T` on `C₁ × C₂` in place of `F`.
* Let `a` be a natural isomorphism from `T₂.obj (T₁.obj (x, y), z)` to `T₄.obj (x, T₃.obj (y, z))`,
  for biadditive functors with values in categories with finite coproducts. Then there is an
  associativity isomorphism for `a` between the total complexes of three variables. It is Mathlib's
  `HomologicalComplex.mapBifunctorAssociator`.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

namespace HigherAlgebra.BifunctorTotalData

section

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  [Preadditive C₂] {D : Type u₃} [Category.{v₃} D] [Preadditive D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X, (F.obj X).PreservesZeroMorphisms]

/-- A nonnegative degree is the sum of only finitely many pairs of nonnegative degrees. -/
private lemma finite_preimage_π (m : ℕ) : Finite ((ComplexShape.π (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) (ComplexShape.down ℕ)) ⁻¹' {m}) :=
  ((Finset.antidiagonal m).finite_toSet.subset fun x hx => by simpa using hx).to_subtype

/-- An additive functor preserves finite coproducts. -/
private lemma preservesColimit_discrete_of_additive {A : Type u₁} [Category.{v₁} A]
    [Preadditive A] [HasFiniteCoproducts A] {B : Type u₂} [Category.{v₂} B] [Preadditive B]
    {J : Type} (hJ : Finite J) (G : A ⥤ B) [G.Additive] (X : J → A) :
    PreservesColimit (Discrete.functor X) G := by
  have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := A)
  have := Fintype.ofFinite J

  have := preservesCoproductsOfShape_of_preservesBiproductsOfShape G (J := J)
  infer_instance

/-- The total complexes for nonnegatively graded chain complexes only need finite coproducts. -/
theorem hasMapBifunctor [HasFiniteCoproducts D] (K : ChainComplex C₁ ℕ) (L : ChainComplex C₂ ℕ) :
    HasMapBifunctor K L F (ComplexShape.down ℕ) := fun m => by
  have := finite_preimage_π m
  infer_instance

variable [∀ (K : ChainComplex C₁ ℕ) (L : ChainComplex C₂ ℕ),
  HasMapBifunctor K L F (ComplexShape.down ℕ)]

/-- Mathlib's total complexes of a bifunctor `F` give a decomposition for the functor of two
variables that belongs to `F`. -/
noncomputable def ofMapBifunctor : BifunctorTotalData (Functor.uncurry.obj F)
    (Functor.uncurry.obj (F.map₂HomologicalComplex (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ))) where
  ι K L p q m h := ιMapBifunctor K L F (ComplexShape.down ℕ) p q m h
  isColimit K L m := Cofan.IsColimit.mk _
    (fun s => mapBifunctorDesc fun p q h => s.inj ⟨(p, q), h⟩)
    (fun s x => ι_mapBifunctorDesc _ _ _ _)
    (fun s f h => mapBifunctor.hom_ext fun p q hpq =>
      (h ⟨(p, q), hpq⟩).trans (ι_mapBifunctorDesc (K₁ := K) (K₂ := L) (F := F)
        (c := ComplexShape.down ℕ) (fun p q h => s.inj ⟨(p, q), h⟩) p q hpq).symm)
  ι_d K L p q m h := by
    change _ ≫ (mapBifunctor K L F (ComplexShape.down ℕ)).d (m + 1) m = _
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
    congr 1
    · obtain _ | p := p
      · rw [dite_eq_right (by omega)]
        exact mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp)
      · rw [dite_eq_left (by omega), mapBifunctor.d₁_eq K L _ _
          (i₁ := p + 1) (i₁' := p) (by simp) q m (by change p + q = m; omega)]
        exact (one_smul _ _).trans (congrArg (· ≫ _)
          ((congrArg (_ ≫ ·) ((F.obj _).map_id _)).trans (Category.comp_id _)).symm)
    · obtain _ | q := q
      · rw [dite_eq_right (by omega)]
        exact mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp)
      · rw [dite_eq_left (by omega), mapBifunctor.d₂_eq K L _ _
          p (i₂ := q + 1) (i₂' := q) (by simp) m (by change p + q = m; omega)]
        refine Eq.trans ?_ (congrArg (fun f => (-1 : ℤ) ^ p • f ≫ _)
          ((congrArg (· ≫ _) (NatTrans.congr_app (F.map_id _) _)).trans (Category.id_comp _)).symm)
        change ((-1 : ℤˣ) ^ p) • _ = _
        rw [Units.smul_def, Units.val_pow_eq_pow_val]
        rfl
  ι_map {K K' L L'} f g p q m h := by
    have h₁ := ι_mapBifunctorMap f (𝟙 L) F (ComplexShape.down ℕ) p q m h
    have h₂ := ι_mapBifunctorMap (𝟙 K') g F (ComplexShape.down ℕ) p q m h
    rw [HomologicalComplex.id_f, (F.obj _).map_id, Category.id_comp] at h₁
    rw [HomologicalComplex.id_f, F.map_id, NatTrans.id_app, Category.id_comp] at h₂
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

/-- The inclusions of the summands are those of Mathlib. -/
theorem ofMapBifunctor_ι (K : ChainComplex C₁ ℕ) (L : ChainComplex C₂ ℕ) (p q m : ℕ)
    (h : p + q = m) :
    (ofMapBifunctor F).ι K L p q m h = ιMapBifunctor K L F (ComplexShape.down ℕ) p q m h := by
  rfl

end

section

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  [Preadditive C₂] {D : Type u₃} [Category.{v₃} D] [Preadditive D] (T : C₁ × C₂ ⥤ D)
  [(Functor.curry.obj T).PreservesZeroMorphisms]
  [∀ X, ((Functor.curry.obj T).obj X).PreservesZeroMorphisms]
  [∀ (K : ChainComplex C₁ ℕ) (L : ChainComplex C₂ ℕ),
    HasMapBifunctor K L (Functor.curry.obj T) (ComplexShape.down ℕ)]

/-- Mathlib's total complexes give a decomposition for every functor of two variables that is zero
on pairs with a zero morphism. -/
noncomputable def ofCurry : BifunctorTotalData T
    (Functor.uncurry.obj ((Functor.curry.obj T).map₂HomologicalComplex (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ))) :=
  (ofMapBifunctor (Functor.curry.obj T)).ofIsoLeft (Functor.currying.counitIso.app T)

/-- The inclusions of the summands are those of Mathlib. -/
theorem ofCurry_ι (K : ChainComplex C₁ ℕ) (L : ChainComplex C₂ ℕ) (p q m : ℕ) (h : p + q = m) :
    (ofCurry T).ι K L p q m h =
      ιMapBifunctor K L (Functor.curry.obj T) (ComplexShape.down ℕ) p q m h := by
  rw [ofCurry, ofIsoLeft_ι, ofMapBifunctor_ι]
  exact Category.id_comp _

end

section

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  [Preadditive C₂] {C₃ : Type u₃} [Category.{v₃} C₃] [Preadditive C₃]
  {D₁ : Type u₄} [Category.{v₄} D₁] [Preadditive D₁] {D₂ : Type u₅} [Category.{v₅} D₂]
  [Preadditive D₂] {E : Type u₆} [Category.{v₆} E] [Preadditive E]

/-- Mathlib's associativity isomorphism of total complexes is given on each summand by the
associativity isomorphism of the functors. -/
theorem ι_mapBifunctorAssociator_hom_f {F₁₂ : C₁ ⥤ C₂ ⥤ D₁} {G : D₁ ⥤ C₃ ⥤ E} {F : C₁ ⥤ D₂ ⥤ E}
    {G₂₃ : C₂ ⥤ C₃ ⥤ D₂} [F₁₂.PreservesZeroMorphisms] [∀ X, (F₁₂.obj X).PreservesZeroMorphisms]
    [G.Additive] [∀ X, (G.obj X).PreservesZeroMorphisms] [G₂₃.PreservesZeroMorphisms]
    [∀ X, (G₂₃.obj X).PreservesZeroMorphisms] [F.PreservesZeroMorphisms]
    [∀ X, (F.obj X).Additive] (associator : bifunctorComp₁₂ F₁₂ G ≅ bifunctorComp₂₃ F G₂₃)
    (K : ChainComplex C₁ ℕ) (L : ChainComplex C₂ ℕ) (M : ChainComplex C₃ ℕ)
    [HasMapBifunctor K L F₁₂ (ComplexShape.down ℕ)]
    [HasMapBifunctor L M G₂₃ (ComplexShape.down ℕ)]
    [HasMapBifunctor (mapBifunctor K L F₁₂ (ComplexShape.down ℕ)) M G (ComplexShape.down ℕ)]
    [HasMapBifunctor K (mapBifunctor L M G₂₃ (ComplexShape.down ℕ)) F (ComplexShape.down ℕ)]
    [HasGoodTrifunctor₁₂Obj F₁₂ G K L M (ComplexShape.down ℕ) (ComplexShape.down ℕ)]
    [HasGoodTrifunctor₂₃Obj F G₂₃ K L M (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ)]
    (p q r d e m : ℕ) (h₁ : p + q = d) (h₂ : d + r = m) (h₃ : q + r = e) (h₄ : p + e = m) :
    (G.map (ιMapBifunctor K L F₁₂ (ComplexShape.down ℕ) p q d h₁)).app (M.X r) ≫
        ιMapBifunctor _ M G (ComplexShape.down ℕ) d r m h₂ ≫
          (mapBifunctorAssociator associator K L M (ComplexShape.down ℕ) (ComplexShape.down ℕ)
            (ComplexShape.down ℕ)).hom.f m =
      ((associator.hom.app (K.X p)).app (L.X q)).app (M.X r) ≫
        (F.obj (K.X p)).map (ιMapBifunctor L M G₂₃ (ComplexShape.down ℕ) q r e h₃) ≫
          ιMapBifunctor K _ F (ComplexShape.down ℕ) p e m h₄ := by
  rw [← mapBifunctor₂₃.ι_eq F G₂₃ K L M (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) p q r e m h₃ h₄, ← Category.assoc,
    ← mapBifunctor₁₂.ι_eq F₁₂ G K L M (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q r d m h₁ h₂]
  exact ι_mapBifunctorAssociatorX_hom associator K L M (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) p q r m _

variable {T₁ : C₁ × C₂ ⥤ D₁} {T₂ : D₁ × C₃ ⥤ E} {T₃ : C₂ × C₃ ⥤ D₂} {T₄ : C₁ × D₂ ⥤ E}
  {Q₁ : ChainComplex C₁ ℕ × ChainComplex C₂ ℕ ⥤ ChainComplex D₁ ℕ}
  {Q₂ : ChainComplex D₁ ℕ × ChainComplex C₃ ℕ ⥤ ChainComplex E ℕ}
  {Q₃ : ChainComplex C₂ ℕ × ChainComplex C₃ ℕ ⥤ ChainComplex D₂ ℕ}
  {Q₄ : ChainComplex C₁ ℕ × ChainComplex D₂ ℕ ⥤ ChainComplex E ℕ}
  (t₁ : BifunctorTotalData T₁ Q₁) (t₂ : BifunctorTotalData T₂ Q₂)
  (t₃ : BifunctorTotalData T₃ Q₃) (t₄ : BifunctorTotalData T₄ Q₄)

/-- An associativity isomorphism of biadditive functors gives an associativity isomorphism of the
total complexes of three variables. -/
theorem exists_isAssociator [HasFiniteCoproducts D₁] [HasFiniteCoproducts D₂]
    [HasFiniteCoproducts E] (hT₁ : IsBiadditive T₁) (hT₂ : IsBiadditive T₂)
    (hT₃ : IsBiadditive T₃) (hT₄ : IsBiadditive T₄)
    (a : T₁.prod (𝟭 C₃) ⋙ T₂ ≅ prod.associator C₁ C₂ C₃ ⋙ (𝟭 C₁).prod T₃ ⋙ T₄)
    (K : ChainComplex C₁ ℕ) (L : ChainComplex C₂ ℕ) (M : ChainComplex C₃ ℕ) :
    ∃ κ : Q₂.obj (Q₁.obj (K, L), M) ≅ Q₄.obj (K, Q₃.obj (L, M)),
      IsAssociator t₁ t₂ t₃ t₄ a.hom κ.hom := by
  have := hT₁.additive_curry
  have := hT₁.additive_curry_obj
  have := hT₂.additive_curry
  have := hT₂.additive_curry_obj
  have := hT₃.additive_curry
  have := hT₃.additive_curry_obj
  have := hT₄.additive_curry
  have := hT₄.additive_curry_obj
  have := hasMapBifunctor (Functor.curry.obj T₁)
  have := hasMapBifunctor (Functor.curry.obj T₂)
  have := hasMapBifunctor (Functor.curry.obj T₃)
  have := hasMapBifunctor (Functor.curry.obj T₄)
  have : HasGoodTrifunctor₁₂Obj (Functor.curry.obj T₁) (Functor.curry.obj T₂) K L M
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) := fun d r => by
    have : ((Functor.curry.obj T₂).flip.obj (M.X r)).Additive := hT₂.additive_sectL (M.X r)
    exact preservesColimit_discrete_of_additive (finite_preimage_π d) _ _
  have : HasGoodTrifunctor₂₃Obj (Functor.curry.obj T₄) (Functor.curry.obj T₃) K L M
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) := fun p e =>
    preservesColimit_discrete_of_additive (finite_preimage_π e) _ _
  let associator : bifunctorComp₁₂ (Functor.curry.obj T₁) (Functor.curry.obj T₂) ≅
      bifunctorComp₂₃ (Functor.curry.obj T₄) (Functor.curry.obj T₃) :=
    NatIso.ofComponents (fun x => NatIso.ofComponents (fun y => NatIso.ofComponents
      (fun z => a.app ((x, y), z))
        fun {z z'} f => by
          have h := a.hom.naturality (X := ((x, y), z)) (Y := ((x, y), z')) ((𝟙 x, 𝟙 y), f)
          have e₁ : T₁.map ((𝟙 x, 𝟙 y) : (x, y) ⟶ (x, y)) = 𝟙 _ := T₁.map_id (x, y)
          refine Eq.trans ?_ h
          exact congrArg (· ≫ _) (congrArg (map₂ T₂ · f) e₁).symm)
        fun {y y'} f => NatTrans.ext <| funext fun z =>
          a.hom.naturality (X := ((x, y), z)) (Y := ((x, y'), z)) ((𝟙 x, f), 𝟙 z))
      fun {x x'} f => NatTrans.ext <| funext fun y => NatTrans.ext <| funext fun z => by
        have h := a.hom.naturality (X := ((x, y), z)) (Y := ((x', y), z)) ((f, 𝟙 y), 𝟙 z)
        have e₁ : T₃.map ((𝟙 y, 𝟙 z) : (y, z) ⟶ (y, z)) = 𝟙 _ := T₃.map_id (y, z)
        refine h.trans ?_
        exact congrArg (_ ≫ ·) (congrArg (map₂ T₄ f ·) e₁)
  let κ := mapBifunctorAssociator associator K L M (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    (ComplexShape.down ℕ)
  have hκ : IsAssociator (ofCurry T₁) (ofCurry T₂) (ofCurry T₃) (ofCurry T₄) a.hom κ.hom := by
    intro p q r d e m h₁ h₂ h₃ h₄
    rw [ofCurry_ι, ofCurry_ι, ofCurry_ι, ofCurry_ι]
    exact ι_mapBifunctorAssociator_hom_f associator K L M p q r d e m h₁ h₂ h₃ h₄
  let Q₂' := Functor.uncurry.obj ((Functor.curry.obj T₂).map₂HomologicalComplex
    (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  let Q₄' := Functor.uncurry.obj ((Functor.curry.obj T₄).map₂HomologicalComplex
    (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  exact ⟨(t₂.iso (ofCurry T₂)).app (_, M) ≪≫
    Q₂'.mapIso (((t₁.iso (ofCurry T₁)).app (K, L)).prod (Iso.refl M)) ≪≫ κ ≪≫
      Q₄'.mapIso ((Iso.refl K).prod (((ofCurry T₃).iso t₃).app (L, M))) ≪≫
        ((ofCurry T₄).iso t₄).app (K, _), hκ.of_iso t₁ t₂ t₃ t₄⟩

end

end HigherAlgebra.BifunctorTotalData
