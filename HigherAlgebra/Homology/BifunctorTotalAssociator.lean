module

public import HigherAlgebra.Homology.BifunctorTotal

/-!
# Associativity of the total complexes of biadditive functors

Let `T₁`, `T₂`, `T₃`, `T₄` be functors of two variables with a natural transformation `a` from
`T₂.obj (T₁.obj (x, y), z)` to `T₄.obj (x, T₃.obj (y, z))`. Suppose that each of them has an
extension to nonnegatively graded chain complexes, given by a `BifunctorTotalData`. The total
complexes of three variables decompose into summands for the triples `(p, q, r)`. A map between them
is an associativity map for `a` if it is `a` on each summand, without a sign. This is the predicate
`BifunctorTotalData.IsAssociator`.

Maps out of the total complexes of three variables are determined on the summands, so there is at
most one associativity map. We describe it by its components, and show that it is natural in the
three complexes and compatible with a change of the total complexes.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

namespace HigherAlgebra.BifunctorTotalData

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  [Preadditive C₂] {C₃ : Type u₃} [Category.{v₃} C₃] [Preadditive C₃]
  {D₁ : Type u₄} [Category.{v₄} D₁] [Preadditive D₁] {D₂ : Type u₅} [Category.{v₅} D₂]
  [Preadditive D₂] {E : Type u₆} [Category.{v₆} E] [Preadditive E]
  {T₁ : C₁ × C₂ ⥤ D₁} {T₂ : D₁ × C₃ ⥤ E} {T₃ : C₂ × C₃ ⥤ D₂} {T₄ : C₁ × D₂ ⥤ E}
  {Q₁ : ChainComplex C₁ ℕ × ChainComplex C₂ ℕ ⥤ ChainComplex D₁ ℕ}
  {Q₂ : ChainComplex D₁ ℕ × ChainComplex C₃ ℕ ⥤ ChainComplex E ℕ}
  {Q₃ : ChainComplex C₂ ℕ × ChainComplex C₃ ℕ ⥤ ChainComplex D₂ ℕ}
  {Q₄ : ChainComplex C₁ ℕ × ChainComplex D₂ ℕ ⥤ ChainComplex E ℕ}
  (t₁ : BifunctorTotalData T₁ Q₁) (t₂ : BifunctorTotalData T₂ Q₂)
  (t₃ : BifunctorTotalData T₃ Q₃) (t₄ : BifunctorTotalData T₄ Q₄)
  (a : T₁.prod (𝟭 C₃) ⋙ T₂ ⟶ prod.associator C₁ C₂ C₃ ⋙ (𝟭 C₁).prod T₃ ⋙ T₄)

/-- A map between the two total complexes of three variables is an associativity map for `a` if it
is given by `a` on each summand. -/
@[expose] def IsAssociator {K : ChainComplex C₁ ℕ} {L : ChainComplex C₂ ℕ} {M : ChainComplex C₃ ℕ}
    (κ : Q₂.obj (Q₁.obj (K, L), M) ⟶ Q₄.obj (K, Q₃.obj (L, M))) : Prop :=
  ∀ (p q r d e m : ℕ) (h₁ : p + q = d) (h₂ : d + r = m) (h₃ : q + r = e) (h₄ : p + e = m),
    map₂ T₂ (t₁.ι K L p q d h₁) (𝟙 (M.X r)) ≫ t₂.ι (Q₁.obj (K, L)) M d r m h₂ ≫ κ.f m =
      a.app ((K.X p, L.X q), M.X r) ≫ map₂ T₄ (𝟙 (K.X p)) (t₃.ι L M q r e h₃) ≫
        t₄.ι K (Q₃.obj (L, M)) p e m h₄

section

variable {K : ChainComplex C₁ ℕ} {L : ChainComplex C₂ ℕ} {M : ChainComplex C₃ ℕ} {m : ℕ} {Z : E}

/-- Maps out of a term of the total complex of three variables are determined on the summands. -/
theorem hom_ext₃ (hT₂ : IsBiadditive T₂) {f g : (Q₂.obj (Q₁.obj (K, L), M)).X m ⟶ Z}
    (h : ∀ p q r d h₁ h₂, map₂ T₂ (t₁.ι K L p q d h₁) (𝟙 (M.X r)) ≫ t₂.ι _ M d r m h₂ ≫ f =
      map₂ T₂ (t₁.ι K L p q d h₁) (𝟙 (M.X r)) ≫ t₂.ι _ M d r m h₂ ≫ g) : f = g :=
  t₂.hom_ext fun d r h₂ =>
    have := hT₂.additive_sectL (M.X r)
    t₁.hom_ext_map_ι (Prod.sectL D₁ (M.X r) ⋙ T₂) fun p q h₁ => h p q r d h₁ h₂

/-- Maps into a term of the total complex of three variables are determined by their components. -/
theorem hom_ext₃_π (hT₄ : IsBiadditive T₄) {f g : Z ⟶ (Q₄.obj (K, Q₃.obj (L, M))).X m}
    (h : ∀ p q r e h₃ h₄,
      f ≫ t₄.π K _ p e m h₄ ≫ map₂ T₄ (𝟙 (K.X p)) (t₃.π L M q r e h₃) =
        g ≫ t₄.π K _ p e m h₄ ≫ map₂ T₄ (𝟙 (K.X p)) (t₃.π L M q r e h₃)) : f = g :=
  t₄.hom_ext_π fun p e h₄ =>
    have := hT₄.additive_sectR (K.X p)
    t₃.hom_ext_map_π (Prod.sectR (K.X p) D₂ ⋙ T₄) fun q r h₃ =>
      (Category.assoc _ _ _).trans ((h p q r e h₃ h₄).trans (Category.assoc _ _ _).symm)

end

section

variable {K K' : ChainComplex C₁ ℕ} {L L' : ChainComplex C₂ ℕ} {M M' : ChainComplex C₃ ℕ}
  (f : K ⟶ K') (g : L ⟶ L') (h : M ⟶ M') (p q r d m : ℕ)

@[reassoc]
private lemma ι_map₁₂ (h₁ : p + q = d) (h₂ : d + r = m) :
    map₂ T₂ (t₁.ι K L p q d h₁) (𝟙 (M.X r)) ≫ t₂.ι _ M d r m h₂ ≫
        (map₂ Q₂ (map₂ Q₁ f g) h).f m =
      map₂ T₂ (map₂ T₁ (f.f p) (g.f q)) (h.f r) ≫
        map₂ T₂ (t₁.ι K' L' p q d h₁) (𝟙 (M'.X r)) ≫ t₂.ι _ M' d r m h₂ := by
  rw [t₂.ι_map, map₂_comp_assoc, map₂_comp_assoc, t₁.ι_map, Category.id_comp, Category.comp_id]

private lemma ι_map₃₄ (h₁ : q + r = d) (h₂ : p + d = m) :
    map₂ T₄ (𝟙 (K.X p)) (t₃.ι L M q r d h₁) ≫ t₄.ι K _ p d m h₂ ≫
        (map₂ Q₄ f (map₂ Q₃ g h)).f m =
      map₂ T₄ (f.f p) (map₂ T₃ (g.f q) (h.f r)) ≫
        map₂ T₄ (𝟙 (K'.X p)) (t₃.ι L' M' q r d h₁) ≫ t₄.ι K' _ p d m h₂ := by
  rw [t₄.ι_map, map₂_comp_assoc, map₂_comp_assoc, t₃.ι_map, Category.id_comp, Category.comp_id]

end

variable {t₁ t₂ t₃ t₄ a}

namespace IsAssociator

variable {K : ChainComplex C₁ ℕ} {L : ChainComplex C₂ ℕ} {M : ChainComplex C₃ ℕ}
  {κ : Q₂.obj (Q₁.obj (K, L), M) ⟶ Q₄.obj (K, Q₃.obj (L, M))}

/-- The components of an associativity map. -/
theorem f_π (hκ : IsAssociator t₁ t₂ t₃ t₄ a κ) (hT₂ : IsBiadditive T₂) (hT₄ : IsBiadditive T₄)
    (p q r d e m : ℕ) (h₁ : p + q = d) (h₂ : d + r = m) (h₃ : q + r = e) (h₄ : p + e = m) :
    κ.f m ≫ t₄.π K _ p e m h₄ ≫ map₂ T₄ (𝟙 (K.X p)) (t₃.π L M q r e h₃) =
      t₂.π _ M d r m h₂ ≫ map₂ T₂ (t₁.π K L p q d h₁) (𝟙 (M.X r)) ≫
        a.app ((K.X p, L.X q), M.X r) := by
  refine t₁.hom_ext₃ t₂ hT₂ fun p' q' r' d' h₁' h₂' => ?_
  have h := hκ p' q' r' d' (q' + r') m h₁' h₂' rfl (by omega)
  simp only [← Category.assoc] at h ⊢
  rw [h]
  simp only [Category.assoc]
  by_cases hp : p' = p
  · subst hp
    obtain rfl : e = q' + r' := by omega
    rw [t₄.ι_π_assoc, map₂_comp, Category.comp_id]
    by_cases hr : q' = q
    · subst hr
      obtain rfl : r' = r := by omega
      obtain rfl : d' = d := by omega
      rw [t₃.ι_π, t₂.ι_π_assoc, map₂_comp_assoc, t₁.ι_π, Category.comp_id, map₂_id, map₂_id,
        Category.id_comp]
      exact Category.comp_id _
    · rw [t₃.ι_π_of_ne _ _ hr, hT₄.map_zero_right, comp_zero,
        t₂.ι_π_of_ne_assoc _ _ (by omega), zero_comp, comp_zero]
  · rw [t₄.ι_π_of_ne_assoc _ _ hp, zero_comp, comp_zero, comp_zero]
    by_cases hd : d' = d
    · subst hd
      obtain rfl : r' = r := by omega
      rw [t₂.ι_π_assoc, map₂_comp_assoc, t₁.ι_π_of_ne _ _ hp, hT₂.map_zero_left, zero_comp]
    · rw [t₂.ι_π_of_ne_assoc _ _ hd, zero_comp, comp_zero]

/-- Associativity maps are natural. -/
theorem naturality {K' : ChainComplex C₁ ℕ} {L' : ChainComplex C₂ ℕ} {M' : ChainComplex C₃ ℕ}
    {κ' : Q₂.obj (Q₁.obj (K', L'), M') ⟶ Q₄.obj (K', Q₃.obj (L', M'))}
    (hκ : IsAssociator t₁ t₂ t₃ t₄ a κ) (hκ' : IsAssociator t₁ t₂ t₃ t₄ a κ')
    (hT₂ : IsBiadditive T₂) (f : K ⟶ K') (g : L ⟶ L') (h : M ⟶ M') :
    map₂ Q₂ (map₂ Q₁ f g) h ≫ κ' = κ ≫ map₂ Q₄ f (map₂ Q₃ g h) := by
  ext m
  refine t₁.hom_ext₃ t₂ hT₂ fun p q r d h₁ h₂ => ?_
  have e := a.naturality (X := ((K.X p, L.X q), M.X r)) (Y := ((K'.X p, L'.X q), M'.X r))
    ((f.f p, g.f q), h.f r)
  have e₁ := hκ p q r d (q + r) m h₁ h₂ rfl (by omega)
  have e₂ := hκ' p q r d (q + r) m h₁ h₂ rfl (by omega)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ι_map₁₂_assoc, e₂]
  have e₃ := congrArg (· ≫ (map₂ Q₄ f (map₂ Q₃ g h)).f m) e₁
  simp only [Category.assoc] at e₃
  refine Eq.trans ?_ e₃.symm
  rw [ι_map₃₄ t₃ t₄ f g h p q r _ m rfl (by omega)]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))

/-- Associativity maps for other choices of the total complexes. -/
theorem of_iso {Q₁' : ChainComplex C₁ ℕ × ChainComplex C₂ ℕ ⥤ ChainComplex D₁ ℕ}
    {Q₂' : ChainComplex D₁ ℕ × ChainComplex C₃ ℕ ⥤ ChainComplex E ℕ}
    {Q₃' : ChainComplex C₂ ℕ × ChainComplex C₃ ℕ ⥤ ChainComplex D₂ ℕ}
    {Q₄' : ChainComplex C₁ ℕ × ChainComplex D₂ ℕ ⥤ ChainComplex E ℕ}
    (t₁' : BifunctorTotalData T₁ Q₁') (t₂' : BifunctorTotalData T₂ Q₂')
    (t₃' : BifunctorTotalData T₃ Q₃') (t₄' : BifunctorTotalData T₄ Q₄')
    (hκ : IsAssociator t₁ t₂ t₃ t₄ a κ) :
    IsAssociator t₁' t₂' t₃' t₄' a
      ((t₂'.iso t₂).hom.app (_, M) ≫ map₂ Q₂ ((t₁'.iso t₁).hom.app (K, L)) (𝟙 M) ≫ κ ≫
        map₂ Q₄ (𝟙 K) ((t₃.iso t₃').hom.app (L, M)) ≫ (t₄.iso t₄').hom.app (K, _)) := by
  intro p q r d e m h₁ h₂ h₃ h₄
  have h := hκ p q r d e m h₁ h₂ h₃ h₄
  have h' := congrArg (· ≫ (map₂ Q₄ (𝟙 K) ((t₃.iso t₃').hom.app (L, M)) ≫
    (t₄.iso t₄').hom.app (K, _)).f m) h
  simp only [Category.assoc, HomologicalComplex.comp_f] at h' ⊢
  rw [t₂'.ι_iso_hom_app_f_assoc, t₂.ι_map_assoc, map₂_comp_assoc, t₁'.ι_iso_hom_app_f,
    HomologicalComplex.id_f, Category.comp_id, h', t₄.ι_map_assoc, t₄.ι_iso_hom_app_f,
    map₂_comp_assoc, t₃.ι_iso_hom_app_f, HomologicalComplex.id_f, Category.comp_id]

end IsAssociator

end HigherAlgebra.BifunctorTotalData
