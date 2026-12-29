module

public import HigherAlgebra.DoldKan.AlexanderWhitney.Bifunctor
public import HigherAlgebra.Homology.BifunctorTotalAssociator

/-!
# Associativity of the Alexander–Whitney maps of biadditive functors

Let `T₁`, `T₂`, `T₃`, `T₄` be biadditive functors with a natural transformation `a` from
`T₂.obj (T₁.obj (x, y), z)` to `T₄.obj (x, T₃.obj (y, z))`. Suppose that `κ` is the corresponding
map between the total complexes of three variables. Then the two ways to compose Alexander–Whitney
maps for three simplicial objects agree after `κ` and `a`.

For the unnormalized complexes we compare the components for `p + q + r = m`. Both sides are given
by `a` and by the restrictions of the three simplicial objects to the first, the middle and the last
segment of `⦋m⦌`. For the normalized complexes the statement follows, because the projections to the
normalizations are epimorphisms.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open CategoryTheory.SimplicialObject HigherAlgebra.DoldKan
open HigherToposTheory.ChainComplexMappingComposition
open scoped Simplicial DoldKan

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

namespace HigherAlgebra.BifunctorTotalData.IsAssociator

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  [Preadditive C₂] {C₃ : Type u₃} [Category.{v₃} C₃] [Preadditive C₃]
  {D₁ : Type u₄} [Category.{v₄} D₁] [Preadditive D₁] {D₂ : Type u₅} [Category.{v₅} D₂]
  [Preadditive D₂] {E : Type u₆} [Category.{v₆} E] [Preadditive E]
  {T₁ : C₁ × C₂ ⥤ D₁} {T₂ : D₁ × C₃ ⥤ E} {T₃ : C₂ × C₃ ⥤ D₂} {T₄ : C₁ × D₂ ⥤ E}
  {Q₁ : ChainComplex C₁ ℕ × ChainComplex C₂ ℕ ⥤ ChainComplex D₁ ℕ}
  {Q₂ : ChainComplex D₁ ℕ × ChainComplex C₃ ℕ ⥤ ChainComplex E ℕ}
  {Q₃ : ChainComplex C₂ ℕ × ChainComplex C₃ ℕ ⥤ ChainComplex D₂ ℕ}
  {Q₄ : ChainComplex C₁ ℕ × ChainComplex D₂ ℕ ⥤ ChainComplex E ℕ}
  {t₁ : BifunctorTotalData T₁ Q₁} {t₂ : BifunctorTotalData T₂ Q₂}
  {t₃ : BifunctorTotalData T₃ Q₃} {t₄ : BifunctorTotalData T₄ Q₄}
  {a : T₁.prod (𝟭 C₃) ⋙ T₂ ⟶ prod.associator C₁ C₂ C₃ ⋙ (𝟭 C₁).prod T₃ ⋙ T₄}
  (hT₁ : IsBiadditive T₁) (hT₂ : IsBiadditive T₂) (hT₃ : IsBiadditive T₃)
  (hT₄ : IsBiadditive T₄)
  {X : SimplicialObject C₁} {Y : SimplicialObject C₂} {Z : SimplicialObject C₃}

variable (a X Y Z) in
/-- The map of simplicial objects given by `a` in each degree. -/
abbrev levelwise : Functor.prod' (Functor.prod' X Y ⋙ T₁) Z ⋙ T₂ ⟶
    Functor.prod' X (Functor.prod' Y Z ⋙ T₃) ⋙ T₄ :=
  Functor.whiskerLeft (Functor.prod' (Functor.prod' X Y) Z) a

private lemma map_op_comp_map_op {C : Type*} [Category* C] (X : SimplicialObject C) {a b c : ℕ}
    {φ : ⦋a⦌ ⟶ ⦋b⦌} {ψ : ⦋b⦌ ⟶ ⦋c⦌} {θ : ⦋a⦌ ⟶ ⦋c⦌} (h : φ ≫ ψ = θ) :
    X.map ψ.op ≫ X.map φ.op = X.map θ.op := by
  rw [← h, op_comp, X.map_comp]

/-- The Alexander–Whitney maps are associative. -/
theorem alexanderWhitney
    {κ : Q₂.obj (Q₁.obj (K[X], K[Y]), K[Z]) ⟶ Q₄.obj (K[X], Q₃.obj (K[Y], K[Z]))}
    (hκ : IsAssociator t₁ t₂ t₃ t₄ a κ) :
    t₂.alexanderWhitney hT₂ (Functor.prod' X Y ⋙ T₁) Z ≫
        map₂ Q₂ (t₁.alexanderWhitney hT₁ X Y) (𝟙 K[Z]) ≫ κ =
      AlternatingFaceMapComplex.map (levelwise a X Y Z) ≫
        t₄.alexanderWhitney hT₄ X (Functor.prod' Y Z ⋙ T₃) ≫
          map₂ Q₄ (𝟙 K[X]) (t₃.alexanderWhitney hT₃ Y Z) := by
  ext m
  refine t₃.hom_ext₃_π t₄ hT₄ fun p q r e h₃ h₄ => ?_
  subst h₃ h₄
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [hκ.f_π hT₂ hT₄ p q r (p + q) (q + r) _ rfl (Nat.add_assoc _ _ _) rfl rfl,
    t₂.map_f_π_assoc, alexanderWhitney_f_π_assoc, t₄.map_f_π_assoc, alexanderWhitney_f_π_assoc,
    map₂_comp_assoc, map₂_comp_assoc, map₂_comp, map₂_comp, alexanderWhitney_f_π, Category.assoc,
    alexanderWhitney_f_π, Category.assoc]
  -- Both sides are given by the restrictions to three consecutive segments of the simplex.
  obtain ⟨h₁, h₂, h₃, h₄⟩ := triple_segments (r := p + (q + r)) (p := p) (q := q) (s := r)
    (by omega)
  refine Eq.trans (congrArg (· ≫ _) (congrArg₂ (map₂ T₂)
    ((map₂_comp T₁ _ _ _ _).trans (congrArg₂ (map₂ T₁) (map_op_comp_map_op X h₁)
      (map_op_comp_map_op Y h₂))) ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (Category.comp_id _)))) (Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg₂ (map₂ T₄)
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _))
    ((map₂_comp T₃ _ _ _ _).trans (congrArg₂ (map₂ T₃) (map_op_comp_map_op Y h₃)
      (map_op_comp_map_op Z h₄))))).symm)
  exact a.naturality (X := ((X _⦋_⦌, Y _⦋_⦌), Z _⦋_⦌)) (Y := ((X _⦋p⦌, Y _⦋q⦌), Z _⦋r⦌))
    ((X.map _, Y.map _), Z.map _)

variable {K : ChainComplex C₁ ℕ} {L : ChainComplex C₂ ℕ} {M : ChainComplex C₃ ℕ}
  {N₁ : ChainComplex D₁ ℕ} {N₃ : ChainComplex D₂ ℕ} {N₂ N₄ : ChainComplex E ℕ}
  (sX : Normalization X K) (sY : Normalization Y L) (sZ : Normalization Z M)
  (s₁ : Normalization (Functor.prod' X Y ⋙ T₁) N₁)
  (s₂ : Normalization (Functor.prod' (Functor.prod' X Y ⋙ T₁) Z ⋙ T₂) N₂)
  (s₃ : Normalization (Functor.prod' Y Z ⋙ T₃) N₃)
  (s₄ : Normalization (Functor.prod' X (Functor.prod' Y Z ⋙ T₃) ⋙ T₄) N₄)

/-- The normalized Alexander–Whitney maps are associative. Here `g` is the map between the
normalizations that is given by `a` in each degree. -/
theorem normalizedAlexanderWhitney
    {κ : Q₂.obj (Q₁.obj (K[X], K[Y]), K[Z]) ⟶ Q₄.obj (K[X], Q₃.obj (K[Y], K[Z]))}
    (hκ : IsAssociator t₁ t₂ t₃ t₄ a κ)
    {κ' : Q₂.obj (Q₁.obj (K, L), M) ⟶ Q₄.obj (K, Q₃.obj (L, M))}
    (hκ' : IsAssociator t₁ t₂ t₃ t₄ a κ') {g : N₂ ⟶ N₄}
    (hg : AlternatingFaceMapComplex.map (levelwise a X Y Z) ≫ s₄.r = s₂.r ≫ g) :
    t₂.normalizedAlexanderWhitney hT₂ s₁ sZ s₂ ≫
        map₂ Q₂ (t₁.normalizedAlexanderWhitney hT₁ sX sY s₁) (𝟙 M) ≫ κ' =
      g ≫ t₄.normalizedAlexanderWhitney hT₄ sX s₃ s₄ ≫
          map₂ Q₄ (𝟙 K) (t₃.normalizedAlexanderWhitney hT₃ sY sZ s₃) := by
  have : Epi s₂.r := (SplitEpi.mk _ s₂.retract).epi
  rw [← cancel_epi s₂.r, t₂.r_comp_normalizedAlexanderWhitney_assoc, ← reassoc_of% hg,
    t₄.r_comp_normalizedAlexanderWhitney_assoc, map₂_comp, map₂_comp_assoc,
    t₁.r_comp_normalizedAlexanderWhitney, t₃.r_comp_normalizedAlexanderWhitney, Category.comp_id,
    Category.comp_id, ← Category.id_comp sZ.r, ← map₂_comp_assoc,
    hκ.naturality hκ' hT₂ sX.r sY.r sZ.r, ← Category.id_comp sX.r, ← map₂_comp,
    Category.id_comp, Category.id_comp, reassoc_of% hκ.alexanderWhitney hT₁ hT₂ hT₃ hT₄]

end HigherAlgebra.BifunctorTotalData.IsAssociator
