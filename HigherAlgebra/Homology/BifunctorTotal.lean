module

public import HigherAlgebra.Additive.Biadditive
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Data.Finset.NatAntidiagonal

/-!
# The total complex of a biadditive functor

Let `T` be a biadditive functor from `C₁ × C₂` to `D`. Its extension to nonnegatively graded chain
complexes sends `K` and `L` to a complex whose term of degree `m` is the coproduct of the objects
`T.obj (K.X p, L.X q)` with `p + q = m`. The differential is induced by those of `K` and of `L`, and
the second one gets the sign `(-1) ^ p`. `BifunctorTotalData T Q` consists of a decomposition of
this form for a functor `Q`.

The coproducts are finite, so there are also projections `π` to the summands. We describe the
differential, the action of `Q` on chain maps and the maps into the complexes by these projections.

This is the analogue of `NatTotalComplexData` for two variables. It is stated separately, because
here the categories `C₁` and `C₂` can lie in different universes and because Mathlib's tensor
product of complexes is of this form.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace HigherAlgebra

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  [Preadditive C₂] {D : Type u₃} [Category.{v₃} D] [Preadditive D]

/-- A decomposition of the terms of the complexes `Q.obj (K, L)` as coproducts of the values of `T`
on the terms of `K` and `L`, with the formulas for the differentials and for the action of `Q` on
chain maps. -/
structure BifunctorTotalData (T : C₁ × C₂ ⥤ D)
    (Q : ChainComplex C₁ ℕ × ChainComplex C₂ ℕ ⥤ ChainComplex D ℕ) where
  /-- The inclusion of a summand. -/
  ι (K : ChainComplex C₁ ℕ) (L : ChainComplex C₂ ℕ) (p q m : ℕ) (h : p + q = m) :
    T.obj (K.X p, L.X q) ⟶ (Q.obj (K, L)).X m
  /-- The inclusions form a coproduct. -/
  isColimit (K : ChainComplex C₁ ℕ) (L : ChainComplex C₂ ℕ) (m : ℕ) :
    IsColimit (Cofan.mk ((Q.obj (K, L)).X m)
      fun p : {p : ℕ × ℕ // p.1 + p.2 = m} => ι K L p.1.1 p.1.2 m p.2)
  /-- The differential on a summand. -/
  ι_d (K : ChainComplex C₁ ℕ) (L : ChainComplex C₂ ℕ) (p q m : ℕ) (h : p + q = m + 1) :
    ι K L p q (m + 1) h ≫ (Q.obj (K, L)).d (m + 1) m =
      (if h : p - 1 + q = m then map₂ T (K.d p (p - 1)) (𝟙 (L.X q)) ≫ ι K L (p - 1) q m h
        else 0) +
      if h : p + (q - 1) = m then
        (-1 : ℤ) ^ p • map₂ T (𝟙 (K.X p)) (L.d q (q - 1)) ≫ ι K L p (q - 1) m h
      else 0
  /-- Chain maps act on each summand separately. -/
  ι_map {K K' : ChainComplex C₁ ℕ} {L L' : ChainComplex C₂ ℕ} (f : K ⟶ K') (g : L ⟶ L')
    (p q m : ℕ) (h : p + q = m) :
    ι K L p q m h ≫ (map₂ Q f g).f m = map₂ T (f.f p) (g.f q) ≫ ι K' L' p q m h

namespace BifunctorTotalData

attribute [reassoc] ι_d ι_map

variable {T : C₁ × C₂ ⥤ D} {Q Q' : ChainComplex C₁ ℕ × ChainComplex C₂ ℕ ⥤ ChainComplex D ℕ}
  (t : BifunctorTotalData T Q)

section Components

variable {K : ChainComplex C₁ ℕ} {L : ChainComplex C₂ ℕ} {m : ℕ} {Y Z : D}

/-- Maps out of a term of `Q.obj (K, L)` are determined on the summands. -/
theorem hom_ext {f g : (Q.obj (K, L)).X m ⟶ Z}
    (h : ∀ p q hpq, t.ι K L p q m hpq ≫ f = t.ι K L p q m hpq ≫ g) : f = g :=
  (t.isColimit K L m).hom_ext fun ⟨⟨_, hpq⟩⟩ => h _ _ hpq

/-- The projection to a summand. -/
noncomputable def π (K : ChainComplex C₁ ℕ) (L : ChainComplex C₂ ℕ) (p q m : ℕ) (h : p + q = m) :
    (Q.obj (K, L)).X m ⟶ T.obj (K.X p, L.X q) :=
  Cofan.IsColimit.desc (t.isColimit K L m) fun x =>
    if h : x = ⟨(p, q), h⟩ then eqToHom (by rw [h]) else 0

/-- The inclusion of a summand is a right inverse of the projection to it. -/
@[reassoc (attr := simp)]
theorem ι_π (p q : ℕ) (h : p + q = m) : t.ι K L p q m h ≫ t.π K L p q m h = 𝟙 _ :=
  (Cofan.IsColimit.fac (t.isColimit K L m) _ ⟨(p, q), h⟩).trans (dite_eq_left rfl)

/-- The projection to a summand is zero on the other summands. -/
@[reassoc]
theorem ι_π_of_ne {p q p' q' : ℕ} (h : p + q = m) (h' : p' + q' = m) (hp : p ≠ p') :
    t.ι K L p q m h ≫ t.π K L p' q' m h' = 0 :=
  (Cofan.IsColimit.fac (t.isColimit K L m) _ ⟨(p, q), h⟩).trans
    (dite_eq_right fun e => hp (congrArg (fun x => x.1.1) e))

/-- The map into a term of `Q.obj (K, L)` with given components. -/
noncomputable def lift (g : ∀ p q, p + q = m → (Y ⟶ T.obj (K.X p, L.X q))) :
    Y ⟶ (Q.obj (K, L)).X m :=
  ∑ x ∈ (Finset.antidiagonal m).attach, g x.1.1 x.1.2 (Finset.mem_antidiagonal.1 x.2) ≫
    t.ι K L x.1.1 x.1.2 m (Finset.mem_antidiagonal.1 x.2)

/-- The map with given components is the sum over all pairs of degrees with sum `m`. -/
theorem lift_eq_sum (g : ∀ p q, p + q = m → (Y ⟶ T.obj (K.X p, L.X q))) :
    t.lift g = ∑ x ∈ (Finset.antidiagonal m).attach,
      g x.1.1 x.1.2 (Finset.mem_antidiagonal.1 x.2) ≫
        t.ι K L x.1.1 x.1.2 m (Finset.mem_antidiagonal.1 x.2) := by
  rfl

/-- The components of the map `t.lift g`. -/
@[reassoc (attr := simp)]
theorem lift_π (g : ∀ p q, p + q = m → (Y ⟶ T.obj (K.X p, L.X q))) (p q : ℕ) (h : p + q = m) :
    t.lift g ≫ t.π K L p q m h = g p q h := by
  rw [lift, Preadditive.sum_comp,
    Finset.sum_eq_single ⟨(p, q), Finset.mem_antidiagonal.2 h⟩ ?_ (by simp)]
  · simp
  · rintro ⟨⟨p', q'⟩, h'⟩ - hne
    have h' := Finset.mem_antidiagonal.1 h'
    rw [Category.assoc, t.ι_π_of_ne, comp_zero]
    rintro rfl
    exact hne (Subtype.ext (Prod.ext rfl (Nat.add_left_cancel (h'.trans h.symm))))

/-- The identity of a term of `Q.obj (K, L)` is the sum of the projections to the summands, followed
by the inclusions. -/
theorem lift_π_eq_id : t.lift (fun p q h => t.π K L p q m h) = 𝟙 _ := by
  refine t.hom_ext fun p q h => ?_
  rw [lift, Preadditive.comp_sum,
    Finset.sum_eq_single ⟨(p, q), Finset.mem_antidiagonal.2 h⟩ ?_ (by simp)]
  · simp
  · rintro ⟨⟨p', q'⟩, h'⟩ - hne
    have h' := Finset.mem_antidiagonal.1 h'
    rw [t.ι_π_of_ne_assoc, zero_comp]
    rintro rfl
    exact hne (Subtype.ext (Prod.ext rfl (Nat.add_left_cancel (h'.trans h.symm))))

/-- Let `G` be an additive functor. Maps into the value of `G` on a term of `Q.obj (K, L)` are
determined by their components. -/
theorem hom_ext_map_π {E : Type*} [Category* E] [Preadditive E] (G : D ⥤ E) [G.Additive] {Y : E}
    {f g : Y ⟶ G.obj ((Q.obj (K, L)).X m)}
    (h : ∀ p q hpq, f ≫ G.map (t.π K L p q m hpq) = g ≫ G.map (t.π K L p q m hpq)) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← G.map_id, ← t.lift_π_eq_id, lift, G.map_sum,
    Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [G.map_comp, reassoc_of% h]

/-- Let `G` be an additive functor. Maps out of the value of `G` on a term of `Q.obj (K, L)` are
determined on the summands. -/
theorem hom_ext_map_ι {E : Type*} [Category* E] [Preadditive E] (G : D ⥤ E) [G.Additive] {Z : E}
    {f g : G.obj ((Q.obj (K, L)).X m) ⟶ Z}
    (h : ∀ p q hpq, G.map (t.ι K L p q m hpq) ≫ f = G.map (t.ι K L p q m hpq) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← G.map_id, ← t.lift_π_eq_id, lift, G.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [G.map_comp, Category.assoc, Category.assoc, h]

/-- Maps into a term of `Q.obj (K, L)` are determined by their components. -/
theorem hom_ext_π {f g : Y ⟶ (Q.obj (K, L)).X m}
    (h : ∀ p q hpq, f ≫ t.π K L p q m hpq = g ≫ t.π K L p q m hpq) : f = g :=
  t.hom_ext_map_π (𝟭 D) h

end Components

/-- The action of `Q` on chain maps, by components. -/
@[reassoc]
theorem map_f_π {K K' : ChainComplex C₁ ℕ} {L L' : ChainComplex C₂ ℕ} (f : K ⟶ K') (g : L ⟶ L')
    (p q m : ℕ) (h : p + q = m) :
    (map₂ Q f g).f m ≫ t.π K' L' p q m h = t.π K L p q m h ≫ map₂ T (f.f p) (g.f q) := by
  refine t.hom_ext fun p' q' h' => ?_
  rw [t.ι_map_assoc]
  by_cases hp : p' = p
  · subst hp
    obtain rfl : q' = q := by omega
    simp
  · rw [t.ι_π_of_ne _ _ hp, t.ι_π_of_ne_assoc _ _ hp, comp_zero, zero_comp]

/-- The differential of `Q.obj (K, L)`, by components. -/
@[reassoc]
theorem d_π (K : ChainComplex C₁ ℕ) (L : ChainComplex C₂ ℕ) (p q m : ℕ) (h : p + q = m) :
    (Q.obj (K, L)).d (m + 1) m ≫ t.π K L p q m h =
      t.π K L (p + 1) q (m + 1) (by omega) ≫ map₂ T (K.d (p + 1) p) (𝟙 _) +
        (-1 : ℤ) ^ p • t.π K L p (q + 1) (m + 1) (by omega) ≫ map₂ T (𝟙 _) (L.d (q + 1) q) := by
  refine t.hom_ext fun p' q' h' => ?_
  rw [t.ι_d_assoc, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_zsmul]
  congr 1
  · by_cases hp : p' = p + 1
    · subst hp
      obtain rfl : q' = q := by omega
      rw [dite_eq_left (show p + 1 - 1 + q' = m from h), t.ι_π_assoc, Category.assoc]
      exact (congrArg (_ ≫ ·) (t.ι_π p q' h)).trans (Category.comp_id _)
    · rw [t.ι_π_of_ne_assoc _ _ hp, zero_comp]
      split_ifs with h₁
      · rw [Category.assoc, t.ι_π_of_ne _ _ (by omega), comp_zero]
      · exact zero_comp
  · by_cases hp : p' = p
    · subst hp
      obtain rfl : q' = q + 1 := by omega
      rw [dite_eq_left (show p' + (q + 1 - 1) = m from h), t.ι_π_assoc, Preadditive.zsmul_comp,
        Category.assoc]
      exact congrArg _ ((congrArg (_ ≫ ·) (t.ι_π p' q h)).trans (Category.comp_id _))
    · rw [t.ι_π_of_ne_assoc _ _ hp, zero_comp, smul_zero]
      split_ifs with h₁
      · rw [Preadditive.zsmul_comp, Category.assoc, t.ι_π_of_ne _ _ hp, comp_zero, smul_zero]
      · exact zero_comp

/-- A decomposition is transported along an isomorphism of functors. -/
def ofIso (e : Q ≅ Q') : BifunctorTotalData T Q' where
  ι K L p q m h := t.ι K L p q m h ≫ (e.hom.app (K, L)).f m
  isColimit K L m := (t.isColimit K L m).ofIsoColimit
    (Cofan.ext ((HomologicalComplex.eval _ _ m).mapIso (e.app (K, L))) fun _ => rfl)
  ι_d K L p q m h := by
    rw [Category.assoc, HomologicalComplex.Hom.comm, t.ι_d_assoc, Preadditive.add_comp]
    congr 1 <;> split_ifs <;> simp [Preadditive.zsmul_comp]
  ι_map {K K' L L'} f g p q m h := by
    have h := HomologicalComplex.congr_hom
      (e.hom.naturality (X := (K, L)) (Y := (K', L')) (f, g)) m
    simp only [HomologicalComplex.comp_f] at h
    rw [Category.assoc, ← h, t.ι_map_assoc]

/-- The inclusions of the transported decomposition. -/
theorem ofIso_ι (e : Q ≅ Q') (K : ChainComplex C₁ ℕ) (L : ChainComplex C₂ ℕ) (p q m : ℕ)
    (h : p + q = m) : (t.ofIso e).ι K L p q m h = t.ι K L p q m h ≫ (e.hom.app (K, L)).f m := by
  rfl

/-- A decomposition is transported along an isomorphism of functors of two variables. -/
def ofIsoLeft {T' : C₁ × C₂ ⥤ D} (e : T ≅ T') : BifunctorTotalData T' Q where
  ι K L p q m h := e.inv.app (K.X p, L.X q) ≫ t.ι K L p q m h
  isColimit K L m := Cofan.IsColimit.mk _
    (fun s => Cofan.IsColimit.desc (t.isColimit K L m) fun x => e.hom.app _ ≫ s.inj x)
    (fun s x => by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (Cofan.IsColimit.fac (t.isColimit K L m) _ x)).trans ?_)
      exact e.inv_hom_id_app_assoc _ _)
    (fun s f h => Cofan.IsColimit.hom_ext (t.isColimit K L m) _ _ fun x => by
      refine Eq.trans ?_ (Cofan.IsColimit.fac (t.isColimit K L m) _ x).symm
      rw [← h x]
      exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (e.hom_inv_id_app_assoc _ _)).symm)
  ι_d K L p q m h := by
    have he {x x' : C₁} {y y' : C₂} (f : x ⟶ x') (g : y ⟶ y') :
        map₂ T' f g ≫ e.inv.app (x', y') = e.inv.app (x, y) ≫ map₂ T f g :=
      e.inv.naturality (X := (x, y)) (Y := (x', y')) (f, g)
    rw [Category.assoc, t.ι_d, Preadditive.comp_add]
    congr 1 <;> split_ifs <;> simp [reassoc_of% he, Preadditive.comp_zsmul]
  ι_map {K K' L L'} f g p q m h := by
    have he : map₂ T' (f.f p) (g.f q) ≫ e.inv.app (K'.X p, L'.X q) =
        e.inv.app (K.X p, L.X q) ≫ map₂ T (f.f p) (g.f q) :=
      e.inv.naturality (X := (K.X p, L.X q)) (Y := (K'.X p, L'.X q)) (f.f p, g.f q)
    rw [Category.assoc, t.ι_map, reassoc_of% he]

/-- The inclusions of the transported decomposition. -/
theorem ofIsoLeft_ι {T' : C₁ × C₂ ⥤ D} (e : T ≅ T') (K : ChainComplex C₁ ℕ)
    (L : ChainComplex C₂ ℕ) (p q m : ℕ) (h : p + q = m) :
    (t.ofIsoLeft e).ι K L p q m h = e.inv.app (K.X p, L.X q) ≫ t.ι K L p q m h := by
  rfl

/-- Two functors with a decomposition are isomorphic. -/
noncomputable def iso (t' : BifunctorTotalData T Q') : Q ≅ Q' :=
  let e (X : ChainComplex C₁ ℕ × ChainComplex C₂ ℕ) (m) : (Q.obj X).X m ≅ (Q'.obj X).X m :=
    (t.isColimit X.1 X.2 m).coconePointUniqueUpToIso (t'.isColimit X.1 X.2 m)
  have he (K L p q m h) : t.ι K L p q m h ≫ (e (K, L) m).hom = t'.ι K L p q m h :=
    (t.isColimit K L m).comp_coconePointUniqueUpToIso_hom (t'.isColimit K L m) ⟨⟨(p, q), h⟩⟩
  NatIso.ofComponents (fun X => HomologicalComplex.Hom.isoOfComponents (e X) (by
      rintro _ m rfl
      refine t.hom_ext fun p q h => ?_
      rw [reassoc_of% (he _ _ p q _ h), t'.ι_d, t.ι_d_assoc, Preadditive.add_comp]
      congr 1 <;> split_ifs <;> simp [he, Preadditive.zsmul_comp]))
    (fun {X Y} f => by
      ext m
      refine t.hom_ext fun p q h => ?_
      simp only [HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents_hom_f]
      rw [reassoc_of% (he _ _ p q _ h)]
      refine Eq.trans ?_ (t'.ι_map f.1 f.2 p q m h).symm
      exact (t.ι_map_assoc f.1 f.2 p q m h _).trans (congrArg (_ ≫ ·) (he _ _ p q m h)))

/-- The isomorphism between two functors with a decomposition preserves the inclusions. -/
@[reassoc (attr := simp)]
theorem ι_iso_hom_app_f (t' : BifunctorTotalData T Q') (K : ChainComplex C₁ ℕ)
    (L : ChainComplex C₂ ℕ) (p q m : ℕ) (h : p + q = m) :
    t.ι K L p q m h ≫ ((t.iso t').hom.app (K, L)).f m = t'.ι K L p q m h :=
  (t.isColimit K L m).comp_coconePointUniqueUpToIso_hom (t'.isColimit K L m) ⟨⟨(p, q), h⟩⟩

end BifunctorTotalData

end HigherAlgebra
