module

public import HigherAlgebra.DoldKan.Normalization
public import HigherAlgebra.Homology.BifunctorTotal
public import HigherToposTheory.Chapter4.ChainComplexMappingComposition
import HigherAlgebra.DoldKan.AlexanderWhitney.Normalized

/-!
# The Alexander–Whitney map of a biadditive functor

Let `T` be a biadditive functor from `C₁ × C₂` to `D`, and let `Q` be its extension to nonnegatively
graded chain complexes, given by a decomposition `t : BifunctorTotalData T Q`. For simplicial
objects `X` of `C₁` and `Y` of `C₂` the Alexander–Whitney map goes from the alternating face map
complex of `T.obj (X, Y)` to `Q.obj (K[X], K[Y])`. In degree `m` its component for `p + q = m` is
the value of `T` on the restriction of `X` to the first `p + 1` vertices of `⦋m⦌` and the
restriction of `Y` to the last `q + 1` vertices.

It is a chain map because the faces of the two segments add up to the faces of `⦋m⦌`. This is the
combinatorial identity `boundary_cut_sum`. The map is natural in `X` and `Y`.

The map also passes to normalizations of the simplicial objects. A degeneracy of `⦋m⦌` is
degenerate on one of the two segments, by `cut_repeated`. So the composite of the Alexander–Whitney
map with the projections to the normalizations is zero on degenerate simplices.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open CategoryTheory.SimplicialObject HigherAlgebra.DoldKan
open HigherToposTheory.ChainComplexMappingComposition
open scoped Simplicial DoldKan

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace HigherAlgebra.BifunctorTotalData

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  [Preadditive C₂] {D : Type u₃} [Category.{v₃} D] [Preadditive D] {T : C₁ × C₂ ⥤ D}

section Faces

variable (X : SimplicialObject C₁) (Y : SimplicialObject C₂)

/-- The value of `T` on the restrictions of `X` and `Y` to the first `p + 1` and to the last `q + 1`
vertices of `⦋m⦌`. -/
abbrev mapSegments (T : C₁ × C₂ ⥤ D) (p q m : ℕ) (h : p + q = m) :
    K[Functor.prod' X Y ⋙ T].X m ⟶ T.obj (K[X].X p, K[Y].X q) :=
  map₂ T (X.map (seg 0 p (by omega)).op) (Y.map (seg p q h.le).op)

/-- The faces of the first segment and of the last segment add up to the faces of the simplex. -/
private lemma d_comp_mapSegments (hT : IsBiadditive T) (p q m : ℕ) (h : p + q = m) :
    K[Functor.prod' X Y ⋙ T].d (m + 1) m ≫ mapSegments X Y T p q m h =
      mapSegments X Y T (p + 1) q (m + 1) (by omega) ≫ map₂ T (K[X].d (p + 1) p) (𝟙 _) +
        (-1 : ℤ) ^ p • mapSegments X Y T p (q + 1) (m + 1) (by omega) ≫
          map₂ T (𝟙 _) (K[Y].d (q + 1) q) := by
  obtain rfl : q = m - p := by omega
  -- The value of `T` on pairs of simplicial operators, or zero if the degrees do not fit.
  let w : Pairing (m + 1) (T.obj (X _⦋m + 1⦌, Y _⦋m + 1⦌) ⟶ T.obj (X _⦋p⦌, Y _⦋m - p⦌)) :=
    fun {a b} φ ψ => if h : a = p ∧ b = m - p then
      map₂ T (X.map φ.op) (Y.map ψ.op) ≫ eqToHom (by rw [h.1, h.2]) else 0
  have hw (φ : ⦋p⦌ ⟶ ⦋m + 1⦌) (ψ : ⦋m - p⦌ ⟶ ⦋m + 1⦌) :
      w φ ψ = map₂ T (X.map φ.op) (Y.map ψ.op) :=
    (dite_eq_left ⟨rfl, rfl⟩).trans (Category.comp_id _)
  have key := boundary_cut_sum (𝟙 ⦋m + 1⦌) w ⟨p, by omega⟩
  simp only [firstTerm, secondTerm, faceTerm, front, back, Category.comp_id, hw] at key
  refine Eq.trans ?_ (key.symm.trans (congrArg₂ (· + ·) ?_ ?_))
  · rw [AlternatingFaceMapComplex.obj_d_eq, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => (Preadditive.zsmul_comp _ _ _).trans (congrArg _ ?_)
    refine (map₂_comp T _ _ _ _).trans ?_
    exact congrArg₂ (map₂ T) (X.map_comp _ _).symm (Y.map_comp _ _).symm
  · rw [map₂_comp, Category.comp_id, AlternatingFaceMapComplex.obj_d_eq, Preadditive.comp_sum]
    simp only [Preadditive.comp_zsmul, hT.map_sum_zsmul_left]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (fun f => _ • map₂ T f _) (X.map_comp _ _)
  · rw [map₂_comp, Category.comp_id, AlternatingFaceMapComplex.obj_d_eq, Preadditive.comp_sum]
    simp only [Preadditive.comp_zsmul, hT.map_sum_zsmul_right, Finset.smul_sum, smul_smul,
      ← pow_add]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (fun f => _ • map₂ T _ f) (Y.map_comp _ _)

end Faces

variable {Q : ChainComplex C₁ ℕ × ChainComplex C₂ ℕ ⥤ ChainComplex D ℕ}
  (t : BifunctorTotalData T Q) (hT : IsBiadditive T)

section Unnormalized

variable (X : SimplicialObject C₁) (Y : SimplicialObject C₂)

/-- The Alexander–Whitney map of a biadditive functor. -/
noncomputable def alexanderWhitney : K[Functor.prod' X Y ⋙ T] ⟶ Q.obj (K[X], K[Y]) where
  f m := t.lift (mapSegments X Y T · · m)
  comm' := by
    rintro _ m rfl
    refine t.hom_ext_π fun p q h => ?_
    rw [Category.assoc, Category.assoc, t.d_π, t.lift_π, Preadditive.comp_add,
      Preadditive.comp_zsmul, t.lift_π_assoc, t.lift_π_assoc]
    exact (d_comp_mapSegments X Y hT p q m h).symm

/-- The components of the Alexander–Whitney map. -/
@[reassoc (attr := simp)]
theorem alexanderWhitney_f_π (p q m : ℕ) (h : p + q = m) :
    (t.alexanderWhitney hT X Y).f m ≫ t.π K[X] K[Y] p q m h = mapSegments X Y T p q m h :=
  t.lift_π _ p q h

/-- The Alexander–Whitney map in degree `m` is the sum of its components over all pairs of degrees
with sum `m`. -/
theorem alexanderWhitney_f (m : ℕ) :
    (t.alexanderWhitney hT X Y).f m = ∑ x ∈ (Finset.antidiagonal m).attach,
      mapSegments X Y T x.1.1 x.1.2 m (Finset.mem_antidiagonal.1 x.2) ≫
        t.ι K[X] K[Y] x.1.1 x.1.2 m (Finset.mem_antidiagonal.1 x.2) :=
  t.lift_eq_sum _

/-- The Alexander–Whitney map is natural in both simplicial objects. -/
@[reassoc]
theorem alexanderWhitney_naturality {X X' : SimplicialObject C₁} {Y Y' : SimplicialObject C₂}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    AlternatingFaceMapComplex.map (Functor.whiskerRight (NatTrans.prod' f g) T) ≫
        t.alexanderWhitney hT X' Y' =
      t.alexanderWhitney hT X Y ≫
        map₂ Q (AlternatingFaceMapComplex.map f) (AlternatingFaceMapComplex.map g) := by
  ext m
  refine t.hom_ext_π fun p q h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
    alexanderWhitney_f_π, t.map_f_π, alexanderWhitney_f_π_assoc]
  refine (map₂_comp T _ _ _ _).trans (Eq.trans ?_ (map₂_comp T _ _ _ _).symm)
  exact congrArg₂ (map₂ T) (f.naturality _).symm (g.naturality _).symm

end Unnormalized

section Normalized

variable {X : SimplicialObject C₁} {Y : SimplicialObject C₂} {K : ChainComplex C₁ ℕ}
  {L : ChainComplex C₂ ℕ} {M : ChainComplex D ℕ} (sX : Normalization X K) (sY : Normalization Y L)
  (s : Normalization (Functor.prod' X Y ⋙ T) M)

/-- The normalized Alexander–Whitney map of a biadditive functor. -/
noncomputable def normalizedAlexanderWhitney : M ⟶ Q.obj (K, L) :=
  s.i ≫ t.alexanderWhitney hT X Y ≫ map₂ Q sX.r sY.r

/-- The normalized Alexander–Whitney map is compatible with the projections from the alternating
face map complexes to the normalized complexes. -/
@[reassoc]
theorem r_comp_normalizedAlexanderWhitney :
    s.r ≫ t.normalizedAlexanderWhitney hT sX sY s =
      t.alexanderWhitney hT X Y ≫ map₂ Q sX.r sY.r := by
  rw [normalizedAlexanderWhitney, s.r_i_assoc]
  ext m
  cases m with
  | zero => exact Category.id_comp _
  | succ m =>
    refine (PInfty_f_comp_eq_self_iff _).2 fun k => t.hom_ext_π fun p q h => ?_
    rw [HomologicalComplex.comp_f, Category.assoc, Category.assoc, t.map_f_π,
      alexanderWhitney_f_π_assoc, zero_comp]
    refine (congrArg (_ ≫ ·) (map₂_comp T _ _ _ _)).trans ((map₂_comp T _ _ _ _).trans ?_)
    obtain rfl : q = m + 1 - p := by omega
    -- The vertices `k` and `k + 1` have the same image and lie in the same segment.
    rcases cut_repeated (SimplexCategory.σ k) k (by simp [SimplexCategory.σ]) ⟨p, by omega⟩ with
      hk | hk
    · have hX : X.σ k ≫ X.map (seg 0 p (by omega)).op ≫ sX.r.f p = 0 := by
        rw [← Category.assoc]
        exact (congrArg (· ≫ _) (X.map_comp _ _).symm).trans
          (sX.map_comp_r_f_eq_zero _ fun h => hk (SimplexCategory.mono_iff_injective.1 h))
      exact (congrArg (map₂ T · _) hX).trans (hT.map_zero_left _)
    · have hY : Y.σ k ≫ Y.map (seg p (m + 1 - p) (by omega)).op ≫ sY.r.f (m + 1 - p) = 0 := by
        rw [← Category.assoc]
        exact (congrArg (· ≫ _) (Y.map_comp _ _).symm).trans
          (sY.map_comp_r_f_eq_zero _ fun h => hk (SimplexCategory.mono_iff_injective.1 h))
      exact (congrArg (map₂ T _) hY).trans (hT.map_zero_right _)

end Normalized

end HigherAlgebra.BifunctorTotalData
