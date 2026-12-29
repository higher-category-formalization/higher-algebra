module

public import HigherAlgebra.DGCategory.CoherentNerve
public import HigherAlgebra.DGCategory.Nerve.Basic
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.DGCategory.Nerve.CubeBoundary
import HigherAlgebra.DGCategory.Nerve.CubeLowDimensions
import HigherAlgebra.SimplicialAbelian.FibrantSimplicialCategory
import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# The comparison of the homotopy coherent nerve with the differential graded nerve

Let `D` be a differential graded category and `S` a simplicial model of `D` on the same objects. The
comparison map goes from the homotopy coherent nerve of the simplicial category to the differential
graded nerve of `D`. It sends a simplicial functor `F` to the family of signed sums over
permutations in `SimplicialModel.coherentFamily_apply`.

The main results are as follows.

* `SimplicialModel.eq_comparison_iff`: the comparison map is the only map with this formula.
* `SimplicialModel.comparison_bijective`: it is bijective on simplices of dimension at most two.
* `SimplicialModel.categoricalEquivalences_comparison`: it is a categorical equivalence.

For the last statement we show that the comparison map has the right lifting property for all
monomorphisms. It is enough to consider the boundaries of simplices. In dimension at most one this
is `CubeFamily.exists_toFamily_eq`. In higher dimensions we first fill the horn that omits the face
`1` in the homotopy coherent nerve, which is a quasicategory because the mapping spaces are Kan
complexes. Then `CubeFamily.exists_isFunctorial_of_faces` corrects this simplex. So the
proof does not use the mapping spaces of the two quasicategories.
-/

open CategoryTheory Finset Opposite SimplicialThickening SSet HomotopicalAlgebra
open HigherAlgebra.SimplicialCategory HigherAlgebra.DGNerve
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory.SimplicialModel

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C}
  [Category.{v} C] [SimplicialCategory C] (S : D.SimplicialModel)
  (M : D.NerveModel)

@[expose] public section

/-- The coherent family of a simplex of the homotopy coherent nerve. -/
noncomputable def coherentFamily {n : ℕ} (F : (SimplicialNerve C) _⦋n⦌) : D.CoherentFamily n :=
  ⟨(S.cubeFamily F).toFamily, (S.isFunctorial_cubeFamily F).isCoherent⟩

/-- The coherent families are compatible with the simplicial operators. -/
theorem coherentFamily_map {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (F : (SimplicialNerve C) _⦋n⦌) :
    (S.coherentFamily ((SimplicialNerve C).map α.op F)).1 =
      D.pullback α.toOrderHom (S.coherentFamily F).1 :=
  (S.isFunctorial_cubeFamily F).toFamily_eq_pullback α.toOrderHom
    fun _ _ _ _ hx => S.cubeFamily_functor_comp F α.toOrderHom hx

/-- The comparison map from the homotopy coherent nerve of a simplicial model of `D` to the
differential graded nerve of `D`. -/
noncomputable def comparison : SimplicialNerve C ⟶ M.toSSet where
  app Δ := ↾fun F => (M.equiv Δ.unop.len).symm (S.coherentFamily F)
  naturality Δ Δ' β := by
    refine ConcreteCategory.hom_ext _ _ fun F => (M.equiv _).injective (Subtype.ext ?_)
    refine (congrArg Subtype.val (Equiv.apply_symm_apply _ _)).trans ?_
    refine (S.coherentFamily_map β.unop F).trans (Eq.trans ?_ (M.equiv_map _ _ β.unop _).symm)
    exact congrArg (fun x : D.CoherentFamily _ => D.pullback _ x.1)
      (Equiv.apply_symm_apply _ _).symm

/-- The coherent family of the image of a simplex under the comparison map. -/
theorem equiv_comparison {n : ℕ} (F : (SimplicialNerve C) _⦋n⦌) :
    M.equiv n ((S.comparison M).app (op ⦋n⦌) F) = S.coherentFamily F :=
  Equiv.apply_symm_apply _ _

/-- The element of the coherent family of `F` for the subset `I`. It is a signed sum over the
permutations `σ` of `Fin m`. Let `e` be the decreasing list of the elements of `I` that are not
ends. The term for `σ` is the chain of the image under `F` of the simplex that starts at `{a, b}`
and adds the elements `e (σ 0), e (σ 1), …` one after the other. -/
theorem coherentFamily_apply {n m : ℕ} (F : (SimplicialNerve C) _⦋n⦌) {I : Finset (Fin (n + 1))}
    {a b : Fin (n + 1)} (h : HasEnds I a b (m : ℤ)) {e : Fin m → Fin (n + 1)}
    (he : Enumerates I a b e) :
    (S.coherentFamily F).1.2 I h = ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) •
      S.chain ((EnrichedFunctor.map F (vertex a) (vertex b)).app (op ⦋m⦌)
        (flagSimplex (fun l => e (σ l)) h.2.2.1.le fun l => he.between (σ l))) := by
  refine ((S.cubeFamily F).subsetSum_of_enumerates h.2.2.1 he).trans (sum_congr rfl fun σ _ => ?_)
  rw [← vertexSets_flagSimplex (fun l => e (σ l)) h.2.2.1.le fun l => he.between (σ l)]
  exact congrArg _ (S.cubeFamily_vertexSets F _)

/-- A map to the differential graded nerve is the comparison map if it gives the same families. -/
private theorem eq_comparison {Θ : SimplicialNerve C ⟶ M.toSSet}
    (h : ∀ (n : ℕ) (F : (SimplicialNerve C) _⦋n⦌),
      (M.equiv n (Θ.app (op ⦋n⦌) F)).1 = (S.cubeFamily F).toFamily) : Θ = S.comparison M := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun F => ?_)
  exact (M.equiv _).injective ((Subtype.ext (h _ F)).trans (S.equiv_comparison M F).symm)

/-- The comparison map is the only map that is given on simplices by the signed sums over
permutations of `coherentFamily_apply`. -/
theorem eq_comparison_iff {Θ : SimplicialNerve C ⟶ M.toSSet} :
    Θ = S.comparison M ↔ ∀ (n : ℕ) (F : (SimplicialNerve C) _⦋n⦌),
      ∃ f : ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)} {m : ℤ}, HasEnds I a b m →
          (D.Map (EnrichedFunctor.obj F (vertex a)) (EnrichedFunctor.obj F (vertex b))).X m,
        (M.equiv n (Θ.app (op ⦋n⦌) F)).1 = ⟨fun j => EnrichedFunctor.obj F (vertex j), f⟩ ∧
        ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℕ) (h : HasEnds I a b (m : ℤ))
          (e : Fin m → Fin (n + 1)) (he : Enumerates I a b e),
          f I h = ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) •
            S.chain ((EnrichedFunctor.map F (vertex a) (vertex b)).app (op ⦋m⦌)
              (flagSimplex (fun l => e (σ l)) h.2.2.1.le fun l => he.between (σ l))) := by
  constructor
  · rintro rfl n F
    exact ⟨(S.coherentFamily F).1.2, congrArg Subtype.val (S.equiv_comparison M F),
      fun I a b m h e he => S.coherentFamily_apply F h he⟩
  · refine fun h => S.eq_comparison M fun n F => ?_
    obtain ⟨f, h1, h2⟩ := h n F
    refine h1.trans (family_ext rfl fun I a b z hI => heq_of_eq ?_)
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hI.nonneg
    obtain ⟨e, he⟩ := hI.exists_enumerates
    exact (h2 I a b m hI e he).trans (S.coherentFamily_apply F hI he).symm

include S in
/-- The homotopy coherent nerve is a quasicategory. -/
theorem quasicategory_simplicialNerve : Quasicategory (SimplicialNerve C) :=
  have (X Y : C) : KanComplex (X ⟶[SSet.{v}] Y) :=
    SimplicialAbelian.kanComplex_of_iso_forget
      (S.iso X Y ≪≫
        (DoldKan.gammaIso (Homology.exists_isTruncation (D.Map X Y)).choose_spec.choose_spec).symm)
  SimplicialNerve.quasicategory C

/-- The comparison map is injective on simplices of dimension at most two. -/
theorem comparison_injective {n : ℕ} (hn : n ≤ 2) :
    Function.Injective ((S.comparison M).app (op ⦋n⦌)) := by
  intro F G h
  have h1 := congrArg (M.equiv n) h
  rw [equiv_comparison, equiv_comparison] at h1
  exact S.cubeFamily_ext (CubeFamily.IsFunctorial.sigma_eq_of_toFamily_eq hn
    (S.isFunctorial_cubeFamily F) (S.isFunctorial_cubeFamily G) (congrArg Subtype.val h1))

end

section Lifting

variable {l n : ℕ}

/-- The objects of a simplex and its family of chains. -/
private noncomputable def cubes (F : (SimplicialNerve C) _⦋n⦌) :
    Σ X : Fin (n + 1) → C, CubeFamily D X :=
  ⟨fun j => EnrichedFunctor.obj F (vertex j), S.cubeFamily F⟩

private theorem cubes_map (α : ⦋l⦌ ⟶ ⦋n⦌) (F : (SimplicialNerve C) _⦋n⦌) :
    S.cubes ((SimplicialNerve C).map α.op F) = CubeFamily.restrict α.toOrderHom (S.cubes F) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext a b m x
  by_cases hx : IsPathChain a b x
  · exact (S.cubeFamily_functor_comp F α.toOrderHom hx).trans (ite_eq_left hx).symm
  · exact ((S.isFunctorial_cubeFamily _).eq_zero hx).trans (ite_eq_right hx).symm

private theorem cubes_injective : Function.Injective (S.cubes (n := n)) :=
  fun _ _ h => S.cubeFamily_ext h

private theorem coherentFamily_eq {F : (SimplicialNerve C) _⦋n⦌} {z : Σ X, CubeFamily D X}
    (h : S.cubes F = z) : (S.coherentFamily F).1 = z.2.toFamily :=
  h ▸ rfl

/-- The lifting property for boundaries in terms of the faces. `G` is a simplex of the coherent
nerve with the correct faces for `j ≠ 1`, and `K` is the face that omits `1`. -/
private theorem exists_simplex {r : ℕ} (G : (SimplicialNerve C) _⦋r + 2⦌)
    (K : (SimplicialNerve C) _⦋r + 1⦌) (y : D.CoherentFamily (r + 2))
    (hK : ∀ j : Fin (r + 2), (SimplicialNerve C).map (SimplexCategory.δ j).op K =
      (SimplicialNerve C).map (SimplexCategory.δ j).op
        ((SimplicialNerve C).map (SimplexCategory.δ 1).op G))
    (hy : ∀ j ≠ 1, (S.coherentFamily ((SimplicialNerve C).map (SimplexCategory.δ j).op G)).1 =
      D.pullback (SimplexCategory.δ j).toOrderHom y.1)
    (hy' : (S.coherentFamily K).1 = D.pullback (SimplexCategory.δ 1).toOrderHom y.1) :
    ∃ F : (SimplicialNerve C) _⦋r + 2⦌, S.coherentFamily F = y ∧
      (SimplicialNerve C).map (SimplexCategory.δ 1).op F = K ∧
      ∀ j ≠ 1, (SimplicialNerve C).map (SimplexCategory.δ j).op F =
        (SimplicialNerve C).map (SimplexCategory.δ j).op G := by
  obtain ⟨c, hc, h1, h2, h3⟩ := CubeFamily.exists_isFunctorial_of_faces
    (S.isFunctorial_cubeFamily G) (z := S.cubes K) (S.isFunctorial_cubeFamily K)
    (fun j => by
      have h := congrArg S.cubes (hK j)
      rwa [cubes_map, cubes_map, cubes_map] at h)
    y.2 (fun j hj => (S.coherentFamily_map _ G).symm.trans (hy j hj)) hy'
  obtain ⟨F, hF⟩ : ∃ F : (SimplicialNerve C) _⦋r + 2⦌, S.cubes F = ⟨_, c⟩ :=
    S.exists_cubeFamily_eq hc
  refine ⟨F, Subtype.ext ((S.coherentFamily_eq hF).trans h1), S.cubes_injective ?_,
    fun j hj => S.cubes_injective ?_⟩
  · rw [cubes_map, hF, h2]
  · rw [cubes_map, cubes_map, hF]
    exact h3 j hj

/-- The simplex of the restriction of a map `g` to a face is the face of the simplex of `g`. -/
private theorem yonedaEquiv_δ_comp {X : SSet.{u}} (j : Fin (n + 2)) (g : Δ[n + 1] ⟶ X) :
    yonedaEquiv (stdSimplex.δ j ≫ g) = X.map (SimplexCategory.δ j).op (yonedaEquiv g) :=
  (yonedaEquiv_naturality (SimplexCategory.δ j) g).symm

private theorem exists_of_le_one (hn : n ≤ 1) (y : M.toSSet _⦋n⦌) :
    ∃ F : (SimplicialNerve C) _⦋n⦌, (S.comparison M).app (op ⦋n⦌) F = y := by
  obtain ⟨c, hc, h⟩ := CubeFamily.exists_toFamily_eq hn _ (M.equiv n y).2
  obtain ⟨F, hF⟩ : ∃ F : (SimplicialNerve C) _⦋n⦌, S.cubes F = ⟨_, c⟩ := S.exists_cubeFamily_eq hc
  refine ⟨F, (M.equiv n).injective ((S.equiv_comparison M F).trans (Subtype.ext ?_))⟩
  exact (S.coherentFamily_eq hF).trans h

/-- The comparison map has the right lifting property for the boundaries of simplices. -/
private theorem hasLiftingProperty_boundary (n : ℕ) :
    HasLiftingProperty (∂Δ[n].ι : (∂Δ[n] : SSet.{max w v}) ⟶ Δ[n]) (S.comparison M) := by
  refine ⟨fun {t y} sq => ?_⟩
  suffices h : ∃ F : (SimplicialNerve C) _⦋n⦌,
      (S.comparison M).app (op ⦋n⦌) F = yonedaEquiv y ∧ ∂Δ[n].ι ≫ yonedaEquiv.symm F = t by
    obtain ⟨F, h1, h2⟩ := h
    refine ⟨⟨yonedaEquiv.symm F, h2, yonedaEquiv.injective ?_⟩⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h1]
  rcases n with _ | n
  · obtain ⟨F, hF⟩ := S.exists_of_le_one M zero_le_one (yonedaEquiv y)
    exact ⟨F, hF, boundary.hom_ext₀⟩
  let K (j : Fin (n + 2)) : (SimplicialNerve C) _⦋n⦌ := yonedaEquiv (boundary.ι j ≫ t)
  have hK (j : Fin (n + 2)) : (S.comparison M).app (op ⦋n⦌) (K j) =
      M.toSSet.map (SimplexCategory.δ j).op (yonedaEquiv y) := by
    rw [← yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, ← sq.w, ← Category.assoc,
      SSet.yonedaEquiv_comp]
  -- a map from the boundary is determined by the faces
  have hfaces (F : (SimplicialNerve C) _⦋n + 1⦌)
      (hF : ∀ j, (SimplicialNerve C).map (SimplexCategory.δ j).op F = K j) :
      ∂Δ[n + 1].ι ≫ yonedaEquiv.symm F = t := by
    refine boundary.hom_ext fun j => yonedaEquiv.injective ?_
    rw [← Category.assoc, boundary.ι_ι, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hF]
  rcases n with _ | r
  · obtain ⟨F, hF⟩ := S.exists_of_le_one M le_rfl (yonedaEquiv y)
    refine ⟨F, hF, hfaces F fun j => S.comparison_injective M (Nat.zero_le _) ?_⟩
    rw [hK, ← hF]
    exact ConcreteCategory.congr_hom ((S.comparison M).naturality (SimplexCategory.δ j).op) F
  -- fill the horn that omits the face `1`
  have := S.quasicategory_simplicialNerve
  have hle : horn.{max w v} (r + 2) 1 ≤ SSet.boundary (r + 2) := by
    rw [horn_eq_iSup]
    exact iSup_le fun j => face_singleton_compl_le_boundary j.1
  obtain ⟨g, hg⟩ := Quasicategory.hornFilling (S := SimplicialNerve C) (n := r + 2) (i := 1)
    (Fin.lt_def.2 (by simp)) (Fin.lt_def.2 (by simp)) (Subcomplex.homOfLE hle ≫ t)
  let G : (SimplicialNerve C) _⦋r + 2⦌ := yonedaEquiv g
  have hG (j) (hj : j ≠ 1) : (SimplicialNerve C).map (SimplexCategory.δ j).op G = K j := by
    rw [← yonedaEquiv_δ_comp, ← horn.ι_ι 1 j hj, Category.assoc, ← hg]
    rfl
  -- the faces are compatible
  have hcomp (j' : Fin (r + 2)) : (SimplicialNerve C).map (SimplexCategory.δ j').op (K 1) =
      (SimplicialNerve C).map (SimplexCategory.δ j').op
        ((SimplicialNerve C).map (SimplexCategory.δ 1).op G) := by
    obtain ⟨i, l, hi, hil⟩ : ∃ (i : Fin (r + 3)) (l : Fin (r + 2)), i ≠ 1 ∧
        SimplexCategory.δ j' ≫ SimplexCategory.δ (1 : Fin (r + 3)) =
          SimplexCategory.δ l ≫ SimplexCategory.δ i := by
      refine ⟨(1 : Fin (r + 3)).succAbove j', j'.predAbove 1, Fin.succAbove_ne _ _, ?_⟩
      ext x : 3
      exact (Fin.succAbove_succAbove_succAbove_predAbove 1 j' x).symm
    have h1 : stdSimplex.δ j' ≫ boundary.ι (1 : Fin (r + 3)) =
        stdSimplex.δ l ≫ (boundary.ι i : Δ[r + 1] ⟶ (∂Δ[r + 2] : SSet.{max w v})) := by
      rw [← cancel_mono (∂Δ[r + 2].ι), Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← Functor.map_comp, ← Functor.map_comp, hil]
    rw [← yonedaEquiv_δ_comp, ← Category.assoc, h1, Category.assoc, yonedaEquiv_δ_comp]
    refine (congrArg _ (hG i hi).symm).trans ?_
    have h2 := congrArg (fun α : ⦋r⦌ ⟶ ⦋r + 2⦌ => (SimplicialNerve C).map α.op G) hil
    simp only [op_comp, Functor.map_comp] at h2
    exact h2.symm
  have hy (j : Fin (r + 3)) : (S.coherentFamily (K j)).1 =
      D.pullback (SimplexCategory.δ j).toOrderHom (M.equiv _ (yonedaEquiv y)).1 := by
    rw [← S.equiv_comparison M, hK, M.equiv_map]
  obtain ⟨F, h1, h2, h3⟩ := S.exists_simplex G (K 1) (M.equiv _ (yonedaEquiv y)) hcomp
    (fun j hj => by rw [hG j hj, hy]) (hy 1)
  refine ⟨F, (M.equiv _).injective ((S.equiv_comparison M F).trans h1), hfaces F fun j => ?_⟩
  by_cases hj : j = 1
  · rw [hj, h2]
  · rw [h3 j hj, hG j hj]

end Lifting

public section

/-- The comparison map has the right lifting property for all monomorphisms. -/
theorem rlp_monomorphisms_comparison :
    (MorphismProperty.monomorphisms SSet.{max w v}).rlp (S.comparison M) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact S.hasLiftingProperty_boundary M n

/-- The comparison map from the homotopy coherent nerve to the differential graded nerve is a
categorical equivalence. -/
theorem categoricalEquivalences_comparison : categoricalEquivalences (S.comparison M) :=
  categoricalEquivalence_of_rlp_monomorphisms (S.rlp_monomorphisms_comparison M)

/-- The comparison map is surjective on simplices. -/
theorem comparison_surjective (n : ℕ) :
    Function.Surjective ((S.comparison M).app (op ⦋n⦌)) := by
  intro y
  have := S.rlp_monomorphisms_comparison M (⊥ : (Δ[n] : SSet.{max w v}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : (Δ[n] : SSet.{max w v}).Subcomplex).ι
    (S.comparison M) (yonedaEquiv.symm y) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨yonedaEquiv sq.lift, ?_⟩
  rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- The comparison map is bijective on simplices of dimension at most two. -/
theorem comparison_bijective {n : ℕ} (hn : n ≤ 2) :
    Function.Bijective ((S.comparison M).app (op ⦋n⦌)) :=
  ⟨S.comparison_injective M hn, S.comparison_surjective M n⟩

end

end HigherAlgebra.DGCategory.SimplicialModel
