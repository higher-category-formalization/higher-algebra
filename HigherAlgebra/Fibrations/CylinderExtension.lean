module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import HigherToposTheory.Chapter2.SimplicialFactorizations
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

/-!
# Extending maps on a cylinder with a condition at the vertices

Let `A` be a subcomplex of `B` and `K₀` a subcomplex of `K`. We extend a map from
`A × K ∪ B × K₀` to `B × K` over a given map `B × K ⟶ S`, so that a given condition holds for the
maps `{v} × K ⟶ X` at all vertices `v` of `B`. It suffices to solve this problem at each vertex and
on each simplex of positive dimension that does not lie in `A`. In the proof, the simplices of `B`
with a solution over them form a simplicial set. Its projection to `B` is a trivial Kan fibration,
and a section of the projection is a solution.
-/

open CategoryTheory MonoidalCategory Limits Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

public section

universe u

namespace HigherAlgebra.Fibrations

variable {B K X S : SSet.{u}}

/-- The simplicial set whose `n`-simplices are the maps `Δ[n] ⊗ K ⟶ X`. -/
private abbrev maps (K X : SSet.{u}) : SSet.{u} :=
  stdSimplex.op ⋙ (tensorRight K).op ⋙ yoneda.obj X

/-- The evaluation map. -/
private def ev (K X : SSet.{u}) : maps K X ⊗ K ⟶ X where
  app n := ↾fun x : (stdSimplex.obj n.unop ⊗ K ⟶ X) × K.obj n ↦ x.1.app n
    (stdSimplex.objEquiv.symm (𝟙 n.unop), x.2)
  naturality n m f := by
    ext ⟨H, k⟩
    let H' : stdSimplex.obj n.unop ⊗ K ⟶ X := H
    refine Eq.trans ?_ (NatTrans.naturality_apply H' f _)
    change H'.app m _ = H'.app m _
    congr 1

private theorem symm_ev {n : SimplexCategory} (H : stdSimplex.obj n ⊗ K ⟶ X) :
    (yonedaEquiv.symm (show (maps K X).obj (op n) from H)) ▷ K ≫ ev K X = H := by
  ext m ⟨θ, k⟩
  change H.app m (stdSimplex.objEquiv.symm (𝟙 m.unop ≫ stdSimplex.objEquiv θ), k) = H.app m (θ, k)
  rw [Category.id_comp, Equiv.symm_apply_apply]

section

variable (A : B.Subcomplex) (K₀ : K.Subcomplex) (p : X ⟶ S) (b : B ⊗ K ⟶ S)
  (g : (A.unionProd K₀ : SSet.{u}) ⟶ X) (V : B _⦋0⦌ → (K ⟶ X) → Prop)

/-- The map `H` solves the extension problem after base change along `s`. -/
private structure IsSolution {T : SSet.{u}} (s : T ⟶ B) (H : T ⊗ K ⟶ X) : Prop where
  comp_eq : H ≫ p = s ▷ K ≫ b
  app_eq {n : SimplexCategoryᵒᵖ} (x : T.obj n) (k : K.obj n)
    (h : ((s.app n x, k) : (B ⊗ K).obj n) ∈ (A.unionProd K₀).obj n) :
    H.app n (x, k) = g.app n ⟨_, h⟩
  vertex (v : T _⦋0⦌) : V (s.app _ v) (lift (SSet.const v) (𝟙 K) ≫ H)

variable {A K₀ p b g V}

private theorem IsSolution.comp {T T' : SSet.{u}} {s : T ⟶ B} {H : T ⊗ K ⟶ X}
    (h : IsSolution A K₀ p b g V s H) (f : T' ⟶ T) :
    IsSolution A K₀ p b g V (f ≫ s) (f ▷ K ≫ H) where
  comp_eq := by rw [Category.assoc, h.comp_eq, comp_whiskerRight, Category.assoc]
  app_eq x k hx := h.app_eq (f.app _ x) k hx
  vertex v := by
    rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
    exact h.vertex (f.app _ v)

variable (A K₀ p b g V) in
/-- The simplices of `B` with a solution of the extension problem over them. -/
private def solutions : (B ⊗ maps K X).Subcomplex where
  obj n := {x | IsSolution A K₀ p b g V (yonedaEquiv.symm x.1 : stdSimplex.obj n.unop ⟶ B) x.2}
  map {n m} f := by
    rintro ⟨σ, H⟩ h
    have := IsSolution.comp h (stdSimplex.map f.unop)
    rw [yonedaEquiv_symm_naturality_left] at this
    exact this

/-- The map `T ⊗ K ⟶ X` of a family of solutions over `T`. -/
private abbrev total {T : SSet.{u}} (t : T ⟶ (solutions A K₀ p b g V : SSet.{u})) :
    T ⊗ K ⟶ X :=
  (t ≫ (solutions A K₀ p b g V).ι ≫ snd _ _) ▷ K ≫ ev K X

/-- The projection from the solutions to `B`. -/
private abbrev proj : (solutions A K₀ p b g V : SSet.{u}) ⟶ B :=
  (solutions A K₀ p b g V).ι ≫ fst _ _

private theorem whiskerRight_total {T : SSet.{u}} (t : T ⟶ (solutions A K₀ p b g V : SSet.{u}))
    {n : SimplexCategory} (x : T.obj (op n)) :
    (yonedaEquiv.symm x : stdSimplex.obj n ⟶ T) ▷ K ≫ total t = (t.app _ x).val.2 := by
  rw [← comp_whiskerRight_assoc, yonedaEquiv_symm_comp]
  exact symm_ev _

/-- A property that holds after restriction to all simplices. -/
private theorem isSolution_of_simplices {T : SSet.{u}} {s : T ⟶ B} {H : T ⊗ K ⟶ X}
    (h : ∀ (n : SimplexCategory) (x : stdSimplex.obj n ⟶ T),
      IsSolution A K₀ p b g V (x ≫ s) (x ▷ K ≫ H)) : IsSolution A K₀ p b g V s H where
  comp_eq := by
    ext ⟨n⟩ ⟨x, k⟩
    have := congr($((h n (yonedaEquiv.symm x)).comp_eq).app _ (yonedaEquiv (𝟙 _), k))
    change p.app _ (H.app _ (T.map (𝟙 _) x, k)) = b.app _ (s.app _ (T.map (𝟙 _) x), k) at this
    rw [T.map_id] at this
    exact this
  app_eq {n} x k hx := by
    obtain ⟨n⟩ := n
    have e : T.map (𝟙 _) x = x := by rw [T.map_id]; rfl
    have := (h n (yonedaEquiv.symm x)).app_eq (yonedaEquiv (𝟙 _)) k (by
      change (s.app _ (T.map (𝟙 _) x), k) ∈ _
      rwa [e])
    change H.app _ (T.map (𝟙 _) x, k) = g.app _ ⟨(s.app _ (T.map (𝟙 _) x), k), _⟩ at this
    simp only [e] at this
    exact this
  vertex v := by
    have e : T.map (𝟙 _) v = v := by rw [T.map_id]; rfl
    have := (h _ (yonedaEquiv.symm v)).vertex (yonedaEquiv (𝟙 _))
    rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp] at this
    change V (s.app _ (T.map (𝟙 _) v)) (lift (SSet.const (T.map (𝟙 _) v)) _ ≫ _) at this
    rwa [e] at this

private theorem isSolution_total {T : SSet.{u}} (t : T ⟶ (solutions A K₀ p b g V : SSet.{u})) :
    IsSolution A K₀ p b g V (t ≫ proj) (total t) := by
  refine isSolution_of_simplices fun n x ↦ ?_
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective x
  rw [whiskerRight_total, yonedaEquiv_symm_comp]
  exact (t.app _ x).property

private theorem isSolution_ι (hg : g ≫ p = (A.unionProd K₀).ι ≫ b)
    (hA : ∀ v ∈ A.obj (op ⦋0⦌), ∀ e : K ⟶ (A.unionProd K₀ : SSet.{u}),
      e ≫ (A.unionProd K₀).ι = lift (SSet.const v) (𝟙 K) → V v (e ≫ g)) :
    IsSolution A K₀ p b g V A.ι (Subcomplex.unionProd.ι₂ A K₀ ≫ g) where
  comp_eq := by rw [Category.assoc, hg, Subcomplex.unionProd.ι₂_ι_assoc]
  app_eq x k h := rfl
  vertex v := by
    rw [← Category.assoc]
    refine hA _ v.2 _ ?_
    rw [Category.assoc, Subcomplex.unionProd.ι₂_ι, CartesianMonoidalCategory.lift_whiskerRight,
      SSet.const_comp]
    rfl

private theorem IsSolution.ext_of_mem {T : SSet.{u}} {s : T ⟶ B} {H H' : T ⊗ K ⟶ X}
    (h : IsSolution A K₀ p b g V s H) (h' : IsSolution A K₀ p b g V s H')
    (hs : ∀ (n) (x : T.obj n), s.app n x ∈ A.obj n) : H = H' := by
  ext n ⟨x, k⟩
  have hx : ((s.app n x, k) : (B ⊗ K).obj n) ∈ (A.unionProd K₀).obj n :=
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (hs n x))
  exact (h.app_eq x k hx).trans (h'.app_eq x k hx).symm

/-- It suffices to extend solutions from the boundary of a simplex to the simplex. -/
private theorem exists_isSolution
    (h : ∀ (n : ℕ) (σ : Δ[n] ⟶ B) (t : (∂Δ[n] : SSet.{u}) ⊗ K ⟶ X),
      IsSolution A K₀ p b g V ((boundary n).ι ≫ σ) t →
      ∃ H, IsSolution A K₀ p b g V σ H ∧ (boundary n).ι ▷ K ≫ H = t) :
    ∃ H, IsSolution A K₀ p b g V (𝟙 B) H := by
  have hp : HigherToposTheory.trivialKanFibrations
      (proj : (solutions A K₀ p b g V : SSet.{u}) ⟶ B) := by
    rw [HigherToposTheory.trivialKanFibrations_iff]
    intro n
    refine ⟨fun {u σ} sq ↦ ?_⟩
    have hu := isSolution_total u
    rw [sq.w] at hu
    obtain ⟨H, hH, hu'⟩ := h n σ _ hu
    let e : (solutions A K₀ p b g V : SSet.{u}) _⦋n⦌ := ⟨(yonedaEquiv σ, H), by
      change IsSolution _ _ _ _ _ _ _ _
      rwa [Equiv.symm_apply_apply]⟩
    refine ⟨⟨⟨yonedaEquiv.symm e, ?_, ?_⟩⟩⟩
    · rw [← cancel_mono (solutions A K₀ p b g V).ι]
      apply CartesianMonoidalCategory.hom_ext
      · refine Eq.trans ?_ sq.w.symm
        rw [Category.assoc, Category.assoc, yonedaEquiv_symm_comp]
        exact congrArg _ (Equiv.symm_apply_apply _ σ)
      · ext ⟨m⟩ x
        have := whiskerRight_total u x
        rw [← hu', ← comp_whiskerRight_assoc] at this
        refine Eq.trans ?_ this
        change _ ▷ K ≫ H = _
        rfl
    · rw [yonedaEquiv_symm_comp]
      exact Equiv.symm_apply_apply _ σ
  have := (show (MorphismProperty.monomorphisms SSet.{u}).rlp _ by
    rw [SSet.rlp_monomorphisms]; exact hp) (initial.to B) (inferInstanceAs (Mono (initial.to B)))
  have sq : CommSq (initial.to _) (initial.to B)
    (proj : (solutions A K₀ p b g V : SSet.{u}) ⟶ B) (𝟙 B) := ⟨initial.hom_ext _ _⟩
  exact ⟨total sq.lift, by simpa only [sq.fac_right] using isSolution_total sq.lift⟩

/-- A face of a simplex outside `A` that lies in `A` belongs to the boundary. -/
private theorem mem_boundary_of_notMem {n : ℕ} {σ : Δ[n] ⟶ B}
    (hσ : SSet.yonedaEquiv σ ∉ A.obj (op ⦋n⦌)) {m : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj m)
    (hx : σ.app m x ∈ A.obj m) : x ∈ (boundary n).obj m := by
  by_contra h
  have h' : Function.Surjective (stdSimplex.asOrderHom x) := not_not.1 h
  have : Epi (stdSimplex.objEquiv x) := SimplexCategory.epi_iff_surjective.2 h'
  have := isSplitEpi_of_epi (stdSimplex.objEquiv x)
  apply hσ
  have h₂ := A.map (section_ (stdSimplex.objEquiv x)).op hx
  have h₃ : (Δ[n] : SSet.{u}).map (section_ (stdSimplex.objEquiv x)).op x =
      SSet.yonedaEquiv (𝟙 _) := by
    apply stdSimplex.objEquiv.injective
    exact IsSplitEpi.id (stdSimplex.objEquiv x)
  have h₄ : B.map (section_ (stdSimplex.objEquiv x)).op (σ.app m x) = SSet.yonedaEquiv σ := by
    rw [← NatTrans.naturality_apply, h₃]
    rfl
  rw [← h₄]
  exact h₂

variable (V) in
/-- A map `g` on `A × K ∪ B × K₀` over `b : B ⊗ K ⟶ S` extends to a map on `B × K` over `b` that
satisfies the condition `V` at each vertex of `B`, if `g` satisfies `V` at the vertices of `A`,
there is a solution at each vertex outside `A`, and there is an extension from
`∂Δ[n + 1] × K ∪ Δ[n + 1] × K₀` to `Δ[n + 1] × K` for each simplex outside `A`. -/
theorem exists_cylinder_extension (hg : g ≫ p = (A.unionProd K₀).ι ≫ b)
    (hA : ∀ v ∈ A.obj (op ⦋0⦌), ∀ e : K ⟶ (A.unionProd K₀ : SSet.{u}),
      e ≫ (A.unionProd K₀).ι = lift (SSet.const v) (𝟙 K) → V v (e ≫ g))
    (h₀ : ∀ v ∉ A.obj (op ⦋0⦌), ∃ e : K ⟶ X, e ≫ p = lift (SSet.const v) (𝟙 K) ≫ b ∧
      (∀ j : (K₀ : SSet.{u}) ⟶ (A.unionProd K₀ : SSet.{u}),
        j ≫ (A.unionProd K₀).ι = lift (SSet.const v) K₀.ι → K₀.ι ≫ e = j ≫ g) ∧ V v e)
    (h₁ : ∀ (n : ℕ) (σ : Δ[n + 1] ⟶ B), yonedaEquiv σ ∉ A.obj (op ⦋n + 1⦌) →
      ∀ t : ((boundary (n + 1)).unionProd K₀ : SSet.{u}) ⟶ X,
        t ≫ p = ((boundary (n + 1)).unionProd K₀).ι ≫ σ ▷ K ≫ b →
        (∀ (v : (Δ[n + 1] : SSet.{u}) _⦋0⦌) (e : K ⟶ ((boundary (n + 1)).unionProd K₀ : SSet.{u})),
          e ≫ ((boundary (n + 1)).unionProd K₀).ι = lift (SSet.const v) (𝟙 K) →
            V (σ.app _ v) (e ≫ t)) →
        ∃ H : Δ[n + 1] ⊗ K ⟶ X, ((boundary (n + 1)).unionProd K₀).ι ≫ H = t ∧
          H ≫ p = σ ▷ K ≫ b) :
    ∃ H : B ⊗ K ⟶ X, (A.unionProd K₀).ι ≫ H = g ∧ H ≫ p = b ∧
      ∀ v : B _⦋0⦌, V v (lift (SSet.const v) (𝟙 K) ≫ H) := by
  obtain ⟨H, hH⟩ : ∃ H, IsSolution A K₀ p b g V (𝟙 B) H := by
    refine exists_isSolution fun n σ t ht ↦ ?_
    by_cases hσ : yonedaEquiv σ ∈ A.obj (op ⦋n⦌)
    · have hσ' : (∀ (m) (x : (Δ[n] : SSet.{u}).obj m), σ.app m x ∈ A.obj m) := by
        intro m x
        have := A.map (stdSimplex.objEquiv x).op hσ
        rw [← SSet.yonedaEquiv.symm_apply_apply σ]
        exact this
      have h := (isSolution_ι hg hA).comp
        (Subcomplex.lift σ (by rintro m _ ⟨x, rfl⟩; exact hσ' m x))
      refine ⟨_, h, ?_⟩
      exact (h.comp (boundary n).ι).ext_of_mem ht fun m x ↦ hσ' m _
    · obtain _ | n := n
      · let v := yonedaEquiv σ
        have hσv {m} (x : (Δ[0] : SSet.{u}).obj m) :
            σ.app m x = (SSet.const v : Δ[0] ⟶ B).app m x := by
          rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
        obtain ⟨e, he, heg, hv⟩ := h₀ v hσ
        refine ⟨snd _ _ ≫ e, ⟨?_, ?_, ?_⟩, ?_⟩
        · rw [Category.assoc, he]
          ext m ⟨x, k⟩
          exact congrArg (fun y ↦ b.app m (y, k)) (hσv x).symm
        · intro m x k hx
          rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with hk | hx'
          · let j : (K₀ : SSet.{u}) ⟶ (A.unionProd K₀ : SSet.{u}) :=
              lift (SSet.const v) (𝟙 _) ≫ Subcomplex.unionProd.ι₁ A K₀
            have := congr($(heg j (by
              rw [Category.assoc, Subcomplex.unionProd.ι₁_ι,
                CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp])).app m ⟨k, hk⟩)
            refine this.trans (congrArg (g.app m) (Subtype.ext (Prod.ext ?_ rfl)))
            exact (hσv x).symm
          · have := mem_boundary_of_notMem hσ x hx'
            rw [boundary_zero] at this
            exact this.elim
        · intro w
          rw [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
          have hw : σ.app _ w = v := by
            rw [hσv, ← stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1)
              (stdSimplex.obj₀Equiv (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))))
              (stdSimplex.obj₀Equiv w))]
            exact (yonedaEquiv_const v)
          rwa [hw]
        · ext m ⟨⟨x, hx⟩, k⟩
          rw [boundary_zero] at hx
          exact hx.elim
      · have P := Subcomplex.unionProd.isPushout (boundary (n + 1)) K₀
        let g' : (Δ[n + 1] : SSet.{u}) ⊗ (K₀ : SSet.{u}) ⟶ X :=
          σ ▷ _ ≫ Subcomplex.unionProd.ι₁ A K₀ ≫ g
        have hg' : (boundary (n + 1)).ι ▷ (K₀ : SSet.{u}) ≫ g' = _ ◁ K₀.ι ≫ t := by
          ext m ⟨x, k⟩
          exact (ht.app_eq x k.1 ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl k.2))).symm
        let t' := P.desc g' t hg'
        have ht₁ : Subcomplex.unionProd.ι₁ _ K₀ ≫ t' = g' := P.inl_desc _ _ _
        have ht₂ : Subcomplex.unionProd.ι₂ _ K₀ ≫ t' = t := P.inr_desc _ _ _
        have hv (v : (Δ[n + 1] : SSet.{u}) _⦋0⦌) : v ∈ (boundary (n + 1)).obj _ := by
          rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
          trivial
        have hvt (v : (Δ[n + 1] : SSet.{u}) _⦋0⦌)
            (e : K ⟶ ((boundary (n + 1)).unionProd K₀ : SSet.{u}))
            (he : e ≫ ((boundary (n + 1)).unionProd K₀).ι = lift (SSet.const v) (𝟙 K)) :
            e ≫ t' =
              lift (SSet.const (show (boundary (n + 1) : SSet.{u}) _⦋0⦌ from ⟨v, hv v⟩)) (𝟙 K) ≫
                t := by
          rw [← ht₂, ← Category.assoc]
          congr 1
          rw [← cancel_mono (Subcomplex.ι _), he, Category.assoc, Subcomplex.unionProd.ι₂_ι,
            CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
          rfl
        obtain ⟨H, hH, hHp⟩ := h₁ n σ hσ t' (by
          apply P.hom_ext
          · rw [reassoc_of% ht₁, Subcomplex.unionProd.ι₁_ι_assoc, Category.assoc, Category.assoc,
              hg, Subcomplex.unionProd.ι₁_ι_assoc, whisker_exchange_assoc]
          · rw [reassoc_of% ht₂, Subcomplex.unionProd.ι₂_ι_assoc, ht.comp_eq, comp_whiskerRight,
              Category.assoc]) fun v e he ↦ by
            rw [hvt v e he]
            exact ht.vertex ⟨v, hv v⟩
        have hHt : (boundary (n + 1)).ι ▷ K ≫ H = t := by
          rw [← ht₂, ← hH, Subcomplex.unionProd.ι₂_ι_assoc]
        refine ⟨H, ⟨hHp, ?_, ?_⟩, hHt⟩
        · intro m x k hx
          rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with hk | hx'
          · exact congr($(hH).app m
              ⟨(x, k), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hk)⟩).trans
                congr($(ht₁).app m (x, ⟨k, hk⟩))
          · have hx'' := mem_boundary_of_notMem hσ x hx'
            exact congr($(hHt).app m (⟨x, hx''⟩, k)).trans (ht.app_eq ⟨x, hx''⟩ k hx)
        · intro v
          have := ht.vertex ⟨v, hv v⟩
          rw [← hHt, CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp] at this
          exact this
  refine ⟨H, ?_, ?_, fun v ↦ hH.vertex v⟩
  · ext n ⟨⟨x, k⟩, hx⟩
    exact hH.app_eq x k hx
  · simpa using hH.comp_eq

end

end HigherAlgebra.Fibrations
