module

public import HigherAlgebra.Fibrations.EdgeHomotopies
import HigherAlgebra.SimplicialSet.HomOfRelation

/-!
# Extensions along a deformation

Let `P₀` and `P₁` be disjoint subcomplexes of `P` such that every object belongs to one of them and
the last vertex of each simplex outside `P₀` belongs to `P₁`. An example is a simplicial set over
`Δ[1]` with its fibers over the two vertices. Let `h` be a deformation of `P` into `P₁`. For an
inner fibration `q : Y ⟶ L` we extend a family of maps `P ⟶ Y` over `L` from a subcomplex of the
parameters to all parameters, if the family is given on `P₀` and on `P₁` and a homotopy relates the
two parts.
-/

open CategoryTheory MonoidalCategory Limits Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.SimplicialSet (exists_hom_of_relation)
open scoped Simplicial

public section

universe u

namespace HigherAlgebra.Fibrations

/-- Let `h` be a deformation of `P` into `P₁` that is constant on `P₁`, with end `ρ`. Let `f₁` be a
family of maps `P ⟶ Y` with parameters in `M₀`, let `f₂` be a family of maps on `P₁` with parameters
in `M`, and let `K` be a homotopy of such families on `P₀` that ends at `f₂ ∘ ρ` and is `f₁ ∘ h` for
parameters in `M₀`. Then there is a homotopy `Φ` of families of maps on `P` with parameters in `M`
that ends at `f₂ ∘ ρ`, is `f₁ ∘ h` for parameters in `M₀`, restricts to `K` on `P₀` and is constant
with value `f₂` on `P₁`. -/
theorem exists_homotopy_extension_of_deformation {P Y L M : SSet.{u}} [L.Quasicategory]
    {q : Y ⟶ L} [InnerFibration q] (r : P ⟶ L) (P₀ P₁ : P.Subcomplex)
    (hd : ∀ n x, x ∈ P₀.obj n → x ∉ P₁.obj n)
    (hv : ∀ x : P _⦋0⦌, x ∉ P₀.obj _ → x ∈ P₁.obj _)
    (hl : ∀ n (σ : Δ[n + 1] ⟶ P), SSet.yonedaEquiv σ ∉ P₀.obj _ →
      σ.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) ∈ P₁.obj _)
    (h : P ⊗ Δ[1] ⟶ P) (ρ : P ⟶ (P₁ : SSet.{u})) (h₁ : ι₁ ≫ h = ρ ≫ P₁.ι)
    (hc : P₁.ι ▷ _ ≫ h = fst _ _ ≫ P₁.ι) (M₀ : M.Subcomplex) (f₁ : P ⊗ (M₀ : SSet.{u}) ⟶ Y)
    (f₂ : (P₁ : SSet.{u}) ⊗ M ⟶ Y) (K : ((P₀ : SSet.{u}) ⊗ M) ⊗ Δ[1] ⟶ Y)
    (hf₁ : f₁ ≫ q = fst _ _ ≫ r) (hf₂ : f₂ ≫ q = fst _ _ ≫ P₁.ι ≫ r)
    (hK : K ≫ q = lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ P₀.ι ▷ _ ≫ h ≫ r)
    (h₁₂ : P₁.ι ▷ _ ≫ f₁ = _ ◁ M₀.ι ≫ f₂)
    (h₁₃ : (_ ◁ M₀.ι) ▷ _ ≫ K =
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ P₀.ι ▷ _ ≫ h) (fst _ _ ≫ snd _ _) ≫ f₁)
    (h₂₃ : ι₁ ≫ K = (P₀.ι ≫ ρ) ▷ M ≫ f₂) :
    ∃ Φ : (P ⊗ M) ⊗ Δ[1] ⟶ Y, Φ ≫ q = lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ h ≫ r ∧
      (_ ◁ M₀.ι) ▷ _ ≫ Φ =
        lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ h) (fst _ _ ≫ snd _ _) ≫ f₁ ∧
      P₀.ι ▷ M ▷ _ ≫ Φ = K ∧ P₁.ι ▷ M ▷ _ ≫ Φ = fst _ _ ≫ f₂ ∧ ι₁ ≫ Φ = ρ ▷ M ≫ f₂ := by
  let A : (P ⊗ M).Subcomplex :=
    { obj n := {z | z.1 ∈ P₀.obj n ∨ z.1 ∈ P₁.obj n ∨ z.2 ∈ M₀.obj n}
      map f z hz := by
        obtain hz | hz | hz := hz
        exacts [.inl (P₀.map f hz), .inr (.inl (P₁.map f hz)), .inr (.inr (M₀.map f hz))] }
  have hc' {n} (x : P.obj n) (hx : x ∈ P₁.obj n) (t : (Δ[1] : SSet.{u}).obj n) :
      h.app n (x, t) = x :=
    congr($(hc).app n (⟨x, hx⟩, t))
  have h₁₂' {n} (x : P.obj n) (hx : x ∈ P₁.obj n) (m : M.obj n) (hm : m ∈ M₀.obj n) :
      f₁.app n (x, ⟨m, hm⟩) = f₂.app n (⟨x, hx⟩, m) :=
    congr($(h₁₂).app n (⟨x, hx⟩, ⟨m, hm⟩))
  have h₁₃' {n} (x : P.obj n) (hx : x ∈ P₀.obj n) (m : M.obj n) (hm : m ∈ M₀.obj n)
      (t : (Δ[1] : SSet.{u}).obj n) :
      K.app n ((⟨x, hx⟩, m), t) = f₁.app n (h.app n (x, t), ⟨m, hm⟩) :=
    congr($(h₁₃).app n ((⟨x, hx⟩, ⟨m, hm⟩), t))
  let R (n) (z : ((A : SSet.{u}) ⊗ Δ[1]).obj n) (y : Y.obj n) : Prop :=
    (∃ hm : z.1.1.2 ∈ M₀.obj n, y = f₁.app n (h.app n (z.1.1.1, z.2), ⟨_, hm⟩)) ∨
    (∃ hx : z.1.1.1 ∈ P₀.obj n, y = K.app n ((⟨_, hx⟩, z.1.1.2), z.2)) ∨
    (∃ hx : z.1.1.1 ∈ P₁.obj n, y = f₂.app n (⟨_, hx⟩, z.1.1.2))
  obtain ⟨k, hk⟩ : ∃ k : (A : SSet.{u}) ⊗ Δ[1] ⟶ Y, ∀ {n x z}, R n x z → k.app n x = z := by
    refine exists_hom_of_relation R (fun {n m} f {x z} hz ↦ ?_) (fun n x ↦ ?_) ?_
    · obtain ⟨hz, rfl⟩ | ⟨hz, rfl⟩ | ⟨hz, rfl⟩ := hz
      · refine .inl ⟨M₀.map f hz, ?_⟩
        let v : (P ⊗ Δ[1]).obj n := (x.1.1.1, x.2)
        let w : (P ⊗ (M₀ : SSet.{u})).obj n := (h.app n v, ⟨x.1.1.2, hz⟩)
        refine (NatTrans.naturality_apply f₁ f w).symm.trans ?_
        refine congrArg (fun w ↦ f₁.app m (w, _)) ?_
        exact (NatTrans.naturality_apply h f v).symm
      · exact .inr (.inl ⟨P₀.map f hz, (NatTrans.naturality_apply K f _).symm⟩)
      · exact .inr (.inr ⟨P₁.map f hz, (NatTrans.naturality_apply f₂ f _).symm⟩)
    · obtain hz | hz | hz := x.1.2
      exacts [⟨_, .inr (.inl ⟨hz, rfl⟩)⟩, ⟨_, .inr (.inr ⟨hz, rfl⟩)⟩, ⟨_, .inl ⟨hz, rfl⟩⟩]
    · rintro n x z z' (⟨hz, rfl⟩ | ⟨hz, rfl⟩ | ⟨hz, rfl⟩) (⟨hz', rfl⟩ | ⟨hz', rfl⟩ | ⟨hz', rfl⟩)
      · rfl
      · exact (h₁₃' _ hz' _ hz _).symm
      · refine Eq.trans ?_ (h₁₂' _ hz' _ hz)
        rw [hc' _ hz']
      · exact h₁₃' _ hz _ hz' _
      · rfl
      · exact (hd _ _ hz hz').elim
      · refine (Eq.trans ?_ (h₁₂' _ hz _ hz')).symm
        rw [hc' _ hz]
      · exact (hd _ _ hz' hz).elim
      · rfl
  have cart (v : (A : SSet.{u}) _⦋0⦌) (hx : v.1.1 ∈ P₁.obj _) :
      IsCartesianEdge q (lift (SSet.const v) (𝟙 _) ≫ k) := by
    have : lift (SSet.const v) (𝟙 _) ≫ k =
        (SSet.const (f₂.app _ (⟨v.1.1, hx⟩, v.1.2)) : (Δ[1] : SSet.{u}) ⟶ Y) := by
      ext n t
      refine hk (.inr (.inr ⟨P₁.map _ hx, ?_⟩))
      exact (NatTrans.naturality_apply f₂ (SimplexCategory.const n.unop ⦋0⦌ 0).op _).symm
    rw [this]
    exact isPCartesianEdge_const q _
  obtain ⟨Φ, hΦ₁, hΦA, hΦq, -⟩ := exists_cartesian_homotopy (p := q) A (ρ ▷ M ≫ f₂) k
    (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ h ≫ r)
    (by
      ext n x
      refine (hk ?_).symm
      have e : h.app n (x.1.1, (ι₁.app n x.1.1).2) = (ρ.app n x.1.1).1 := congr($(h₁).app n x.1.1)
      obtain hz | hz | hz := x.2
      · exact .inr (.inl ⟨hz, congr($(h₂₃).app n (⟨x.1.1, hz⟩, x.1.2)).symm⟩)
      · refine .inr (.inr ⟨hz, congrArg (fun w ↦ f₂.app n (w, x.1.2)) (Subtype.ext ?_)⟩)
        exact e.symm.trans (hc' _ hz _)
      · refine .inl ⟨hz, ?_⟩
        refine (h₁₂' _ (ρ.app n x.1.1).2 _ hz).symm.trans ?_
        exact congrArg (fun w ↦ f₁.app n (w, _)) e.symm)
    (by
      rw [Category.assoc, hf₂, CartesianMonoidalCategory.whiskerRight_fst_assoc, ← Category.assoc ρ,
        ← h₁]
      rfl)
    (by
      ext n x
      obtain hz | hz | hz := x.1.2
      · refine (congrArg (q.app n) (hk (.inr (.inl ⟨hz, rfl⟩)))).trans ?_
        exact congr($(hK).app n ((⟨_, hz⟩, _), _))
      · refine (congrArg (q.app n) (hk (.inr (.inr ⟨hz, rfl⟩)))).trans ?_
        refine congr($(hf₂).app n (⟨_, hz⟩, _)).trans ?_
        exact (congrArg (r.app n) (hc' _ hz _)).symm
      · refine (congrArg (q.app n) (hk (.inl ⟨hz, rfl⟩))).trans ?_
        exact congr($(hf₁).app n (_, ⟨_, hz⟩)))
    (fun n σ hσ v hv' ↦ cart v (by
      rw [hv']
      exact hl n (σ ≫ fst _ _) fun h' ↦ hσ (.inl h')))
    (fun v hv' ↦ (hv' (or_assoc.1 (.inl (or_iff_not_imp_left.2 (hv _))))).elim)
  have hΦ {n} (x : ((A : SSet.{u}) ⊗ Δ[1]).obj n) : Φ.app n (x.1.1, x.2) = k.app n x :=
    congr($(hΦA).app n x)
  refine ⟨Φ, hΦq, ?_, ?_, ?_, hΦ₁⟩
  · ext n x
    exact (hΦ (⟨(x.1.1, x.1.2.1), .inr (.inr x.1.2.2)⟩, x.2)).trans (hk (.inl ⟨x.1.2.2, rfl⟩))
  · ext n x
    exact (hΦ (⟨(x.1.1.1, x.1.2), .inl x.1.1.2⟩, x.2)).trans (hk (.inr (.inl ⟨x.1.1.2, rfl⟩)))
  · ext n x
    exact (hΦ (⟨(x.1.1.1, x.1.2), .inr (.inl x.1.1.2)⟩, x.2)).trans
      (hk (.inr (.inr ⟨x.1.1.2, rfl⟩)))

end HigherAlgebra.Fibrations
