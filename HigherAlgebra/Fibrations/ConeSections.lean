module

public import HigherAlgebra.SimplicialSet.LeftConeOnTargets
public import HigherAlgebra.Quasicategory.EdgeTransport
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import HigherToposTheory.Chapter5.PresentableFibrations
import HigherAlgebra.Fibrations.HomotopyEdges
import HigherAlgebra.Fibrations.IntervalExtension
import HigherAlgebra.Quasicategories.SimplexVertices
import HigherAlgebra.Quasicategory.TransportFamilies
import HigherAlgebra.SimplicialSet.HomOfRelation
import HigherAlgebra.SimplicialSet.StandardSimplexVertices
import HigherToposTheory.Chapter3.CocartesianSliceExponentials

/-!
# Families of maps over a left cone

Let `L` be the left cone on the vertices `t s` with edges `g s : v ⟶ t s`. Let `p : X ⟶ L` and
`q : Y ⟶ L` be coCartesian fibrations such that transports along the edges `g s` form an equivalence
from the fiber of `q` over `v` to the product of the fibers over the vertices `t s`. Then families
of maps `X ⟶ Y` over `L` that preserve coCartesian edges are determined up to a contractible choice
by their restrictions to the fibers over the vertices `t s`. We state this as an extension property
for the parameters of the families (`exists_extension_of_isLeftConeOnTargets`).

For the proof we extend the family over the vertex `v` by the assumption on `q`. Over each edge
`g s`, coCartesian transport deforms `X` into the fiber over `t s`, and we extend the family along
this deformation. The extensions over the edges agree over `v`, so they form one family.
-/

open CategoryTheory MonoidalCategory Limits Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.Quasicategories (edge_app_one edge_app_zero)
open HigherAlgebra.Quasicategory (IsCocartesianFamily IsEdgeTransport
  exists_extension_of_categoricalEquivalences)
open HigherAlgebra.SimplicialSet (IsLeftConeOnTargets exists_hom_of_relation yonedaEquiv_apply)
open HigherToposTheory.PresentableFibrations (strictFiber)
open scoped Simplicial

public section

universe u

namespace HigherAlgebra.Fibrations

variable {X Y L M : SSet.{u}} {p : X ⟶ L} {q : Y ⟶ L} {v t : L _⦋0⦌}

/-- The fiber over the vertex `i` of an edge `ℓ` is contained in the pullback along `ℓ`. -/
private theorem exists_fiberMap (ℓ : (Δ[1] : SSet.{u}) ⟶ L) (i : Fin 2)
    (h : ℓ.app _ (stdSimplex.obj₀Equiv.symm i) = v) :
    ∃ c : strictFiber p v ⟶ pullback p ℓ, c ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      c ≫ pullback.snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm i) :=
  have w : pullback.fst p (SSet.const v) ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ ℓ := by
    rw [pullback.condition, SSet.comp_const, SSet.const_comp, h]
  ⟨pullback.lift _ _ w, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- The part of the pullback along `ℓ` over the vertex `i` is the fiber over this vertex. -/
private theorem exists_toFiber {ℓ : (Δ[1] : SSet.{u}) ⟶ L} {i : Fin 2}
    (h : ℓ.app _ (stdSimplex.obj₀Equiv.symm i) = v) {c : strictFiber p v ⟶ pullback p ℓ}
    (hc : c ≫ pullback.fst _ _ = pullback.fst _ _)
    (hc' : c ≫ pullback.snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm i)) :
    ∃ u : (((stdSimplex.face {i}).preimage (pullback.snd p ℓ) : (pullback p ℓ).Subcomplex) :
      SSet.{u}) ⟶ strictFiber p v, u ≫ c = Subcomplex.ι _ ∧
        ∃ s, s ≫ Subcomplex.ι _ = c ∧ s ≫ u = 𝟙 _ := by
  have w : (((stdSimplex.face {i}).preimage (pullback.snd p ℓ)).ι ≫ pullback.fst p ℓ) ≫ p =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const v := by
    rw [Category.assoc, pullback.condition, reassoc_of% ι_preimage_face_comp, SSet.const_comp, h,
      SSet.comp_const]
  have hr : Subcomplex.range c ≤ (stdSimplex.face {i}).preimage (pullback.snd p ℓ) := by
    rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
    refine (stdSimplex.mem_face_iff _ _).2 fun k ↦ Finset.mem_singleton.2 ?_
    exact congr($(hc').app (op ⦋m⦌) x k)
  refine ⟨pullback.lift _ _ w, pullback.hom_ext ?_ ?_, Subcomplex.lift c hr, rfl,
    pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  · rw [Category.assoc, hc, pullback.lift_fst]
  · rw [Category.assoc, hc', SSet.comp_const, ι_preimage_face_comp]
  · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← hc]
    rfl

/-- The extension over one edge `ℓ`. The family `K₀` of coCartesian edges is given by the transport
in `X`. Each extension `K` of `K₀` that ends at `x` gives an extension over the edge `ℓ`. -/
private theorem exists_leg_extension [L.Quasicategory] (hp : IsCocartesianFibration p)
    (hq : IsCocartesianFibration q) (ℓ : (Δ[1] : SSet.{u}) ⟶ L)
    (hv : ℓ.app _ (stdSimplex.obj₀Equiv.symm 0) = v)
    (ht : ℓ.app _ (stdSimplex.obj₀Equiv.symm 1) = t) (M₀ : M.Subcomplex)
    {c₀ : strictFiber p v ⟶ pullback p ℓ} (hc₀ : c₀ ≫ pullback.fst _ _ = pullback.fst _ _)
    (hc₀' : c₀ ≫ pullback.snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    {c₁ : strictFiber p t ⟶ pullback p ℓ} (hc₁ : c₁ ≫ pullback.fst _ _ = pullback.fst _ _)
    (hc₁' : c₁ ≫ pullback.snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (f₁ : X ⊗ (M₀ : SSet.{u}) ⟶ Y) (hf₁ : f₁ ≫ q = fst _ _ ≫ p)
    (hf₁' : ∀ (m : (M₀ : SSet.{u}) _⦋0⦌) e, IsCocartesianEdge p e →
      IsCocartesianEdge q (e ≫ lift (𝟙 _) (SSet.const m) ≫ f₁))
    (f₂ : strictFiber p t ⊗ M ⟶ Y) (hf₂ : f₂ ≫ q = SSet.const t)
    (h₁₂ : pullback.fst _ _ ▷ _ ≫ f₁ = _ ◁ M₀.ι ≫ f₂) :
    ∃ (x : strictFiber p v ⊗ M ⟶ strictFiber q t)
      (K₀ : (strictFiber p v ⊗ (M₀ : SSet.{u})) ⊗ Δ[1] ⟶ Y),
      IsCocartesianFamily q ℓ K₀ ∧ ι₀ ≫ K₀ = pullback.fst _ _ ▷ _ ≫ f₁ ∧
      ι₁ ≫ K₀ = (_ ◁ M₀.ι ≫ x) ≫ pullback.fst _ _ ∧
      ∀ K : (strictFiber p v ⊗ M) ⊗ Δ[1] ⟶ Y, IsCocartesianFamily q ℓ K →
        ι₁ ≫ K = x ≫ pullback.fst _ _ → (_ ◁ M₀.ι) ▷ _ ≫ K = K₀ →
        ∃ G : pullback p ℓ ⊗ M ⟶ Y, G ≫ q = fst _ _ ≫ pullback.fst _ _ ≫ p ∧
          _ ◁ M₀.ι ≫ G = pullback.fst _ _ ▷ _ ≫ f₁ ∧ c₀ ▷ _ ≫ G = ι₀ ≫ K ∧ c₁ ▷ _ ≫ G = f₂ ∧
          ∀ (m : M _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ pullback p ℓ),
            IsCocartesianEdge p (e ≫ pullback.fst _ _) →
            stdSimplex.obj₀Equiv ((pullback.snd p ℓ).app _
              (e.app _ (stdSimplex.obj₀Equiv.symm 1))) = 1 →
            IsCocartesianEdge q (e ≫ lift (𝟙 _) (SSet.const m) ≫ G) := by
  have pb := IsPullback.of_hasPullback p ℓ
  have hπ : IsCocartesianFibration (pullback.snd p ℓ) := isCocartesianFibration_of_isPullback pb hp
  have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
  have : InnerFibration (pullback.snd p ℓ) :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hπ).1
  obtain ⟨h, ρ, h₀, h₁, hc, hh, hh'⟩ := exists_deformation_of_isCocartesianFibration hπ
  obtain ⟨u₀, hu₀, s₀, hs₀, hs₀'⟩ := exists_toFiber hv hc₀ hc₀'
  obtain ⟨u₁, hu₁, s₁, hs₁, hs₁'⟩ := exists_toFiber ht hc₁ hc₁'
  have wx : ((c₀ ≫ ρ ≫ u₁) ▷ M ≫ f₂) ≫ q = stdSimplex.isTerminalObj₀.from _ ≫
      SSet.const t := by
    rw [Category.assoc, hf₂, SSet.comp_const, SSet.comp_const]
  let K₀ : (strictFiber p v ⊗ (M₀ : SSet.{u})) ⊗ Δ[1] ⟶ Y :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ c₀ ▷ _ ≫ h ≫ pullback.fst _ _)
      (fst _ _ ≫ snd _ _) ≫ f₁
  have hc₀h : c₀ ▷ _ ≫ pullback.snd p ℓ ▷ _ ≫ advanceHomotopy 1 = snd _ _ := by
    rw [← comp_whiskerRight_assoc, hc₀', const_zero_whiskerRight_advanceHomotopy]
  refine ⟨pullback.lift _ _ wx, K₀, ⟨?_, fun x ↦ ?_⟩, ?_, ?_, fun K hK hK₁ hK₀ ↦ ?_⟩
  · rw [Category.assoc, hf₁, CartesianMonoidalCategory.lift_fst_assoc, Category.assoc,
      Category.assoc, Category.assoc, pullback.condition, ← Category.assoc h, hh, Category.assoc,
      reassoc_of% hc₀h,
      CartesianMonoidalCategory.lift_snd_assoc]
  · obtain ⟨x, m⟩ := x
    have e : lift (SSet.const (x, m)) (𝟙 (Δ[1] : SSet.{u})) ≫ K₀ =
        ((lift (SSet.const (c₀.app _ x)) (𝟙 _) ≫ h) ≫ pullback.fst p ℓ) ≫
          lift (𝟙 _) (SSet.const m) ≫ f₁ := by
      have e₁ : lift (SSet.const (x, m)) (𝟙 (Δ[1] : SSet.{u})) ≫
          lift (fst _ _ ≫ fst (strictFiber p v) (M₀ : SSet.{u})) (snd _ _) ≫ c₀ ▷ _ =
          lift (SSet.const (c₀.app _ x)) (𝟙 _) := by
        rw [← SSet.const_comp]
        rfl
      rw [← e₁]
      rfl
    rw [e]
    exact hf₁' m _ ((CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hp pb _).1
      (hh' (c₀.app _ x)))
  · rw [← hc₀]
    have := congr(lift ((c₀ ▷ _ ≫ fst _ _) ≫ $h₀ ≫ pullback.fst p ℓ) (snd _ _) ≫ f₁)
    exact this
  · rw [Category.assoc, pullback.lift_fst]
    have := congr((c₀ ≫ ρ ≫ u₁) ▷ _ ≫ $h₁₂)
    refine Eq.trans ?_ this
    rw [← hc₁, ← comp_whiskerRight_assoc]
    simp only [Category.assoc, reassoc_of% hu₁]
    exact congr((c₀ ≫ $h₁ ≫ pullback.fst p ℓ) ▷ _ ≫ f₁)
  have hw₁ : u₁ ≫ pullback.fst _ _ = Subcomplex.ι _ ≫ pullback.fst p ℓ := by
    rw [← hu₁, Category.assoc, hc₁]
  have hw₀ : u₀ ≫ pullback.fst _ _ = Subcomplex.ι _ ≫ pullback.fst p ℓ := by
    rw [← hu₀, Category.assoc, hc₀]
  obtain ⟨G, hG₁, hG₂, hG₃, hG₄, hG₅⟩ := exists_extension_over_interval (q := q) ℓ h ρ h₀ h₁ hc hh
    hh' M₀ (pullback.fst _ _ ▷ _ ≫ f₁) (u₁ ▷ _ ≫ f₂) ((u₀ ▷ _) ▷ _ ≫ K)
    (by rw [Category.assoc, hf₁, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      pullback.condition])
    (by rw [Category.assoc, hf₂, SSet.comp_const, reassoc_of% ι_preimage_face_comp,
      SSet.const_comp, ht, SSet.comp_const])
    (by rw [Category.assoc, hK.comp_eq, CartesianMonoidalCategory.whiskerRight_snd_assoc])
    (hK.whiskerRight_comp (u₀ ▷ _)).isCocartesianEdge
    (by rw [← comp_whiskerRight_assoc, ← hw₁, comp_whiskerRight_assoc, h₁₂]; rfl)
    (by
      refine congr((u₀ ▷ _) ▷ _ ≫ $hK₀).trans ?_
      have := congr(lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ $hu₀ ▷ _ ≫ h ≫ pullback.fst _ _)
        (fst _ _ ≫ snd _ _) ≫ f₁)
      exact this)
    (by
      refine congr(u₀ ▷ _ ≫ $hK₁).trans ?_
      rw [pullback.lift_fst]
      exact congr(($hu₀ ≫ ρ ≫ u₁) ▷ M ≫ f₂))
  refine ⟨G, ?_, hG₂, ?_, ?_, fun m e he ↦ hG₅ m e ?_⟩
  · rw [hG₁, pullback.condition]
  · rw [← hs₀, comp_whiskerRight_assoc, hG₃]
    exact congr($hs₀' ▷ M ≫ ι₀ ≫ K)
  · rw [← hs₁, comp_whiskerRight_assoc, hG₄, ← comp_whiskerRight_assoc, hs₁', id_whiskerRight,
      Category.id_comp]
  · exact (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hp pb e).2 he
/-- Two simplices of a pullback agree if their images agree. -/
private theorem pullback_ext {A B C : SSet.{u}} (a : A ⟶ C) (b : B ⟶ C) {n : SimplexCategoryᵒᵖ}
    {x y : (pullback a b).obj n} (h₁ : (pullback.fst a b).app n x = (pullback.fst a b).app n y)
    (h₂ : (pullback.snd a b).app n x = (pullback.snd a b).app n y) : x = y :=
  Types.ext_of_isPullback ((IsPullback.of_hasPullback a b).map ((evaluation _ _).obj n)) h₁ h₂

/-- Two simplices with the same image come from a simplex of the pullback. -/
private theorem exists_pullback_eq {A B C : SSet.{u}} (a : A ⟶ C) (b : B ⟶ C)
    {n : SimplexCategoryᵒᵖ} (x : A.obj n) (y : B.obj n) (h : a.app n x = b.app n y) :
    ∃ z, (pullback.fst a b).app n z = x ∧ (pullback.snd a b).app n z = y :=
  Types.exists_of_isPullback ((IsPullback.of_hasPullback a b).map ((evaluation _ _).obj n)) x y h

/-- The two images of a simplex of a pullback have the same image in the base. -/
private theorem pullback_condition_app {A B C : SSet.{u}} (a : A ⟶ C) (b : B ⟶ C)
    {n : SimplexCategoryᵒᵖ} (x : (pullback a b).obj n) :
    a.app n ((pullback.fst a b).app n x) = b.app n ((pullback.snd a b).app n x) :=
  congr($(pullback.condition (f := a) (g := b)).app n x)

/-- Two simplices of a fiber agree if they agree in the total space. -/
private theorem strictFiber_ext {n : SimplexCategoryᵒᵖ} {x y : (strictFiber p v).obj n}
    (h : (pullback.fst p (SSet.const v)).app n x = (pullback.fst p (SSet.const v)).app n y) :
    x = y := by
  obtain ⟨⟨n⟩⟩ := n
  exact pullback_ext _ _ h (stdSimplex.ext _ _ fun _ ↦
    (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm)

/-- A simplex over `v` is a simplex of the fiber over `v`. -/
private theorem exists_strictFiber_eq {n : SimplexCategoryᵒᵖ} (x : X.obj n)
    (h : p.app n x = (SSet.const v : X ⟶ L).app n x) :
    ∃ y : (strictFiber p v).obj n, (pullback.fst p (SSet.const v)).app n y = x := by
  obtain ⟨y, hy, -⟩ := exists_pullback_eq p (SSet.const v) x
    ((stdSimplex.isTerminalObj₀.from X).app n x) h
  exact ⟨y, hy⟩

/-- An edge is constant on the simplices at one of its vertices. -/
private theorem app_of_mem {ℓ : (Δ[1] : SSet.{u}) ⟶ L} (i : Fin 2)
    (h : ℓ.app _ (stdSimplex.obj₀Equiv.symm i) = v) {n : SimplexCategoryᵒᵖ}
    {y : (Δ[1] : SSet.{u}).obj n} (hy : y ∈ (stdSimplex.face {i}).obj n) :
    ℓ.app n y = (SSet.const v : Δ[1] ⟶ L).app n y := by
  have e : y = (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u}) ⟶ Δ[1]).app n y := by
    obtain ⟨⟨n⟩⟩ := n
    apply stdSimplex.ext
    intro k
    exact Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ _).1 hy k)
  rw [← h, ← SSet.const_comp]
  exact congrArg _ e

/-- Let `L` be the left cone on the vertices `t s` with edges `g s : v ⟶ t s`, and suppose that
transports along these edges form an equivalence from the fiber of `q` over `v` to the product of
the fibers over the vertices `t s`. Let `f₁` be a family of maps `X ⟶ Y` over `L` that preserve
coCartesian edges, with parameters in `M₀`, and let `f₂ s` be extensions to the parameters in `M` of
its restrictions to the fibers over the vertices `t s`. Then `f₁` extends to such a family with
parameters in `M` and restrictions `f₂ s`. -/
theorem exists_extension_of_isLeftConeOnTargets [L.Quasicategory] (hp : IsCocartesianFibration p)
    (hq : IsCocartesianFibration q) {I : Type u} {t : I → L _⦋0⦌} {g : ∀ s, Edge v (t s)}
    (hg : IsLeftConeOnTargets g) {F : ∀ s, strictFiber q v ⟶ strictFiber q (t s)}
    {H : ∀ _ : I, strictFiber q v ⊗ Δ[1] ⟶ Y} (hF : ∀ s, IsEdgeTransport q (g s) (F s) (H s))
    (h : categoricalEquivalences (Pi.lift F)) (M₀ : M.Subcomplex)
    (f₁ : X ⊗ (M₀ : SSet.{u}) ⟶ Y) (hf₁ : f₁ ≫ q = fst _ _ ≫ p)
    (hf₁' : ∀ (m : (M₀ : SSet.{u}) _⦋0⦌) e, IsCocartesianEdge p e →
      IsCocartesianEdge q (e ≫ lift (𝟙 _) (SSet.const m) ≫ f₁))
    (f₂ : ∀ s, strictFiber p (t s) ⊗ M ⟶ Y) (hf₂ : ∀ s, f₂ s ≫ q = SSet.const (t s))
    (h₁₂ : ∀ s, pullback.fst _ _ ▷ _ ≫ f₁ = _ ◁ M₀.ι ≫ f₂ s) :
    ∃ G : X ⊗ M ⟶ Y, G ≫ q = fst _ _ ≫ p ∧ _ ◁ M₀.ι ≫ G = f₁ ∧
      (∀ s, pullback.fst _ _ ▷ _ ≫ G = f₂ s) ∧
      ∀ (m : M _⦋0⦌) e, IsCocartesianEdge p e →
        IsCocartesianEdge q (e ≫ lift (𝟙 _) (SSet.const m) ≫ G) := by
  let ℓ (s : I) : (Δ[1] : SSet.{u}) ⟶ L := SSet.yonedaEquiv.symm (g s).edge
  have hv (s : I) : (ℓ s).app _ (stdSimplex.obj₀Equiv.symm 0) = v :=
    edge_app_zero (g s)
  have ht (s : I) : (ℓ s).app _ (stdSimplex.obj₀Equiv.symm 1) = t s :=
    edge_app_one (g s)
  choose c₀ hc₀ hc₀' using fun s ↦ exists_fiberMap (p := p) (ℓ s) 0 (hv s)
  choose c₁ hc₁ hc₁' using fun s ↦ exists_fiberMap (p := p) (ℓ s) 1 (ht s)
  choose x K₀ hK₀ hK₀₀ hK₀₁ hx using fun s ↦ exists_leg_extension hp hq (ℓ s) (hv s) (ht s) M₀
    (hc₀ s) (hc₀' s) (hc₁ s) (hc₁' s) f₁ hf₁ hf₁' (f₂ s) (hf₂ s) (h₁₂ s)
  have : Mono (strictFiber p v ◁ M₀.ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro a b h'
    exact Prod.ext congr($(h').1) (Subtype.ext congr($(h').2))
  obtain ⟨k, K, hkq, hk, hK⟩ := exists_extension_of_categoricalEquivalences hq hF h
    (strictFiber p v ◁ M₀.ι) x (a := pullback.fst _ _ ▷ _ ≫ f₁)
    (by rw [Category.assoc, hf₁, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      pullback.condition, SSet.comp_const, SSet.comp_const]) hK₀ hK₀₀ hK₀₁
  choose G hGq hG₁ hG₀ hG₂ hG using fun s ↦ hx s (K s) (hK s).1 (hK s).2.2.1 (hK s).2.2.2
  replace hG₀ (s) : c₀ s ▷ _ ≫ G s = k := (hG₀ s).trans (hK s).2.1
  -- The maps `G s` agree with `k` over the vertex `v`.
  have key {n : SimplexCategoryᵒᵖ} (s : I) (y : (pullback p (ℓ s)).obj n)
      (hy : (pullback.snd p (ℓ s)).app n y ∈ (stdSimplex.face {(0 : Fin 2)}).obj n)
      (y' : (strictFiber p v).obj n)
      (h' : (pullback.fst p (ℓ s)).app n y = (pullback.fst p (SSet.const v)).app n y')
      (m : M.obj n) :
      (G s).app n (y, m) = k.app n (y', m) := by
    have : (c₀ s).app n y' = y := pullback_ext _ _ (congr($(hc₀ s).app n y').trans h'.symm)
      (congr($(hc₀' s).app n y').trans (by
        obtain ⟨⟨n⟩⟩ := n
        apply stdSimplex.ext
        intro i
        exact (Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ _).1 hy i)).symm))
    rw [← this]
    exact congr($(hG₀ s).app n (y', m))
  obtain ⟨T, hT⟩ : ∃ T : X ⊗ M ⟶ Y, ∀ {n x z}, ((∃ s y, (pullback.fst p (ℓ s)).app n y = x.1 ∧
      z = (G s).app n (y, x.2)) ∨ ∃ y : (strictFiber p v).obj n,
        (pullback.fst p (SSet.const v)).app n y = x.1 ∧
        z = k.app n (y, x.2)) → T.app n x = z := by
    refine exists_hom_of_relation _ (fun {n m} f {x z} hz ↦ ?_) (fun n x ↦ ?_) ?_
    · obtain ⟨s, y, h, rfl⟩ | ⟨y, h, rfl⟩ := hz
      · refine .inl ⟨s, (pullback p (ℓ s)).map f y, ?_, (NatTrans.naturality_apply (G s) f _).symm⟩
        rw [NatTrans.naturality_apply, h]
        rfl
      · refine .inr ⟨(strictFiber p v).map f y, ?_, (NatTrans.naturality_apply k f _).symm⟩
        rw [NatTrans.naturality_apply, h]
        rfl
    · obtain h | ⟨s, y, h⟩ := hg.exists_eq (p.app n x.1)
      · obtain ⟨y, hy⟩ := exists_strictFiber_eq x.1 h
        exact ⟨_, .inr ⟨y, hy, rfl⟩⟩
      · obtain ⟨y, hy, -⟩ := exists_pullback_eq p (ℓ s) x.1 y h.symm
        exact ⟨_, .inl ⟨s, y, hy, rfl⟩⟩
    · rintro n x z z' (⟨s, y, h, rfl⟩ | ⟨y, h, rfl⟩) (⟨s', y', h', rfl⟩ | ⟨y', h', rfl⟩)
      · have e : (ℓ s).app n ((pullback.snd p (ℓ s)).app n y) =
            (ℓ s').app n ((pullback.snd p (ℓ s')).app n y') := by
          rw [← pullback_condition_app, ← pullback_condition_app, h, h']
        obtain ⟨rfl, e⟩ | ⟨e₁, e₂⟩ := hg.eq_or_mem e
        · rw [pullback_ext _ _ (h.trans h'.symm) e]
        · obtain ⟨w, hw⟩ := exists_strictFiber_eq (p := p) (v := v) x.1 (by
            rw [← h, pullback_condition_app]
            exact app_of_mem 0 (hv s) e₁)
          rw [key s y e₁ w (h.trans hw.symm), key s' y' e₂ w (h'.trans hw.symm)]
      · exact key s y (hg.mem_of_eq (by
          rw [← pullback_condition_app, h, ← h', pullback_condition_app]
          rfl)) y' (h.trans h'.symm) _
      · exact (key s' y' (hg.mem_of_eq (by
          rw [← pullback_condition_app, h', ← h, pullback_condition_app]
          rfl)) y (h'.trans h.symm) _).symm
      · rw [strictFiber_ext (h.trans h'.symm)]
  have hTG (s) : pullback.fst p (ℓ s) ▷ M ≫ T = G s := by
    ext n x
    exact hT (.inl ⟨s, x.1, rfl, rfl⟩)
  have hTk : pullback.fst p (SSet.const v) ▷ M ≫ T = k := by
    ext n x
    exact hT (.inr ⟨x.1, rfl, rfl⟩)
  -- Every simplex of `X` lies over an edge `ℓ s` or over `v`.
  have cov {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
      (∃ s y, (pullback.fst p (ℓ s)).app n y = x) ∨
        ∃ y : (strictFiber p v).obj n, (pullback.fst p (SSet.const v)).app n y = x := by
    obtain h | ⟨s, y, h⟩ := hg.exists_eq (p.app n x)
    · exact .inr (exists_strictFiber_eq x h)
    · obtain ⟨y, hy, -⟩ := exists_pullback_eq p (ℓ s) x y h.symm
      exact .inl ⟨s, y, hy⟩
  refine ⟨T, ?_, ?_, fun s ↦ ?_, fun m e he ↦ ?_⟩
  · ext n ⟨x, m⟩
    obtain ⟨s, y, rfl⟩ | ⟨y, rfl⟩ := cov x
    · refine congr(q.app n ($(hTG s).app n (y, m))).trans ?_
      exact congr($(hGq s).app n (y, m))
    · refine congr(q.app n ($(hTk).app n (y, m))).trans (congr($(hkq).app n (y, m)).trans ?_)
      exact (pullback_condition_app p (SSet.const v) y).symm
  · ext n ⟨x, m⟩
    obtain ⟨s, y, rfl⟩ | ⟨y, rfl⟩ := cov x
    · exact congr($(hTG s).app n (y, m.1)).trans congr($(hG₁ s).app n (y, m))
    · exact congr($(hTk).app n (y, m.1)).trans congr($(hk).app n (y, m))
  · rw [← hc₁ s, comp_whiskerRight_assoc, hTG, hG₂]
  · have : InnerFibration q := ((isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq).1
    have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
    have const (h : SSet.yonedaEquiv (e ≫ p) = (SSet.const v : Δ[1] ⟶ L).app _
        (SSet.yonedaEquiv (𝟙 _))) :
        IsCocartesianEdge q (e ≫ lift (𝟙 _) (SSet.const m) ≫ T) := by
      refine isCocartesianEdge_comp_of_comp_eq_const he (s := v) ?_ _
      rw [← SSet.yonedaEquiv_comp, Category.id_comp] at h
      exact SSet.yonedaEquiv.injective h
    obtain h | ⟨s, y, h⟩ := hg.exists_eq (SSet.yonedaEquiv (e ≫ p))
    · exact const h
    have w : e ≫ p = SSet.yonedaEquiv.symm y ≫ ℓ s := by
      rw [SSet.yonedaEquiv_symm_comp, h, Equiv.symm_apply_apply]
    let e' : Δ[1] ⟶ pullback p (ℓ s) := pullback.lift e _ w
    have he' : e' ≫ pullback.fst _ _ = e := pullback.lift_fst _ _ _
    have he'' : e' ≫ pullback.snd _ _ = SSet.yonedaEquiv.symm y := pullback.lift_snd _ _ _
    by_cases h₁ : stdSimplex.obj₀Equiv ((pullback.snd p (ℓ s)).app _
      (e'.app _ (stdSimplex.obj₀Equiv.symm 1))) = 1
    · have := hG s m e' (by rwa [he']) h₁
      rw [← hTG] at this
      rw [← he']
      exact this
    · refine const (h.symm.trans (app_of_mem 0 (hv s) ((stdSimplex.mem_face_iff _ _).2 fun i ↦
        Finset.mem_singleton.2 ?_)))
      have h₂ : y 1 = 0 := by
        have := (yonedaEquiv_apply (e' ≫ pullback.snd _ _) 1).symm
        have h₃ : y 1 ≠ 1 := fun h' ↦ h₁ (this.trans (by
          rwa [he'', Equiv.apply_symm_apply]))
        generalize y 1 = a at h₃
        revert a
        decide
      exact Fin.le_zero_iff.1 ((stdSimplex.monotone_apply y (Fin.le_last i)).trans h₂.le)

end HigherAlgebra.Fibrations
