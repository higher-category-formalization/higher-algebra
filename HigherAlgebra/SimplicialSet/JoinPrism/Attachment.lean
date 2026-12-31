module

public import HigherAlgebra.SimplicialSet.JoinPrism.Filtration
public import HigherAlgebra.SimplicialSet.JoinPrism.Matching
import HigherToposTheory.Chapter2.PrismEdgeAndAttachment

/-!
# Attaching the cells of a joined prism

In Higher Algebra, Proposition B.1.9, the parameter simplex is cut at a
height `i`. The cell has two parameter blocks meeting at this height.
To determine which of its simplices have already been attached, we test
which heights are missing from the two blocks.

For a positive suffix length the preimage of the old stage is a joined
horn union. This extends the lift up to the final cut by inner anodyneness.
For a suffix of length zero only the left matching face remains. This
includes both the part over `U` and the boundary of the prefix simplex.
-/

open CategoryTheory MonoidalCategory Opposite SSet
open HigherToposTheory (simplicialJoin simplicialJoinInl simplicialJoinInr simplicialJoinBifunctor
  simplicialJoin_vertex_mem_range)
open HigherToposTheory.SimplicialPrisms (isPushout_attachOfPreimage)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.SimplicialSet.JoinPrism

section Coordinates

variable {A D : SSet.{u}} {i r n : ℕ}
  (z : (simplicialJoin (A ⊗ Δ[i]) (D ⊗ Δ[r])) _⦋n⦌)

local notation "Z" => NatTrans.app (cell A D i r) (op ⦋n⦌) z
local notation "J" => simplicialJoin (A ⊗ Δ[i]) (D ⊗ Δ[r])
local notation "L" => simplicialJoinInl (A ⊗ Δ[i]) (D ⊗ Δ[r])
local notation "R" => simplicialJoinInr (A ⊗ Δ[i]) (D ⊗ Δ[r])

private theorem left_value (v : ⦋0⦌ ⟶ ⦋n⦌) (y : (A ⊗ Δ[i]) _⦋0⦌)
    (h : (J).map v.op z = (L).app (op ⦋0⦌) y) :
    ((Z).2 (v.toOrderHom 0)).val = (stdSimplex.obj₀Equiv y.2).val ∧
    (simplicialJoin A D).map v.op (Z).1 ∈ Set.range ((simplicialJoinInl A D).app (op ⦋0⦌)) := by
  have e := (cell A D i r).naturality_apply v.op z
  rw [h, ← NatTrans.comp_app_apply, inl_cell] at e
  rw [← show _ = ((Z).2 (v.toOrderHom 0)).val from
    congrArg (fun w => (stdSimplex.obj₀Equiv w.2).val) e, ← show _ =
      (simplicialJoin A D).map v.op (Z).1 from congrArg (fun w => w.1) e]
  exact ⟨prefix_val i r _, ⟨y.1, rfl⟩⟩

private theorem right_value (v : ⦋0⦌ ⟶ ⦋n⦌) (y : (D ⊗ Δ[r]) _⦋0⦌)
    (h : (J).map v.op z = (R).app (op ⦋0⦌) y) :
    ((Z).2 (v.toOrderHom 0)).val = i + (stdSimplex.obj₀Equiv y.2).val ∧
    (simplicialJoin A D).map v.op (Z).1 ∈ Set.range ((simplicialJoinInr A D).app (op ⦋0⦌)) := by
  have e := (cell A D i r).naturality_apply v.op z
  rw [h, ← NatTrans.comp_app_apply, inr_cell] at e
  rw [← show _ = ((Z).2 (v.toOrderHom 0)).val from
    congrArg (fun w => (stdSimplex.obj₀Equiv w.2).val) e, ← show _ =
      (simplicialJoin A D).map v.op (Z).1 from congrArg (fun w => w.1) e]
  exact ⟨suffix_val i r _, ⟨y.1, rfl⟩⟩

private theorem before_of_left {k : ℕ}
    (h : ∀ (v : ⦋0⦌ ⟶ ⦋n⦌) (y : (A ⊗ Δ[i]) _⦋0⦌),
      (J).map v.op z = (L).app (op ⦋0⦌) y → (stdSimplex.obj₀Equiv y.2).val < k) :
    Z ∈ (before A D (i+r) k).obj (op ⦋n⦌) := by
  intro v hv
  change ((Z).2 (v.toOrderHom 0)).val < k
  rcases simplicialJoin_vertex_mem_range _ _ ((J).map v.op z) with ⟨x,hx⟩ | ⟨y,hy⟩
  · rw [(left_value z v x hx.symm).1]
    exact h v x hx.symm
  · obtain ⟨w,hw⟩ := (right_value z v y hy.symm).2
    obtain ⟨a,ha⟩ := hv
    exact (disjoint a w (ha.trans hw.symm)).elim

/-- The next stage is obtained by adjoining exactly one cell. -/
public theorem stage_succ (U : A.Subcomplex) (D : SSet.{u}) (i r : ℕ) :
    stage U D (i+r) (i+1) = stage U D (i+r) i ⊔ Subcomplex.range (cell A D i r) := by
  refine le_antisymm (stage_le_sup_range U D i r)
    (sup_le (increasing U D _ (Nat.le_succ i)) ?_)
  rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
  exact Or.inr (before_of_left x (fun _ _ _ => Fin.isLt _))

/-- The shared height counts as missing on the left if all left vertices
lie strictly below the cut. A missing height on the right must be positive. -/
private theorem missing_iff :
    ((Z).2 ∈ (boundary (i+r)).obj (op ⦋n⦌) ∨
      Z ∈ (before A D (i+r) i).obj (op ⦋n⦌)) ↔
    (∃ t : Fin (i+1), ∀ (v : ⦋0⦌ ⟶ ⦋n⦌) (y : (A ⊗ Δ[i]) _⦋0⦌),
      (J).map v.op z = (L).app (op ⦋0⦌) y → stdSimplex.obj₀Equiv y.2 ≠ t) ∨
    (∃ t : Fin (r+1), t ≠ 0 ∧ ∀ (v : ⦋0⦌ ⟶ ⦋n⦌) (y : (D ⊗ Δ[r]) _⦋0⦌),
      (J).map v.op z = (R).app (op ⦋0⦌) y → stdSimplex.obj₀Equiv y.2 ≠ t) := by
  rw [mem_boundary_iff_notMem_range]
  constructor
  · rintro (⟨t,ht⟩ | h)
    · by_cases e : t.val ≤ i
      · refine Or.inl ⟨⟨t.val, by omega⟩, fun v y hy he => ht ⟨v.toOrderHom 0, ?_⟩⟩
        exact Fin.ext ((left_value z v y hy).1.trans (congrArg Fin.val he))
      · refine Or.inr ⟨⟨t.val - i, by omega⟩, Fin.ne_of_val_ne (show t.val - i ≠ 0 by omega), fun v y hy he => ht ⟨v.toOrderHom 0, ?_⟩⟩
        apply Fin.ext
        rw [(right_value z v y hy).1, he]
        dsimp
        omega
    · refine Or.inl ⟨Fin.last i, ?_⟩
      intro v y hy he
      obtain ⟨hv, hv'⟩ := left_value z v y hy
      have lt : ((Z).2 (v.toOrderHom 0)).val < i := h v hv'
      rw [hv, he, Fin.val_last] at lt
      exact Nat.lt_irrefl _ lt
  · rintro (⟨t,h⟩ | ⟨t,ht,h⟩)
    · by_cases e : t.val = i
      · right
        apply before_of_left
        intro v y hy
        have := h v y hy
        omega
      · left
        refine ⟨⟨t.val, by omega⟩, ?_⟩
        rintro ⟨k,hk⟩
        let v := SimplexCategory.const ⦋0⦌ ⦋n⦌ k
        have eq : ((Z).2 (v.toOrderHom 0)).val = t.val := congrArg Fin.val hk
        rcases simplicialJoin_vertex_mem_range _ _ ((J).map v.op z) with ⟨x,hx⟩ | ⟨y,hy⟩
        · exact h v x hx.symm (Fin.ext ((left_value z v x hx.symm).1.symm.trans eq))
        · rw [(right_value z v y hy.symm).1] at eq
          omega
    · left
      have pos : 0 < t.val := Fin.pos_iff_ne_zero.mpr ht
      refine ⟨⟨i+t.val, by omega⟩, ?_⟩
      rintro ⟨k,hk⟩
      let v := SimplexCategory.const ⦋0⦌ ⦋n⦌ k
      have eq : ((Z).2 (v.toOrderHom 0)).val = i+t.val := congrArg Fin.val hk
      rcases simplicialJoin_vertex_mem_range _ _ ((J).map v.op z) with ⟨x,hx⟩ | ⟨y,hy⟩
      · rw [(left_value z v x hx.symm).1] at eq
        omega
      · rw [(right_value z v y hy.symm).1] at eq
        exact h v y hy.symm (Fin.ext (Nat.add_left_cancel eq))

end Coordinates

section Intersection

variable {A : SSet.{u}} (U : A.Subcomplex) (D : SSet.{u}) (i r : ℕ)

private theorem previous {n : ℕ} (z : (simplicialJoin (A ⊗ Δ[i]) (D ⊗ Δ[r])) _⦋n⦌) :
    z ∈ ((stage U D (i+r) i).preimage (cell A D i r)).obj (op ⦋n⦌) ↔
    z ∈ Set.range ((simplicialJoinBifunctor.map (edge U i ×ₘ 𝟙 (D ⊗ Δ[r]))).app (op ⦋n⦌)) ∨
    ∃ t : Fin (r+1), t ≠ 0 ∧ ∀ (v : ⦋0⦌ ⟶ ⦋n⦌) (y : (D ⊗ Δ[r]) _⦋0⦌),
      (simplicialJoin (A ⊗ Δ[i]) (D ⊗ Δ[r])).map v.op z =
        (HigherToposTheory.simplicialJoinInr _ _).app (op ⦋0⦌) y →
      stdSimplex.obj₀Equiv y.2 ≠ t := by
  let x := (cell A D i r).app (op ⦋n⦌) z
  change x ∈ (boundaryPart U D (i+r)).obj _ ∨ x ∈ (before A D (i+r) i).obj _ ↔ _
  refine (or_congr (Subcomplex.mem_unionProd_iff _ _ x) Iff.rfl).trans ?_
  refine (or_congr or_comm Iff.rfl).trans ?_
  have left := join_edge_iff U D i r z
  change _ ↔ (x.1 ∈ Set.range ((simplicialJoinBifunctor.map (U.ι ×ₘ 𝟙 D)).app _)) ∨ _ at left
  rw [or_assoc, left, or_assoc]
  exact or_congr Iff.rfl (missing_iff z)

/-- Before the last cut the old part consists of the two joined faces. -/
public theorem preimage_succ :
    (stage U D (i+(r+1)) i).preimage (cell A D i (r+1)) = hornUnion U D i r := by
  ext ⟨⟨n⟩⟩ z
  exact (previous U D i (r+1) z).trans (or_congr Iff.rfl (join_side_iff z).symm)

/-- At the last cut there are no positive heights on the right. -/
public theorem preimage_last :
    (stage U D i i).preimage (cell A D i 0) =
      Subcomplex.range (simplicialJoinBifunctor.map (edge U i ×ₘ 𝟙 (D ⊗ Δ[0]))) := by
  ext ⟨⟨n⟩⟩ z
  refine (previous U D i 0 z).trans (or_iff_left ?_)
  rintro ⟨t, ht, -⟩
  exact ht (Subsingleton.elim (α := Fin 1) _ _)

end Intersection

section Extension

variable {A X Y W S : SSet.{u}}

private theorem epi_lift {T : SSet.{u}} (j : T ⟶ Y) (H : Y.Subcomplex)
    (e : H = Subcomplex.range j) : Epi (H.lift j e.ge) := by
  subst H
  exact inferInstanceAs (Epi (Subcomplex.toRange j))

/-- Attach a monic cell over the given base map. It suffices to solve the
extension problem for any presentation of the matching subcomplex as a range. -/
public theorem attach {T : SSet.{u}} (U V : X.Subcomplex) (f : Y ⟶ X) [Mono f]
    (hv : V = U ⊔ Subcomplex.range f) (j : T ⟶ Y)
    (e : U.preimage f = Subcomplex.range j)
    (p : W ⟶ S) (q : X ⟶ S) (a : (U : SSet.{u}) ⟶ W) (ha : a ≫ p = U.ι ≫ q)
    (fill : ∀ t : T ⟶ (U : SSet.{u}), t ≫ U.ι = j ≫ f →
      (t ≫ a) ≫ p = j ≫ f ≫ q → ∃ b, j ≫ b = t ≫ a ∧ b ≫ p = f ≫ q) :
    ∃ c : (V : SSet.{u}) ⟶ W, Subcomplex.homOfLE (show U ≤ V from hv.symm ▸ le_sup_left) ≫ c = a ∧
      c ≫ p = V.ι ≫ q := by
  let g := (U.preimage f).lift j e.ge
  have hg : g ≫ (U.preimage f).ι = j := Subcomplex.lift_ι _ _
  have : Epi g := epi_lift j _ e
  let t := g ≫ U.fromPreimage f
  have ht : t ≫ U.ι = j ≫ f := by
    dsimp only [t]
    rw [Category.assoc, Subcomplex.fromPreimage_ι, ← Category.assoc, hg]
  obtain ⟨b,ba,bp⟩ := fill t ht (by rw [Category.assoc, ha, ← Category.assoc, ht, Category.assoc])
  have ok : U.fromPreimage f ≫ a = (U.preimage f).ι ≫ b := by
    apply (cancel_epi g).mp
    rw [← Category.assoc, ← Category.assoc, hg, ba]
  have pre : Subcomplex.range ((U.preimage f).ι ≫ f) ≤ U := by
    simp [Subcomplex.range_comp]
  have sq := isPushout_attachOfPreimage f hv.symm rfl pre
    (hv.symm ▸ le_sup_right) (hv.symm ▸ le_sup_left)
  let c := sq.desc b a ok.symm
  have ca : Subcomplex.homOfLE (show U ≤ V from hv.symm ▸ le_sup_left) ≫ c = a :=
    sq.inr_desc _ _ _
  have cb : V.lift f (hv.symm ▸ le_sup_right) ≫ c = b := sq.inl_desc _ _ _
  refine ⟨c, ca, sq.hom_ext ?_ ?_⟩
  · rw [← Category.assoc, cb, bp, ← Category.assoc, Subcomplex.lift_ι]
  · rw [← Category.assoc, ca, ha, ← Category.assoc, Subcomplex.homOfLE_ι]

variable (U : A.Subcomplex) (D : SSet.{u}) (p : W ⟶ S) [InnerFibration p]

private theorem extend_step (i r : ℕ)
    (q : simplicialJoin A D ⊗ Δ[i+(r+1)] ⟶ S)
    (a : (stage U D (i+(r+1)) i : SSet.{u}) ⟶ W)
    (ha : a ≫ p = (stage U D (i+(r+1)) i).ι ≫ q) :
    ∃ b : (stage U D (i+(r+1)) (i+1) : SSet.{u}) ⟶ W,
      Subcomplex.homOfLE (increasing U D _ (Nat.le_succ i)) ≫ b = a ∧
      b ≫ p = (stage U D (i+(r+1)) (i+1)).ι ≫ q := by
  apply attach _ _ _ (stage_succ U D i (r+1)) (hornUnion U D i r).ι _ p q a ha
  · intro t _ ht
    exact extend_hornUnion U D i r p _ _ ht
  · rw [preimage_succ]
    simp

/-- The prescribed boundary stays fixed throughout the filtration. -/
public theorem boundary_le (m k : ℕ) : boundaryPart U D m ≤ stage U D m k := le_sup_left

/-- The inner fibration condition suffices up to any cut before the last cell. -/
public theorem extend_to_cut (m : ℕ) (q : simplicialJoin A D ⊗ Δ[m] ⟶ S)
    (a : (boundaryPart U D m : SSet.{u}) ⟶ W)
    (ha : a ≫ p = (boundaryPart U D m).ι ≫ q) (k : ℕ) (hk : k ≤ m) :
    ∃ c : (stage U D m k : SSet.{u}) ⟶ W,
      Subcomplex.homOfLE (boundary_le U D m k) ≫ c = a ∧ c ≫ p = (stage U D m k).ι ≫ q := by
  induction k with
  | zero =>
    have e : stage U D m 0 ≤ boundaryPart U D m := (start U D m).le
    refine ⟨Subcomplex.homOfLE e ≫ a, ?_, ?_⟩
    · rw [← Category.assoc, Subcomplex.homOfLE_comp, Subcomplex.homOfLE_refl, Category.id_comp]
    · rw [Category.assoc, ha, ← Category.assoc, Subcomplex.homOfLE_ι]
  | succ k ih =>
    obtain ⟨c, hc, hp⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_assoc, Nat.add_comm 1] at hr
    subst m
    obtain ⟨b,hb,bp⟩ := extend_step U D p k r q c hp
    refine ⟨b, ?_, bp⟩
    rw [← hc, ← hb, ← Category.assoc, Subcomplex.homOfLE_comp]

end Extension

end HigherAlgebra.SimplicialSet.JoinPrism
