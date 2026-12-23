import Approx.Clip
import Approx.Mode

/-!
# An antipodal obstruction for top-k regret

Clipping an antipodal pair in a moment kernel makes each optimal list
consist entirely of maximum atoms. The lists cannot share more than k
supported labels between them. Multiply each regret by its support size.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.Slate
open Targets Targets.Sphere Signs

variable {Y X E : Type*} [Fintype Y] [Fintype X] {k m : ℕ} {ε : ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def gain (Y : Type*) (k : ℕ) (a : ListK Y k) : Vector Y →ₗ[ℝ] ℝ :=
  ∑ i ∈ a.val, LinearMap.proj i

omit [Fintype Y] in
theorem value (a : ListK Y k) (v : Vector Y) : gain Y k a v = ∑ i ∈ a.val, v i := by
  simp [gain,LinearMap.sum_apply]

theorem missed (e : X ↪ Y) {p : Law X} (hc : crown p k) {a : ListK Y k}
    (ha : a ∈ near (gain Y k) ε (push e p).val) (hε : 0 ≤ ε) :
    (k:ℝ) ≤ #(a.val ∩ (supp p).map e) + #(supp p)*ε := by
  obtain ⟨b,t,ht,hp,hb⟩ := hc
  let U := a.val ∩ (supp p).map e
  have hs : 1 ≤ #(supp p)*t := by
    have h := sum_le_card_nsmul (supp p) p.val t (fun i _ => hp i)
    rw [nsmul_eq_mul,supp,sum_filter_of_ne (fun i _ hi =>
      (p.property.1 i).lt_of_ne (Ne.symm hi)),p.property.2] at h
    exact h
  have ht' : gain Y k a (push e p).val ≤ #U*t := by
    rw [value,← sum_subset (show U ⊆ a.val from inter_subset_left)]
    · rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun j hj => ?_
      obtain ⟨i,_,rfl⟩ := mem_map.mp (mem_inter.mp hj).2
      rw [push_val]; apply hp
    intro j hj hn
    refine le_antisymm (le_of_not_gt fun h => ?_) ((push e p).property.1 j)
    obtain ⟨i,rfl,hi⟩ := push_supp e p h
    exact hn (mem_inter.mpr ⟨hj,mem_map.mpr ⟨i,hi,rfl⟩⟩)
  let c : ListK Y k := ⟨b.val.map e,(card_map _).trans b.property⟩
  have he : gain Y k c (push e p).val = k*t := by
    rw [value,show c.val = b.val.map e from rfl,sum_map]
    simp only [push_val]
    rw [sum_congr rfl hb,sum_const,b.property,nsmul_eq_mul]
  change (k:ℝ) ≤ #U + _
  apply le_of_mul_le_mul_right _ ht
  linarith [ha c,mul_le_mul_of_nonneg_left hs hε]

theorem apart_crowns (e : X ↪ Y) {p q : Law X} (hp : crown p k) (hq : crown q k)
    (hd : Disjoint (supp p) (supp q)) (hε : 0 ≤ ε) (ht : (Fintype.card X:ℝ)*ε < k) :
    Disjoint (near (gain Y k) ε (push e p).val) (near (gain Y k) ε (push e q).val) := by
  apply Set.disjoint_left.mpr
  intro a ha hb
  have h₁ := missed e hp ha hε
  have h₂ := missed e hq hb hε
  have hm : Disjoint (a.val ∩ (supp p).map e) (a.val ∩ (supp q).map e) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨r,hr,rfl⟩ := mem_map.mp (mem_inter.mp hi).2
    obtain ⟨s,hs,he⟩ := mem_map.mp (mem_inter.mp hj).2
    exact disjoint_left.mp hd hr (e.injective he ▸ hs)
  have hn : ((#(supp p) : ℝ) + #(supp q)) ≤ Fintype.card X := by
    exact_mod_cast (card_union_of_disjoint hd).symm.trans_le (card_le_univ _)
  have hk : (#(a.val ∩ (supp p).map e):ℝ) + #(a.val ∩ (supp q).map e) ≤ k := by
    exact_mod_cast (card_union_of_disjoint hm).symm.trans_le ((card_le_card
      (union_subset (inter_subset_left) (inter_subset_left))).trans_eq a.property)
  linarith [mul_le_mul_of_nonneg_right hn hε]

theorem lower_face (e : X ↪ Y) (hk : k+1 ≤ Fintype.card X) (hε : 0 ≤ ε)
    (ht : (Fintype.card X:ℝ)*ε < k+1)
    (h : Via obs (fun p => near (gain Y (k+1)) ε p.val) E) :
    Fintype.card X ≤ finrank ℝ E + (2*k+1) := by
  let _ : Nonempty (ListK X (k+1)) := Signs.nonempty hk
  have ht' : (Fintype.card X:ℝ)*ε < ((k+1:ℕ):ℝ) := by simpa
  have hh := simplex (top (Y := X) (k := k)) top_cont
    (fun x => apart_crowns e (crowned x) (crowned (-x)) (Signs.disjoint x) hε ht')
    (face (G := fun p => near (gain Y (k+1)) ε p.val) e h)
  exact (price X k).trans (Nat.add_le_add_right hh _)

theorem lower [Nonempty (ListK Y (k+1))] (hm : m ≤ Fintype.card Y) (hε : 0 ≤ ε)
    (ht : (m:ℝ)*ε < k+1) : m ≤ dim (gain Y (k+1)) hε + (2*k+1) := by
  by_cases h : k+1 ≤ m
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin m) ≤ _ by simpa using hm)
    simpa only [dim_coord,Fintype.card_fin] using lower_face e (by simpa using h) hε
      (by simpa using ht) (via (spec (gain Y (k+1)) hε))
  omega

end ConvexReports.Approx.Slate
