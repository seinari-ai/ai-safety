import Approx.Section

/-! # Transferring ranking gaps to short containment moments -/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx
open Chain Rewards

variable {X : Type*} [DecidableEq X] [Fintype X] {J : Finset ℕ} {u d : ℕ → ℝ}
    {p : Vector (Finset X)} {D : ℝ}

theorem map_gap (a b : Order X) (v : Vector (Finset X)) : mapScore X a v - mapScore X b v =
    ∑ y, v y * (run (AP y) ∅ a.val - run (AP y) ∅ b.val) :=
  gap_run binary_atom AP_increments a b v

theorem dcg_gap (a b : Order X) (v : Vector (Finset X)) :
    binary {1} u (drop d) a v - binary {1} u (drop d) b v =
    ∑ y, v y * (run (DCG u d y) ∅ a.val - run (DCG u d y) ∅ b.val) := by
  refine gap_run (d := d) (V := polynomial {1} u) binary_atom (fun y s i hi => ?_) a b v
  by_cases hy : i ∈ y
  · have hn : i ∉ s ∩ y := fun h => hi (mem_inter.mp h).1
    simp [DCG,hy,polynomial,insert_inter_of_mem hy,card_insert_of_notMem hn,add_mul]
  simp [DCG,hy,polynomial,insert_inter_of_notMem hy]

theorem exact_size (hd : ∀ k, d (k+1) < d k) (hu : ∀ k, u k ≠ 0)
    (hJ : ∀ k ∈ J, k ≤ Fintype.card X) : rank (binary J u (drop d)) (ref X) = count (Fintype.card X) J :=
  score_rank (T := Chain.moments J u) (drop_ne hd) hJ (project_onto.comp (contain_onto hu)) _

def scalar (J : Finset ℕ) (u d : ℕ → ℝ) (p : Vector (Finset X)) (s : Finset X) : ℝ :=
  drop d #s * ∑ t ∈ s.powerset, if #t ∈ J then contain u p t else 0

theorem realize (a : Order X) : binary J u (drop d) a p = walk (scalar J u d p) ∅ a.val := by
  have h (t : Finset X) : fill J t (Chain.moments J u p) = if #t ∈ J then contain u p t else 0 := by
    by_cases ht : #t ∈ J <;> simp [fill,ht,Chain.moments,project]
  simp only [binary,score,LinearMap.comp_apply,gain,eval,terms,LinearMap.smul_apply,
    LinearMap.sum_apply,smul_eq_mul,h]
  rfl

theorem single_scalar (hJ : 0 ∉ J) (hj : 1 ∈ J) (i : X) :
    scalar J u d p {i} = drop d 1 * contain u p {i} := by
  rw [scalar,show ({i} : Finset X) = insert i ∅ by simp,sum_powerset_insert (notMem_empty i)]
  simp [hJ,hj]

theorem single_span (hJ : 0 ∉ J) (hj : 1 ∈ J)
    (h : ∀ a b : Order X, |binary J u (drop d) a p - binary J u (drop d) b p| ≤ D) (i j : X) :
    |drop d 1 * contain u p {i} - drop d 1 * contain u p {j}| ≤ D := by
  simp_rw [realize] at h
  simpa only [insert_empty_eq,single_scalar hJ hj] using adjacent h ∅ i j (notMem_empty _) (notMem_empty _)

theorem pair_scalar {i j : X} (hi : i ≠ j) :
    scalar {1,2} per_hit reciprocal p {i,j} = drop reciprocal 2 *
      (contain per_hit p {i} + contain per_hit p {j} + contain per_hit p {i,j}) := by
  rw [scalar,sum_powerset_insert (show i ∉ ({j} : Finset X) by simp [hi]),
    show ({j} : Finset X) = insert j ∅ by simp,sum_powerset_insert (notMem_empty j),sum_powerset_insert (notMem_empty j)]
  simp [card_pair hi]; left; ring

theorem singles (h : ∀ a b : Order X, |mapScore X a p - mapScore X b p| ≤ D) (i j : X) :
    |contain per_hit p {i} - contain per_hit p {j}| ≤ 2 * D := by
  simpa [one_add_one_eq_two] using inverse_drop (by decide : 0 < 1)
    (single_span (J := {1,2}) (by simp) (by simp) h i j)

theorem pairs (hD : 0 ≤ D) (h : ∀ a b : Order X, |mapScore X a p - mapScore X b p| ≤ D)
    {s t : Finset X} (hs : #s = 2) (ht : #t = 2) :
    |contain per_hit p s - contain per_hit p t| ≤ 16 * D := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hs
  obtain ⟨r,v,hrv,rfl⟩ := card_eq_two.mp ht
  have hw := h
  simp only [mapScore,realize] at hw
  have hl := layer hD hw (hs.trans ht.symm)
  rw [pair_scalar hij,pair_scalar hrv,hs] at hl
  have hi := abs_le.mp (inverse_drop (by decide : 0 < 2) hl)
  norm_num at hi
  have ha := abs_le.mp (singles h i r)
  have hb := abs_le.mp (singles h j v)
  exact abs_le.mpr (by constructor <;> linarith)

variable {Y : Type*} [Fintype Y]

theorem on_face (e : Y ↪ Finset X) (v : Vector Y) (s : Finset X) :
    contain u (inject e v) s = ∑ t, if s ⊆ e t then v t * u #(e t) else 0 := by
  let F := (LinearMap.proj s).comp (contain (X := X) u)
  have he : inject e v = ∑ t, v t • (Pi.single (e t) 1 : Vector (Finset X)) := by
    ext y; simp only [inject_val,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : y = e t <;> simp [h]
  change F _ = _
  rw [he,map_sum]
  simp [F,contain_atom,mul_ite]

end ConvexReports.Approx
