import Pure.UniversalPrior.HiddenHorizon

/-! A fixed target set gives a uniform finite-horizon lower name. Iterate
the transition matrix backwards, so no layer of words gets materialized. -/
namespace UniversalPrior.Hidden
open Primrec Weak Filter Finset
open scoped Topology Classical
variable {S : Type} [Fintype S] [Primcodable S] (c : ℕ → Chain S)

private theorem approx_sum {I : Type} {a : I → ℕ → Q} {x : I → ℝ} (F : Finset I)
    (h : ∀ i, Approx (a i) (x i)) {q : ℕ → Q} (e : ∀ j, val (q j) = ∑ i ∈ F, val (a i j)) :
    Approx q (∑ i ∈ F, x i) := by
  simp only [Approx,e]
  exact ⟨fun n => sum_le_sum fun t _ => (h t).1 n,tendsto_finsetSum _ fun t _ => (h t).2⟩

private theorem approx_prod {a b : ℕ → Q} {x y : ℝ} (ha : Approx a x) (hb : Approx b y) :
    Approx (fun n => qmul (a n) (b n)) (x*y) := by
  simp only [Approx,val_qmul]
  exact ⟨fun n => mul_le_mul (ha.1 n) (hb.1 n) (val_nonneg _) ((val_nonneg _).trans (ha.1 n)),ha.2.mul hb.2⟩

theorem occupancy_lower (hi : Lower (fun z : ℕ × S => (c z.1).initial z.2))
    (he : Lower (fun z : ℕ × S × Bool × S => (c z.1).step z.2.1 z.2.2.1 z.2.2.2)) (F : Finset S) :
    Lower (fun z : ℕ × ℕ => ∑ x ∈ (layerWords z.2).toFinset, ∑ t ∈ F, flow (c z.1) x t) := by
  obtain ⟨a,ha,ea⟩ := Oracle.lower_sequence hi
  obtain ⟨b,hb,eb⟩ := Oracle.lower_sequence he
  let Z := (ℕ × ℕ) × V S × S
  have term (p : Bool × S) : Primrec (fun z : Z => qmul (b ((z.1.1,z.2.2,p),z.1.2)) (get z.2.1 p.2)) :=
    prim_qmul.comp (hb.comp (((fst.comp fst).pair ((snd.comp snd).pair (const p))).pair (snd.comp fst)))
      ((prim_get _).comp (fst.comp snd))
  obtain ⟨sum,hs,es⟩ := plus term (univ ×ˢ univ)
  let start := vec (fun s => if s ∈ F then (1,0) else (0,0))
  let move (p : ℕ × ℕ) (v : V S) := vec (fun s => sum (p,v,s))
  let run (p : ℕ × ℕ) (n : ℕ) := Nat.rec (motive := fun _ => V S) start (fun _ v => move p v) n
  have hr : Primrec₂ run := nat_rec (g := fun p t => move p t.2) (const start)
    (prim_vec fun s => hs.comp (fst.pair ((snd.comp snd).pair (const s))))
  let m (i n : ℕ) (s : S) := ∑ x ∈ (layerWords n).toFinset, ∑ t ∈ F, kernel (c i) s x t
  have ok (i n : ℕ) (s : S) : Approx (fun j => get (run (i,j) n) s) (m i n s) := by
    induction n generalizing s with
    | zero =>
      have e : (layerWords 0).toFinset = {[]} := by ext; simp [in_layerWords]
      by_cases h : s ∈ F <;> simp [m,e,kernel,run,start,Approx,h,val]
    | succ n ih =>
      have e : m i (n+1) s = ∑ p ∈ (univ : Finset Bool) ×ˢ (univ : Finset S),
          (c i).step s p.1 p.2 * m i n p.2 := by
        unfold m; rw [layer_next,sum_product]
        refine sum_congr rfl fun d _ => ?_
        simp only [kernel,mul_sum]; rw [sum_comm (s := univ)]
        exact sum_congr rfl fun x _ => sum_comm
      rw [e]
      exact approx_sum _ (fun p => approx_prod (eb (i,s,p)) (ih p.2))
        (fun j => by simp only [run,move,get_vec]; exact es ((i,j),run (i,j) n,s))
  have term' (s : S) : Primrec (fun z : (ℕ × ℕ) × ℕ =>
      qmul (a ((z.1.1,s),z.2)) (get (run (z.1.1,z.2) z.1.2) s)) :=
    prim_qmul.comp (ha.comp (((fst.comp fst).pair (const s)).pair snd))
      ((prim_get _).comp (hr.comp ((fst.comp fst).pair snd) (snd.comp fst)))
  obtain ⟨out,ho,eo⟩ := plus term' univ
  have done (z : ℕ × ℕ) : Approx (fun j => out (z,j))
      (∑ x ∈ (layerWords z.2).toFinset, ∑ t ∈ F, flow (c z.1) x t) := by
    have eq : (∑ x ∈ (layerWords z.2).toFinset, ∑ t ∈ F, flow (c z.1) x t) =
        ∑ s, (c z.1).initial s * m z.1 z.2 s := by
      simp only [flow,m,mul_sum]; rw [sum_comm (s := univ)]
      exact sum_congr rfl fun x _ => sum_comm
    rw [eq]; exact approx_sum _ (fun s => approx_prod (ea (z.1,s)) (ok z.1 z.2 s)) (fun j => eo (z,j))
  exact ⟨out,ho,fun z => (done z).1,fun z _ h => ((done z).2.eventually_const_lt h).exists⟩

#print axioms occupancy_lower
end UniversalPrior.Hidden
