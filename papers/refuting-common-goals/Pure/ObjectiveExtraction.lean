import Pure.ObjectiveRate

/-! Every finite request can be imposed with arbitrarily small exponent
loss. A cofinal ultrafilter then satisfies all the scale constraints. -/
namespace ObjectiveTransport.Triple.CPZProof
open Filter Topology Real Finset
noncomputable section
variable {dim : ℕ} [NeZero dim]

def bits (x : ℝ) := ⌊x/log 2⌋₊ + 1

def price (dim n : ℕ) (x : ℝ) : ℝ := (30^(2*dim+1))^2*128^(2*dim+1)*lossFactor n (bits x)

theorem enough_bits {n : ℕ} (hn : 0 < n) : n < 2^(bits (log n)) := by
  have p : 0 < log 2 := log_pos (by norm_num)
  have h := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (log n/log 2))
  suffices t : (n:ℝ) < 2^(bits (log n)) by exact_mod_cast t
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,bits]; push_cast; exact h

theorem price_bound (dim n : ℕ) (d ε : ℝ) (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ x in atTop, log (price dim n x) / (x/d) ≤ ε := by
  let C := ((30:ℝ)^(2*dim+1))^2*128^(2*dim+1)*(4*(n+1:ℝ))
  let K := 1/log 2+2
  have pc : 0 < C := by unfold C; positivity
  have p : 0 < log 2 := log_pos (by norm_num)
  have pk : 0 < K := by unfold K; positivity
  have l : Tendsto (fun x : ℝ => ((log C+n*log K)/x + n*(log x/x))*d) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := log C+n*log K) |>.div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).add
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (n:ℝ))).mul_const d
  filter_upwards [eventually_ge_atTop (1:ℝ),l.eventually (gt_mem_nhds he)] with x lx small
  have px : 0 < x := by linarith
  have b : (bits x:ℝ)+1 ≤ K*x := by
    unfold bits K; push_cast; rw [add_mul,div_mul_eq_mul_div,one_mul]
    linarith [Nat.floor_le (div_nonneg px.le p.le)]
  have price_eq : price dim n x = C*((bits x:ℝ)+1)^n := by unfold price C lossFactor; push_cast; ring
  rw [price_eq,log_mul pc.ne' (by positivity),log_pow]
  have u := mul_le_mul_of_nonneg_left (log_le_log (by positivity) b) (Nat.cast_nonneg (α := ℝ) n)
  rw [log_mul pk.ne' px.ne'] at u
  apply le_trans _ small.le
  rw [div_div_eq_mul_div]; field_simp; linarith

abbrev Request := Finset (ℝ × ℝ × ℝ) × ℝ

def Realizes (d : ℝ) (r : Request) (i : Sample dim) :=
  r.2 ≤ i.R ∧ 1 ≤ i.H ∧ log i.H / i.R ≤ (max r.2 1)⁻¹ ∧
  d - (max r.2 1)⁻¹ ≤ log i.S.card / i.R ∧ log i.S.card / i.R ≤ d ∧
  ∀ x y z, (x,y,z) ∈ r.1 → D x y z → i.rich x y z

def Supply (P : Finset (Flag dim) → ℝ → ℝ → Prop) (d : ℝ) :=
  ∀ A ε : ℝ, 0 < ε → ∃ S : Finset (Flag dim), S.Nonempty ∧ (∀ p ∈ S, p.unit) ∧ A ≤ log S.card ∧
    ∃ C : ℝ, 1 ≤ C ∧ log C ≤ ε * (log S.card / d) ∧ P S (rad (log S.card / d) 1) C

variable {P : Finset (Flag dim) → ℝ → ℝ → Prop}

def Hereditary (P : Finset (Flag dim) → ℝ → ℝ → Prop) :=
  ∀ {S T : Finset (Flag dim)} {δ C H : ℝ}, P S δ C → 0 < δ → T ⊆ S → 0 ≤ C → C ≤ H → P T δ H

theorem Supply.realize {d : ℝ} (w : Supply P d) (subP : Hereditary P) (hd : 0 < d) (r : Request) :
    ∃ i : Sample dim, Realizes d r i ∧ P i.S (rad i.R 1) i.H := by
  let n := Fintype.card r.1
  have p : 0 < max r.2 1 := zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (price_bound dim n d _ hd (inv_pos.mpr p))
  obtain ⟨S,ne,unit,size,C,oneC,smallC,iso⟩ := w (max A (max r.2 1*d)) _ (inv_pos.mpr p)
  let x := log S.card
  have xs : max r.2 1*d ≤ x := (le_max_right ..).trans size
  have px := (mul_pos p hd).trans_le xs
  let R := x/d
  let B := lossFactor n (bits x)
  let H := price dim n x
  have hR : 0 < R := div_pos px hd
  have pb : 0 < B := by unfold B lossFactor; positivity
  have bh : (B:ℝ) ≤ H := le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num)))
  have oh : 1 ≤ H := le_trans (by exact_mod_cast pb : (1:ℝ) ≤ B) bh
  let f (j : r.1) := fine (k := dim) (rad R j.val.1) (rad R j.val.2.2) (rad R j.val.2.1)
  obtain ⟨T,sub,cap,even⟩ := uniform S f (bits x) (enough_bits (card_pos.mpr ne))
  have nt : T.Nonempty := by
    by_contra! h; rw [h,card_empty,mul_zero] at cap; exact (card_pos.mpr ne).not_ge cap
  let i : Sample dim := ⟨R,max H C,T,hR,nt,fun p hp => unit p (sub hp),oh.trans (le_max_left ..)⟩
  have loss : log H/R ≤ (max r.2 1)⁻¹ := hA x ((le_max_left ..).trans size)
  have et : (0:ℝ)<T.card := by exact_mod_cast card_pos.mpr nt
  have es : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr ne
  have eq : log S.card/R = d := by change x/(x/d) = d; field_simp
  refine ⟨i,⟨((le_max_left ..).trans ((le_div_iff₀ hd).mpr xs)),i.one,?_,?_,?_,?_⟩,subP iso (rad_pos ..) sub (zero_le_one.trans oneC) (le_max_right ..)⟩
  · change log (max H C) / R ≤ _
    rcases max_choice H C with e|e
    · rwa [e]
    · rw [e]; exact (div_le_iff₀ hR).mpr smallC
  · have t : (S.card:ℝ) ≤ H*T.card := le_trans (by exact_mod_cast cap : (S.card:ℝ) ≤ B*T.card)
      (mul_le_mul_of_nonneg_right bh et.le)
    have g := div_le_div_of_nonneg_right (log_le_log es t) hR.le
    rw [log_mul (by linarith) et.ne',add_div,eq] at g
    change d - _ ≤ log T.card/R; linarith
  · change log T.card/R ≤ d; exact (div_le_div_of_nonneg_right
      (log_le_log et (by exact_mod_cast card_le_card sub)) hR.le).trans eq.le
  · intro a b c mem h q hq
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left H C) (Nat.cast_nonneg _))
    refine rich_of_uniform (Nat.cast_nonneg B) (rad_valid hR h.2.2.2.2.2.2) ?_ q hq
    intro p hp q hq; exact_mod_cast even ⟨(a,b,c),mem⟩ p hp q hq

theorem Supply.large {d : ℝ} (w : Supply P d) (subP : Hereditary P) (hd : 0 < d) :
    ∃ F : Net dim, Large F d ∧ ∀ᶠ i in along F, P i.S (rad i.R 1) i.H := by
  choose i hi prop using w.realize subP hd
  let U : Ultrafilter Request := Ultrafilter.of atTop
  let F := U.map i
  have ul : (U : Filter Request) ≤ atTop := Ultrafilter.of_le _
  have snd : Tendsto (fun r : Request => r.2) (U : Filter Request) atTop := by
    apply tendsto_atTop.mpr; intro A
    filter_upwards [(eventually_ge_atTop ((∅,A) : Request)).filter_mono ul] with r hr using hr.2
  have err := tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun r : Request => le_max_left r.2 1) snd)
  have map : along F = Filter.map i (U : Filter Request) := Ultrafilter.coe_map i U
  refine ⟨F,⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩,?_⟩
  · rw [map,tendsto_map'_iff]; exact tendsto_atTop_mono (fun r => (hi r).1) snd
  · rw [map,eventually_map]; exact Eventually.of_forall (fun r => zero_lt_one.trans_le (hi r).2.1)
  · rw [map,tendsto_map'_iff]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds err
      (Eventually.of_forall (fun r => div_nonneg (log_nonneg (hi r).2.1) (i r).pos.le))
      (Eventually.of_forall (fun r => (hi r).2.2.1))
  · exact Eventually.of_forall (fun i => Nat.cast_pos.mpr (card_pos.mpr i.ne))
  · rw [map,tendsto_map'_iff]
    have low := tendsto_const_nhds (x := d) |>.sub err; rw [sub_zero] at low
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
      (Eventually.of_forall (fun r => (hi r).2.2.2.1))
      (Eventually.of_forall (fun r => (hi r).2.2.2.2.1))
  · intro x y z h; rw [map,eventually_map]
    filter_upwards [(eventually_ge_atTop (({(x,y,z)},0) : Request)).filter_mono ul] with r hr
    exact (hi r).2.2.2.2.2 x y z (hr.1 (mem_singleton_self _)) h

  · rw [map,eventually_map]; exact Eventually.of_forall prop

theorem WideSparse.large {d : ℝ} (w : WideSparse dim d) (hd : 0 < d) :
    ∃ F : Net dim, Large F d ∧ ∀ᶠ i in along F, Sparse i.S (rad i.R 1) i.H :=
  Supply.large (P := Sparse) w (fun h => h.mono) hd

#print axioms Supply.large
end
end ObjectiveTransport.Triple.CPZProof
