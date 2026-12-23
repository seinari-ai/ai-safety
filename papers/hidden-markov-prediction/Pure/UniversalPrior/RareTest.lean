import Pure.UniversalPrior.Rare
import Pure.UniversalPrior.Source

/-! An effective sequence of tests for repeated overprediction of rare
children. All witnesses are strict offers. No rate of convergence of the
minority probabilities enters this enumeration. -/
namespace UniversalPrior.Rare
open Primrec Finset
open scoped Classical
variable {μ M : Word → ℝ} {t : ℕ}

def size (t j : ℕ) := t * 2^(j+1)

def level (μ M : Word → ℝ) (t j : ℕ) (x : Word) :=
  size t j ≤ visits μ M (1/(size t j : ℝ)) (1/(t:ℝ)) x (x.length + 1)

theorem size_pos (ht : 0 < t) (j : ℕ) : 0 < size t j := Nat.mul_pos ht (by positivity)

theorem prim_size (t : ℕ) : Primrec (size t) := nat_mul.comp (.const t) (prim_pow2.comp succ)

def cmp (a b : ℕ × ℕ) (n m : ℕ) : Prop :=
  ¬ val (qadd (qmul (n,0) a) (qmul (m,0) b)) ≤ val (n,0)

theorem prim_cmp {X : Type} [Primcodable X] {a b : X → ℕ × ℕ} {n m : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hn : Primrec n) (hm : Primrec m) :
    PrimrecPred (fun x => cmp (a x) (b x) (n x) (m x)) :=
  (prim_val_le.comp (prim_qadd.comp (prim_qmul.comp (hn.pair (.const 0)) ha)
    (prim_qmul.comp (hm.pair (.const 0)) hb)) (hn.pair (.const 0))).not

theorem cmp_iff (a b : ℕ × ℕ) (n m : ℕ) :
    cmp a b n m ↔ n < (n:ℝ)*val a + m*val b := by
  simp only [cmp,not_le,val_qadd,val_qmul]; simp [val]

theorem cmp_lower {a b : ℕ → ℕ × ℕ} {u v : ℝ} {n m : ℕ}
    (ha : ∀ i, val (a i) ≤ 1-u) (hb : ∀ i, val (b i) ≤ v)
    (ha' : ∀ q, q < 1-u → ∃ i, q < val (a i)) (hb' : ∀ q, q < v → ∃ i, q < val (b i))
    : (n:ℝ)*u < m*v ↔ ∃ i j, cmp (a i) (b j) n m := by
  have hnr : 0 ≤ (n:ℝ) := by positivity
  have hmr : 0 ≤ (m:ℝ) := by positivity
  constructor
  · intro h
    let d := (m*v-n*u) / (n+m+1 : ℝ)
    have hd : 0 < d := div_pos (sub_pos.mpr h) (by positivity)
    have he : d * (n+m+1 : ℝ) = m*v-n*u := div_mul_cancel₀ _ (by positivity)
    obtain ⟨i,hi⟩ := ha' (1-u-d) (by linarith)
    obtain ⟨j,hj⟩ := hb' (v-d) (by linarith)
    refine ⟨i,j,(cmp_iff ..).mpr ?_⟩
    linarith [mul_le_mul_of_nonneg_left hi.le hnr, mul_le_mul_of_nonneg_left hj.le hmr]
  · rintro ⟨i,j,hc⟩
    linarith [(cmp_iff ..).mp hc,mul_le_mul_of_nonneg_left (ha i) hnr,
      mul_le_mul_of_nonneg_left (hb j) hmr]

theorem re_bad (hμ : Source μ) (hM : Lower M) (ht : 0 < t) :
    REPred (fun z : ℕ × Word => Bad μ M (1/(size t z.1 : ℝ)) (1/(t:ℝ)) z.2) := by
  obtain ⟨A,hA,hAl,hAu⟩ := hμ.upper
  obtain ⟨B,hB,hBl,hBu⟩ := hμ.lower
  obtain ⟨C,hC,hCl,hCu⟩ := hM
  let W := Bool × ℕ × ℕ × ℕ × ℕ
  let X := (ℕ × Word) × ℕ
  let w := fun z : X => (@Encodable.decode W _ z.2).getD default
  let y := fun z : X => z.1.2 ++ [(w z).1]
  let p := fun z : X => cmp (A (y z,(w z).2.1)) (B (z.1.2,(w z).2.2.1)) (size t z.1.1) 1 ∧
    cmp (A (z.1.2,(w z).2.2.2.1)) (C (y z,(w z).2.2.2.2)) 1 t
  have hw : Primrec w := option_getD_default.comp (Primrec.decode.comp snd)
  have hx : Primrec (fun z : X => z.1.2) := snd.comp fst
  have hy : Primrec y := list_concat.comp hx (fst.comp hw)
  have h1 := snd.comp hw
  have h2 := snd.comp h1
  have h3 := snd.comp h2
  have hp : PrimrecPred p := (prim_cmp (hA.comp (hy.pair (fst.comp h1)))
    (hB.comp (hx.pair (fst.comp h2))) ((prim_size t).comp (fst.comp fst)) (.const 1)).and
    (prim_cmp (hA.comp (hx.pair (fst.comp h3))) (hC.comp (hy.pair (snd.comp h3))) (.const 1) (.const t))
  refine re_iff_prim_witness.mpr ⟨fun z => decide (p z), hp.decide, ?_⟩
  rintro ⟨j,x⟩
  have hn := size_pos ht j
  have h1 (b : Bool) : μ (x++[b]) < 1/(size t j:ℝ) * μ x ↔
      ∃ i l, cmp (A (x++[b],i)) (B (x,l)) (size t j) 1 := by
    rw [one_div,lt_inv_mul_iff₀ (by positivity)]
    simpa using cmp_lower (n := size t j) (m := 1) (hAl (x++[b])) (hBl x) (hAu (x++[b])) (hBu x)
  have h2 (b : Bool) : 1/(t:ℝ)*μ x < M (x++[b]) ↔
      ∃ i l, cmp (A (x,i)) (C (x++[b],l)) 1 t := by
    rw [one_div,inv_mul_lt_iff₀ (by positivity)]
    simpa using cmp_lower (n := 1) (m := t) (hAl x) (hCl (x++[b])) (hAu x) (hCu (x++[b]))
  simp only [Bad,h1,h2,decide_eq_true_eq]
  constructor
  · rintro ⟨b,⟨i,l,h⟩,⟨q,r,g⟩⟩
    refine ⟨Encodable.encode (b,i,l,q,r), ?_⟩
    simpa [p,y,w,W] using And.intro h g
  · rintro ⟨n,u,v⟩
    exact ⟨(w ((j,x),n)).1,⟨_,_,u⟩,⟨_,_,v⟩⟩

/-- A certificate for a count supplies one witness per prefix. Witnesses at
non-hits are ignored; no test for the complement of `Bad` is used. -/
theorem re_level (hμ : Source μ) (hM : Lower M) (ht : 0 < t) :
    REPred (fun z : ℕ × Word => level μ M t z.1 z.2) := by
  obtain ⟨b,hb,he⟩ := re_iff_prim_witness.mp (re_bad hμ hM ht)
  let X := (ℕ × Word) × ℕ
  let P := fun i (z : X) => b ((z.1.1,z.1.2.take i), (Denumerable.ofNat (List ℕ) z.2).getD i 0) = true
  have hp : PrimrecRel P := by
    have hj : Primrec (fun z : ℕ × X => z.2.1.1) := fst.comp (fst.comp snd)
    have hx : Primrec (fun z : ℕ × X => z.2.1.2) := snd.comp (fst.comp snd)
    exact Primrec.eq.comp (hb.comp ((hj.pair (list_take.comp fst hx)).pair
      ((list_getD 0).comp ((Primrec.ofNat _).comp (snd.comp snd)) fst))) (.const true)
  let f := fun z : X => ((List.range (z.1.2.length + 1)).filter fun i => decide (P i z)).length
  have hf : Primrec f := list_length.comp (hp.listFilter.comp
    (list_range.comp (succ.comp (list_length.comp (snd.comp fst)))) .id)
  have hc : PrimrecPred (fun z : X => size t z.1.1 ≤ f z) :=
    nat_le.comp ((prim_size t).comp (fst.comp fst)) hf
  have eq (z : X) : f z = ((range (z.1.2.length + 1)).filter fun i => P i z).card := by
    unfold f
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),List.toFinset_filter,List.toFinset_range]
    simp
  refine re_iff_prim_witness.mpr ⟨fun z => decide (size t z.1.1 ≤ f z),hc.decide,?_⟩
  rintro ⟨j,x⟩
  simp only [decide_eq_true_eq,eq,level,visits]
  constructor
  · intro hh
    let Hit := Bad μ M (1/(size t j:ℝ)) (1/(t:ℝ))
    have hw (i : ℕ) : ∃ w, Hit (x.take i) → b ((j,x.take i),w) = true := by
      by_cases h : Hit (x.take i)
      · obtain ⟨w,hw⟩ := (he (j,x.take i)).mp h
        exact ⟨w,fun _ => hw⟩
      · exact ⟨0,fun h' => (h h').elim⟩
    choose w hw using hw
    let v := List.ofFn fun i : Fin (x.length+1) => w i.val
    refine ⟨Encodable.encode v,hh.trans (card_le_card ?_)⟩
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by simpa only [P,v,Denumerable.ofNat_encode,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos (mem_range.mp hi),Option.getD_some] using hw i h⟩
  · rintro ⟨n,hn⟩
    refine hn.trans (card_le_card ?_)
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,(he (j,x.take i)).mpr ⟨_,h⟩⟩

theorem level_bound (hμ : Source μ) (hM : Semimeasure M) (ht : 0 < t) (j : ℕ)
    (F : Finset Word) (hf : IsAntichain List.IsPrefix (F : Set Word))
    (hit : ∀ x ∈ F, level μ M t j x) : ∑ x ∈ F, μ x ≤ 1/(2:ℝ)^j := by
  have hp := size_pos ht j
  apply (bound (δ := 1/(size t j:ℝ)) (ε := 1/(t:ℝ)) hμ.semi hM
    (by positivity) (by positivity) hp hf hit).trans_eq
  simp only [size,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  field_simp
  ring

end UniversalPrior.Rare
