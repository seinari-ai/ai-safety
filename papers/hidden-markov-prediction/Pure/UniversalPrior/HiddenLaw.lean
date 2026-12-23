import Pure.UniversalPrior.Hidden
import Pure.UniversalPrior.PathMeasure
import Pure.UniversalPrior.LimitArithmetic

/-! Compute all hidden masses by a single finite-vector fold. The other
coordinate accumulates the masses of all sibling cylinders passed so far. -/
namespace UniversalPrior.Hidden
open Primrec Filter Weak MeasureTheory
open scoped Topology Classical
variable {S : Type}
abbrev Q := ℕ × ℕ
abbrev V (S : Type) [Fintype S] := List.Vector Q (Fintype.card S)
private abbrev Acc (S : Type) [Fintype S] := V S × Q

theorem plus {X : Type} [Primcodable X] {f : S → X → Q} (h : ∀ s, Primrec (f s)) (L : Finset S) :
    ∃ a : X → Q, Primrec a ∧ ∀ x, val (a x) = ∑ t ∈ L, val (f t x) := by
  induction L using Finset.induction_on with
  | empty => exact ⟨_,const (0,0),by simp [val]⟩
  | @insert s L hs ih =>
    obtain ⟨a,ha,he⟩ := ih
    exact ⟨_,prim_qadd.comp (h s) ha,fun x => by rw [Finset.sum_insert hs,val_qadd,he]⟩

variable [Fintype S]
noncomputable def get (v : V S) (s : S) := v.get (Fintype.equivFin S s)
noncomputable def vec (f : S → Q) : V S := List.Vector.ofFn (fun i => f ((Fintype.equivFin S).symm i))
@[simp] theorem get_vec (f : S → Q) (s : S) : get (vec f) s = f s := by simp [get,vec]
theorem prim_vec {X : Type} [Primcodable X] {f : X → S → Q} (h : ∀ s, Primrec (fun x => f x s)) :
    Primrec (fun x => vec (f x)) := vector_ofFn (f := fun i x => f x ((Fintype.equivFin S).symm i)) (fun _ => h _)
theorem prim_get (s : S) : Primrec (fun v : V S => get v s) := vector_get.comp .id (const _)

def Approx (a : ℕ → Q) (x : ℝ) :=
  (∀ n, val (a n) ≤ x) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 x)
private theorem total {a : ℕ → V S} {x : S → ℝ} (h : ∀ s, Approx (fun n => get (a n) s) (x s))
    {q : V S → Q} (he : ∀ v, val (q v) = ∑ t, val (get v t)) : Approx (fun n => q (a n)) (∑ t, x t) := by
  simp only [Approx,he]
  exact ⟨fun n => Finset.sum_le_sum fun t _ => (h t).1 n,tendsto_finsetSum _ fun t _ => (h t).2⟩

variable [Primcodable S] (c : Chain S)
theorem compute : Lower (fun z : Word × S => flow c z.1 z.2) ∧ Lower (law c) ∧ Lower (fun x => 1-law c x) := by
  obtain ⟨a,ha,ht⟩ := Oracle.lower_sequence c.init_comp
  obtain ⟨b,hb,hu⟩ := Oracle.lower_sequence c.step_comp
  obtain ⟨q,hq,hval⟩ := plus (S := S) (prim_get (S := S)) Finset.univ
  let Z := ℕ × V S × Bool × S
  have prod (s : S) : Primrec (fun z : Z => qmul (get z.2.1 s) (b ((s,z.2.2),z.1))) :=
    prim_qmul.comp ((prim_get s).comp (fst.comp snd)) (hb.comp (((const s).pair (snd.comp snd)).pair fst))
  obtain ⟨p,hp,he⟩ := plus prod Finset.univ
  let move (n : ℕ) (v : V S) (d : Bool) := vec (fun s => p (n,v,d,s))
  let upd (n : ℕ) (u : Acc S) (d : Bool) := (move n u.1 d,qadd u.2 (q (move n u.1 (!d))))
  let run (x : Word) (n : ℕ) := x.foldl (upd n) (vec (fun s => a (s,n)),(0,0))
  have hr : Primrec (fun z : Word × ℕ => run z.1 z.2) := by
    let Y := (Word × ℕ) × Acc S × Bool
    have mv {d : Y → Bool} (hd : Primrec d) : Primrec (fun z : Y => move z.1.2 z.2.1.1 (d z)) :=
      prim_vec fun s => hp.comp ((snd.comp fst).pair ((fst.comp (fst.comp snd)).pair (hd.pair (const s))))
    exact list_foldl (h := fun (z : Word × ℕ) (u : Acc S × Bool) => upd z.2 u.1 u.2) fst
      ((prim_vec (f := fun (z : Word × ℕ) s => a (s,z.2)) (fun s => ha.comp ((const s).pair snd))).pair (const (0,0)))
      ((mv (snd.comp snd)).pair (prim_qadd.comp (snd.comp (fst.comp snd)) (hq.comp (mv (Primrec.not.comp (snd.comp snd))))))
  have eq (x : Word) : (∀ t, Approx (fun n => get (run x n).1 t) (flow c x t)) ∧
      Approx (fun n => (run x n).2) (1-law c x) := by
    induction x using List.reverseRecOn with
    | nil =>
      refine ⟨fun t => ?_,?_⟩
      · simpa [Approx,run] using ht t
      · simp [Approx,run,val]
    | append_singleton x d ih =>
      have hm (e : Bool) (t : S) : Approx (fun n => get (move n (run x n).1 e) t) (flow c (x++[e]) t) := by
        simp only [Approx,move,get_vec,he,val_qmul,flow_append,kernel_bit]
        refine ⟨fun n => Finset.sum_le_sum fun s _ => ?_, tendsto_finsetSum _ fun s _ => ?_⟩
        · exact mul_le_mul ((ih.1 s).1 n) ((hu (s,e,t)).1 n) (val_nonneg _) (flow_nonneg _ _ _)
        · exact ((ih.1 s).2.mul (hu (s,e,t)).2)
      have hrun (n) : run (x++[d]) n = upd n (run x n) d := by simp [run,List.foldl_append]
      simp only [hrun,upd]
      refine ⟨hm d,?_⟩
      have diff : 1-law c (x++[d]) = 1-law c x + law c (x++[!d]) := by cases d <;> simp <;> linarith [law_step c x]
      have hh := total (hm (!d)) hval
      simp only [Approx,val_qadd,diff]
      exact ⟨fun n => add_le_add (ih.2.1 n) (hh.1 n),ih.2.2.add hh.2⟩
  have low {X : Type} [Primcodable X] {f : X → ℝ} {u : X × ℕ → Q} (h : Primrec u)
      (e : ∀ x, Approx (fun n => u (x,n)) (f x)) : Lower f :=
    ⟨u,h,fun x => (e x).1,fun x _ h => ((e x).2.eventually_const_lt h).exists⟩
  refine ⟨low (vector_get.comp (fst.comp (hr.comp ((fst.comp fst).pair snd)))
    ((dom_finite (Fintype.equivFin S)).comp (snd.comp fst))) (fun z => (eq z.1).1 z.2),
    low (hq.comp (fst.comp hr)) (fun x => total (eq x).1 hval),low (snd.comp hr) (fun x => (eq x).2)⟩

theorem source : Source (law c) :=
  ⟨fun _ => Finset.sum_nonneg fun _ _ => flow_nonneg _ _ _,law_nil c,law_step c,(compute c).2.1,(compute c).2.2⟩
noncomputable def coin : Measure Path := (source c).paths
instance : IsProbabilityMeasure (coin c) := by unfold coin; infer_instance
theorem cyl_mass (x : Word) : (coin c).real (Weak.cyl x) = law c x := (source c).cyl_mass x

#print axioms source
end UniversalPrior.Hidden
