(** OpenAI (2026), Lemma 7.2. Order of choice of the constants. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitPrices.
Variables (R : realType) (m l : nat).
Variables (C0 k C1 C2 D v A V d1 : R).
Local Notation cost := (2*64^+m*32 : R).
Local Notation loss := (C0*(4*V+1)*4^+m).
Local Notation price B := (l%:R*(C0+1)*B*C0).

(** Source for [aer_failure_split_small]: blueprint ce:failed.
    The coefficient may have either sign. *)
Lemma aer_failure_split_small (x b : R) :
    0 < b -> exists u, 0 < u /\
      forall a, 0 <= a -> a <= u -> x*a <= b.
Proof.
move=> bp; case: (ltP 0 x)=> xp.
- exists (b/x); split; first exact (divr_gt0 bp xp).
  by move=> a an; rewrite ler_pdivlMr // mulrC.
exists 1; split=> // a an a1.
by apply: le_trans _ (ltW bp); exact (mulr_le0_ge0 xp an).
Qed.

(** Source for [aer_failure_split_diameter]: blueprint ce:failed.
    Fix the cluster diameter before choosing the cell
    radius. The constants V and v bound respectively
    the mass and the initial height average. *)
Lemma aer_failure_split_diameter :
    0 < v -> exists t, 0 < t <= 1 /\ loss*t <= v/32.
Proof.
move=> vp.
have [u [up take]] := aer_failure_split_small loss (divr_gt0 vp (ltr0n R 32)).
have mp : 0 < Num.min 1 u by rewrite lt_min ltr01.
exists (Num.min 1 u); split; first by rewrite mp ge_min lexx.
by apply: (take _ (ltW mp)); rewrite ge_min lexx orbT.
Qed.

(** Source for [aer_failure_split_radius]: blueprint ce:failed.
    The mesh must work both for the matching tolerance
    and for the one higher moment used in the proof. *)
Lemma aer_failure_split_radius (t : R) :
    0 < t -> exists delta,
      [ /\ 0 < delta <= 1, 128*delta*(1+1) <= 1/512,
        C1*4*Num.sqrt D*delta <= t & C2*4*Num.sqrt D*delta <= t ].
Proof.
move=> tp.
have [a [ap first]] := aer_failure_split_small (128*(1+1))
  (divr_gt0 (ltr01 : (0:R) < 1) (ltr0n R 512)).
have [b [bp second]] := aer_failure_split_small (C1*4*Num.sqrt D) tp.
have [c [cp third]] := aer_failure_split_small (C2*4*Num.sqrt D) tp.
pose delta := Num.min (Num.min 1 a) (Num.min b c).
have dp : 0 < delta by rewrite /delta !lt_min ltr01 ap bp cp.
have sizes : delta <= Num.min (Num.min 1 a) (Num.min b c) := lexx delta.
rewrite !le_min in sizes; move: sizes=> /andP[/andP[unit da] /andP[db dc]].
exists delta; split; first by rewrite dp unit.
- by rewrite mulrAC; exact (first _ (ltW dp) da).
- exact (second _ (ltW dp) db).
exact (third _ (ltW dp) dc).
Qed.

Variables (delta B : R).

(** Source for [aer_failure_split_scale]: blueprint ce:failed.
    These requirements on the outer scale hold uniformly
    throughout the sequence of failed fits. *)
Record aer_failure_split_scale (u : R) : Prop := {
  aer_failure_split_unit : 0 < u <= 1;
  aer_failure_split_width : k*u <= 1/512;
  aer_failure_split_height : C0*u <= delta/4;
  aer_failure_split_energy : D*u <= d1;
  aer_failure_split_light : D*u <= 1;
  aer_failure_split_cost : cost*D*u <= A*4^+m/4;
  aer_failure_split_test_price : price B*u <= v/32*delta^+m
}.

(** Source for [aer_failure_split_scale_make]: blueprint ce:failed.
    The norm bound B for the test is known by this
    stage. In particular it need not be uniform in delta. *)
Theorem aer_failure_split_scale_make :
    0 < delta -> 0 < d1 -> 0 < v -> 0 < A ->
    exists u, aer_failure_split_scale u.
Proof.
move=> dp dl vp ap.
have [a [p1 s1]] := aer_failure_split_small k
  (divr_gt0 (ltr01 : (0:R) < 1) (ltr0n R 512)).
have [b [p2 s2]] := aer_failure_split_small C0 (divr_gt0 dp (ltr0n R 4)).
have [c [p3 s3]] := aer_failure_split_small D dl.
have [d [p4 s4]] := aer_failure_split_small D ltr01.
have [e [p5 s5]] := aer_failure_split_small (cost*D)
  (divr_gt0 (mulr_gt0 ap (exprn_gt0 m (ltr0n R 4))) (ltr0n R 4)).
have [f [p6 s6]] := aer_failure_split_small (price B)
  (mulr_gt0 (divr_gt0 vp (ltr0n R 32)) (exprn_gt0 m dp)).
pose u := Num.min (Num.min 1 (Num.min a b)) (Num.min (Num.min c d) (Num.min e f)).
have up : 0 < u by rewrite /u !lt_min ltr01 p1 p2 p3 p4 p5 p6.
have sizes := lexx u; rewrite {2}/u !le_min in sizes.
move: sizes=> /andP[/andP[h0 /andP[h1 h2]] /andP[/andP[h3 h4] /andP[h5 h6]]].
have un := ltW up.
exists u; constructor; first by rewrite up h0.
- exact (s1 _ un h1).
- exact (s2 _ un h2).
- exact (s3 _ un h3).
- exact (s4 _ un h4).
- exact (s5 _ un h5).
exact (s6 _ un h6).
Qed.
End FailureSplitPrices.
