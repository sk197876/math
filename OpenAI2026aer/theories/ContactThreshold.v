(** OpenAI (2026), proof of Proposition 4.3.
    A choice of the threshold for one test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  MeasureSplit TopologicalBorel.
From OpenAI2026aer Require Import ContactBorelSource.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Mass.
Variable R : realType.
Variable X : metricType R.
Variable mu : set X -> \bar R.
Hypothesis fm : @aer_contact_finite_measure R X mu.
Let hm := aer_contact_is_measure fm.

(** Source for [aer_contact_finite_value]: blueprint eq:ct:good-total.
    We use the outer measure on all sets, including sets of
    contact centres defined by projection. *)
Lemma aer_contact_finite_value A : (fine (mu A))%:E = mu A.
Proof.
apply: fineK; rewrite (ge0_fin_numE (measure_nonnegative hm A)).
exact (le_lt_trans (@measure_mono R X _ hm A setT (subsetT _))
  (aer_contact_finite fm)).
Qed.

(** Source for [aer_contact_mass_mono]: blueprint eq:ct:good-total. *)
Lemma aer_contact_mass_mono A B :
    A `<=` B -> fine (mu A) <= fine (mu B).
Proof.
move=> ab; rewrite -lee_fin !aer_contact_finite_value.
exact (@measure_mono R X _ hm A B ab).
Qed.

(** Source for [aer_contact_mass_cover]: blueprint eq:ct:good-total.
    The two covering sets need not be measurable. *)
Lemma aer_contact_mass_cover U A B :
    U `<=` A `|` B -> fine (mu U) <= fine (mu A) + fine (mu B).
Proof.
move=> cut; rewrite -lee_fin EFinD !aer_contact_finite_value.
exact (@measure_binary_cover R X _ hm U A B cut).
Qed.

(** Source for [aer_contact_mass_split]: blueprint eq:ct:threshold-event.
    Splitting a set by a Borel test gives equality. *)
Lemma aer_contact_mass_split U B :
    borel_set B ->
    fine (mu U) = fine (mu (U `&` B)) + fine (mu (U `\` B)).
Proof.
move=> mb; have split := @aer_contact_borel_sets R X _ fm B mb U.
rewrite -(@aer_contact_finite_value U) -(@aer_contact_finite_value (U `&` B))
  -(@aer_contact_finite_value (U `\` B)) -EFinD in split.
by move: split=> [].
Qed.
End Mass.

Section Threshold.
Variable R : realType.
Variable X : metricType R.
Local Notation line := (real_line_metric R).
Variable mu : set X -> \bar R.
Hypothesis fm : @aer_contact_finite_measure R X mu.
Local Notation m A := (fine (mu A)).
Let hm := aer_contact_is_measure fm.
Variable q : X -> line.
Hypothesis cq : continuous q.
Variables delta d r e : R.
Variable N : nat.
Hypothesis dp : 0 <= delta.
Hypothesis gap : 2*delta < d.
Hypothesis span : N%:R*d <= 1.
Hypothesis rp : 0 <= r.
Hypothesis ep : 0 <= e.
Hypothesis growth : 1 <= (1+r)^+N*e.

Let b (i : nat) := 2-i%:R*d.
Let D i := [set x : X | b i + delta < q x].
Let B i := [set x : X | `|q x-b i| <= delta].
Let S i := [set x : X | q x <= b i + delta].
Variable U : set X.

Local Lemma split i :
    m U = m (U `&` D i) + m (U `&` S i).
Proof.
have eq : U `\` D i = U `&` S i.
  apply/seteqP; split=> x [ux dx]; split=> //.
  - change (is_true (q x <= b i+delta)).
    by rewrite leNgt; apply/negP; exact dx.
  - move=> gt; move: dx; rewrite /S /= leNgt; by have -> : (b i+delta < q x) := gt.
rewrite -eq; apply: (@aer_contact_mass_split R X mu fm).
apply: open_borel_set; rewrite openE=> x hx.
apply: (@cq x [set y | b i + delta < y]).
apply: open_nbhs_nbhs; split; first exact: open_gt.
exact hx.
Qed.

Local Lemma disjoint i :
    m (U `&` D i) + m (U `&` B i) <= m (U `&` D i.+1).
Proof.
have mb : borel_set (D i).
  apply: open_borel_set; rewrite openE=> x hx.
  apply: (@cq x [set y | b i + delta < y]).
  apply: open_nbhs_nbhs; split; first exact: open_gt.
  exact hx.
rewrite (@aer_contact_mass_split R X mu fm (U `&` D i.+1) (D i) mb).
have step : b i.+1+delta < b i-delta.
  by move: gap; rewrite /b -[i.+1%:R]natr1 mulrDl mul1r; lra.
apply: lerD; apply: (@aer_contact_mass_mono R X mu fm).
- move=> x [ux dx]; split=> //; split=> //.
  have h : b i-delta <= b i+delta by move: dp; lra.
  exact (lt_trans step (le_lt_trans h dx)).
- move=> x [ux bx]; move: bx; rewrite /B /= ler_norml=> /andP[lo hi].
  split; last first.
    have h : q x <= b i+delta by rewrite -lerBlDl.
    by move=> gt; rewrite /D /= ltNge h in gt.
  split=> //; apply: (lt_le_trans step).
  by rewrite lerBrDl in lo.
Qed.

(** Source for [aer_contact_threshold]: blueprint
    eq:ct:threshold-probability. On a descending grid of
    thresholds the bands are disjoint. If all choices cost
    too much then the mass above the band grows by a factor
    greater than one at every step. This argument chooses
    a threshold directly for the surviving set U. *)
Theorem aer_contact_threshold :
    exists z : R, 1 <= z <= 2 /\
      m (U `&` [set x | `|q x-z| <= delta]) +
        r * m (U `&` [set x | q x <= z+delta]) <= (r+e) * m U.
Proof.
apply: contrapT=> none.
have pos A := fine_ge0 (measure_nonnegative hm A).
have range i (le : (i <= N)%N) : 1 <= b i <= 2.
  have d0 : 0 <= d by move: dp gap; lra.
  have hi : (i%:R : R) <= N%:R by rewrite ler_nat.
  have high := ler_wpM2r d0 hi.
  have lo : 0 <= i%:R*d := mulr_ge0 (ler0n _ _) d0.
  have nd := span.
  by rewrite /b; apply/andP; split; lra.
have step i (le : (i <= N)%N) :
    (1+r) * m (U `&` D i) + e * m U < m (U `&` D i.+1).
  have bad : (r+e) * m U < m (U `&` B i) + r * m (U `&` S i).
    rewrite ltNge; apply/negP=> ok; apply: none; exists (b i).
    by split; first exact (range i le).
  have add := disjoint i.
  have parts := congr1 (fun t => r * t) (split i).
  rewrite /= mulrDr in parts.
  rewrite mulrDl in bad.
  by rewrite mulrDl mul1r; lra.
have r1 : 0 <= 1+r by move: rp; lra.
have chain i : (i <= N)%N -> (1+r)^+i*e * m U < m (U `&` D i.+1).
  elim: i=> [|i ih] le.
  - rewrite expr0 mul1r.
    have h := step O le.
    have nonneg := mulr_ge0 r1 (pos (U `&` D O)).
    by lra.
  - have h := step i.+1 le.
    have h' := ih (leq_trans (leqnSn _) le).
    have ep' := mulr_ge0 ep (pos U).
    have up := ler_wpM2l r1 (ltW h').
    rewrite exprS; by rewrite !mulrA in up; lra.
have low := ler_wpM2r (pos U) growth.
have hi := @aer_contact_mass_mono R X mu fm (U `&` D N.+1) U
  (fun _ hx => hx.1).
have gt := chain N (leqnn _).
by rewrite mul1r in low; lra.
Qed.
End Threshold.
