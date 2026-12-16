(** OpenAI (2026), proof of Proposition 4.3.
    Choose all thresholds before constructing the contact
    measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  MeasureSplit TopologicalBorel.
From OpenAI2026aer Require Import ContactBorelSource.
From OpenAI2026aer Require Import ContactThreshold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Event.
Variable R : realType.
Variable X : metricType R.
Variable k : nat.
Local Notation line := (real_line_metric R).
Variable q : 'I_k -> X -> line.
Variable delta : R.
Let threshold := 'I_k -> R.
Let survive (j : nat) (b : threshold) :=
  [set x : X | forall i : 'I_k, (i < j)%N -> q i x <= b i + delta].
Let band (i : 'I_k) (z : R) :=
  [set x : X | `|q i x-z| <= delta].
Let event (j : nat) (b : threshold) :=
  [set x : X | exists i : 'I_k, (i < j)%N /\
    `|q i x-b i| <= delta /\ survive i b x].

(** Source for [aer_contact_event]: blueprint eq:ct:threshold-event.
    Indices increase as the scales decrease. The preceding
    tests need only stay below the enlarged thresholds. *)
Definition aer_contact_event (b : threshold) : set X :=
  [set x | exists i, `|q i x-b i| <= delta /\
    forall j : 'I_k, (j < i)%N -> q j x <= b j + delta].

Hypothesis cq : forall i, continuous (q i).

(** Source for [aer_contact_event_closed]: blueprint eq:ct:threshold-event.
    This event is a closed set for every choice of thresholds. *)
Lemma aer_contact_event_closed b : closed (aer_contact_event b).
Proof.
have eq : aer_contact_event b =
    \bigcup_(i in setT) (band i (b i) `&` survive i b).
  apply/seteqP; split=> x.
  - by move=> [i hx]; exists i.
  - by move=> [i _ hx]; exists i.
rewrite {}eq; apply: closed_bigcup; first exact: finite_finset.
move=> i _; apply: closedI.
- have eq : band i (b i) = [set x | b i-delta <= q i x] `&`
      [set x | q i x <= b i+delta].
    apply/seteqP; split=> x; rewrite /band /= ler_norml.
    + by move=> /andP[lo hi]; split; lra.
    + by move=> [lo hi]; apply/andP; split; lra.
  rewrite eq; apply: closedI.
  + exact ((@continuous_closedP X line _).1 (@cq i) _ (@closed_ge R _)).
  + exact ((@continuous_closedP X line _).1 (@cq i) _ (@closed_le R _)).
- have eq : survive i b =
      \bigcap_(j in [set j : 'I_k | (j < i)%N])
        [set x | q j x <= b j+delta] by [].
  rewrite eq; apply: closed_bigI=> j _.
  exact ((@continuous_closedP X line _).1 (@cq j) _ (@closed_le R _)).
Qed.

Variable nu : set X -> \bar R.
Hypothesis fn : @aer_contact_finite_measure R X nu.
Let mn := aer_contact_is_measure fn.
Local Notation m A := (fine (nu A)).
Variables d r e : R.
Variable N : nat.
Hypothesis dp : 0 <= delta.
Hypothesis gap : 2*delta < d.
Hypothesis span : N%:R*d <= 1.
Hypothesis rp : 0 <= r.
Hypothesis ep : 0 <= e.
Hypothesis growth : 1 <= (1+r)^+N*e.

Local Lemma prefix j : (j <= k)%N ->
    exists b : threshold, (forall i, 1 <= b i <= 2) /\
      m (event j b) + r * m (survive j b) <= (r+j%:R*e) * m setT.
Proof.
elim: j=> [|j ih] jk.
- exists (fun _ => 1); split; first by move=> i; apply/andP; split; lra.
  have zero : event O (fun _ => 1) = set0.
    by apply/seteqP; split=> x; [move=> [i [bad _]]|case].
  have all : survive O (fun _ => 1) = setT.
    by apply/seteqP; split=> x _ // i.
  by rewrite zero all (measure_empty mn) /= mul0r addr0 add0r lexx.
have [b [range bound]] := ih (leq_trans (leqnSn _) jk).
pose i : 'I_k := Ordinal jk.
have [z [z12 cost]] := @aer_contact_threshold R X nu fn (q i) (@cq i)
  delta d r e N dp gap span rp ep growth (survive j b).
pose a : threshold := fun h => if h == i then z else b h.
have now : a i = z by rewrite /a eqxx.
have old (h : 'I_k) : (h < j)%N -> a h = b h.
  rewrite /a; case: eqP=> // ->; by rewrite /i /= ltnn.
have next : survive j.+1 a `<=`
    survive j b `&` [set x | q i x <= z+delta].
  move=> x hx; split.
  + move=> h hj; rewrite -(old h hj); exact (hx h (leq_trans hj (leqnSn j))).
  + rewrite /= -now; exact (hx i (ltnSn j)).
have added : event j.+1 a `<=`
    event j b `|` (survive j b `&` band i z).
  move=> x [h [hj [hx sx]]].
  rewrite ltnS leq_eqVlt in hj; case/orP: hj=> [/eqP eq|lt].
  + have hi : h = i by apply: val_inj; exact eq.
    rewrite hi now in hx; rewrite hi in sx.
    right; split=> // u uj; rewrite -(old u uj); exact (sx u uj).
  + left; exists h; split=> //; rewrite -(old h lt); split=> //.
    move=> u uh; rewrite -(old u (ltn_trans uh lt)); exact (sx u uh).
have ms := @aer_contact_mass_mono R X _ fn _ _ next.
have me := @aer_contact_mass_cover R X _ fn _ _ _ added.
have mu := @aer_contact_mass_mono R X _ fn _ _
  (subsetT (survive j b)).
exists a; split; first by move=> h; rewrite /a; case: ifP=> //; exact: range.
rewrite -[j.+1%:R]natr1.
have ls := ler_wpM2l rp ms.
have lu := ler_wpM2l ep mu.
by rewrite /band in me; nra.
Qed.

(** Source for [aer_contact_thresholds]: blueprint eq:ct:threshold-event
    and the estimate after eq:ct:threshold-probability. Charge
    the current band against the decrease of the surviving
    mass. Each step costs at most e times the original mass.
    There is no dependence on the eventual contact measure. *)
Theorem aer_contact_thresholds :
    exists b : threshold, (forall i, 1 <= b i <= 2) /\
      m (aer_contact_event b) <= (r+k%:R*e) * m setT.
Proof.
have [b [range bound]] := @prefix k (leqnn k).
have eq : aer_contact_event b = event k b.
  apply/seteqP; split=> x.
  - by move=> [i h]; exists i; split=> //; exact: ltn_ord.
  - by move=> [i [_ h]]; exists i.
exists b; split=> //; rewrite eq.
apply: le_trans bound; rewrite lerDl.
exact (mulr_ge0 rp (fine_ge0 (measure_nonnegative mn _))).
Qed.
End Event.
