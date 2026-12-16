(** OpenAI (2026), proof of Proposition 4.3.
    Integrals used in the estimates on disjoint balls and
    on the level sets of the Gaussian. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  MeasureSplit TopologicalBorel.
From OpenAI2026aer Require Import ContactBorelSource.
From Federer Require Import MeasureIntegralUP MeasureIntegralComparison
  PartialExtendedOrderLoci MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Integrals.
Variable R : realType.
Variable X : metricType R.
Variable mu : set X -> \bar R.
Hypothesis fm : @aer_contact_finite_measure R X mu.
Let hm := aer_contact_is_measure fm.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_contact_borel_integral]: blueprint eq:ct:bad-tail.
    The integral of the indicator of a Borel set is its
    measure, which is finite here. *)
Lemma aer_contact_borel_integral A :
    borel_set A -> int (@CharacteristicFunction.value R X A) (fine (mu A)).
Proof.
move=> ba; have ma := @aer_contact_borel_sets R X _ fm A ba.
have fin : mu A \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hm A)).
  exact (le_lt_trans (@measure_mono R X _ hm A setT (subsetT _))
    (aer_contact_finite fm)).
rewrite (fineK fin).
exact (@measure_characteristic_integral R X mu hm A _
  (@CharacteristicFunction.laws R X A) ma).
Qed.

(** Source for [aer_contact_integral_sum]: blueprint eq:ct:bad-total.
    We use the sum over a sequence also for finite subsets
    of a countable covering. *)
Lemma aer_contact_integral_sum (I : eqType) (f : I -> X -> R)
    (a : I -> R) (s : seq I) :
    (forall i, i \in s -> int (f i) (a i)) ->
    int (fun x => \sum_(i <- s) f i x) (\sum_(i <- s) a i).
Proof.
elim: s=> [|i s ih] hi.
- have z := @constant_integral R X mu hm (aer_contact_finite fm) 0.
  have eq : (fun x => \sum_(i <- [::]) f i x) = (fun _ => 0).
    by apply: funext=> x; rewrite big_nil.
  by rewrite mul0r in z; rewrite eq big_nil.
- have eq : (fun x => \sum_(j <- i :: s) f j x) =
      (fun x => f i x + \sum_(j <- s) f j x).
    by apply: funext=> x; rewrite big_cons.
  rewrite eq big_cons; apply: (@real_total_integral_add R X _ hm).
  + by apply: hi; rewrite in_cons eqxx.
  + apply: ih=> j js; by apply: hi; rewrite in_cons js orbT.
Qed.

(** Source for [aer_contact_integral_le_on]: blueprint eq:ct:bad-tail.
    The comparison is needed only on a set carrying the
    whole mass, such as a closed set of representatives. *)
Lemma aer_contact_integral_le_on (D : set X) (f g : X -> R) (a b : R) :
    mu (~` D) = 0%E -> int f a -> int g b ->
    (forall x, D x -> f x <= g x) -> a <= b.
Proof.
move=> null hf hg le.
rewrite -lee_fin; apply: (@measure_integral_monotone R X _ hm _ _ _ _ hf hg).
apply: (@measure_almost_everywhere_mono R X _ hm D _ _ null)=> x dx.
exists (f x)%:E,(g x)%:E; split; first by apply/real_total_integrand_graph.
split; first by apply/real_total_integrand_graph.
by rewrite lee_fin; exact: le.
Qed.
End Integrals.

(** Source for [aer_contact_small_error]: blueprint eq:ct:bad-tail.
    Remove the error from a finite sum of layers by allowing
    arbitrarily small spacing. *)
Lemma aer_contact_small_error (R : realType) (a b c : R) :
    0 <= c -> (forall d, 0 < d -> a <= b+c*d) -> a <= b.
Proof.
move=> cp le; rewrite leNgt; apply/negP=> gt.
have pos : 0 < 1+c by lra.
pose d := (a-b)/(1+c).
have dp : 0 < d by rewrite /d divr_gt0 // subr_gt0.
have eq : d*(1+c) = a-b by rewrite /d divfK // gt_eqF.
have up := le d dp.
by rewrite mulrDr mulr1 [d*c]mulrC in eq; lra.
Qed.
