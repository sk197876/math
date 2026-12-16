(** OpenAI (2026), proof of Proposition 4.3.
    Compare Gaussian averages by their radial level sets.
    Finite sums of layers suffice. *)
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
From OpenAI2026aer Require Import ContactIntegrals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Layers.
Variable R : realType.
Variable X : metricType R.
Variables h nu : set X -> \bar R.
Hypotheses (fh : @aer_contact_finite_measure R X h)
  (fn : @aer_contact_finite_measure R X nu).
Let mh := aer_contact_is_measure fh.
Let mn := aer_contact_is_measure fn.
Variables p b : R.
Hypothesis pp : 0 <= p.
Variable D : set X.
Hypothesis null : nu (~` D) = 0%E.
Variables f g : X -> R.
Hypothesis upper : forall x, D x -> f x <= b.
Hypothesis lower : forall x, 0 <= g x.
Hypothesis layers : forall t : R, 0 < t ->
  exists S : set X, borel_set S /\
    (forall x, D x -> t < f x -> S x) /\
    (forall x, S x -> t <= g x) /\
    p*fine (nu S) <= fine (h S).
Local Notation int mu u a := (is_measure_integral mu (real_total_integrand u) a%:E).

(** Source for [aer_contact_layers]: blueprint eq:ct:bad-tail.
    It suffices to interpolate each positive level of f
    and g by a Borel set with the required mass comparison.
    Only f needs a uniform upper bound. *)
Theorem aer_contact_layers (a c : R) :
    int nu f a -> int h g c -> p*a <= c.
Proof.
move=> fi gi.
apply: (@aer_contact_small_error R _ _ (p*fine (nu setT))
  (mulr_ge0 pp (fine_ge0 (measure_nonnegative mn _))))=> d dp.
pose t (i : nat) := i.+1%:R*d.
have tp i : 0 < t i by rewrite /t mulr_gt0 // ltr0n.
have [S hs] := choice (fun i => @layers (t i) (tp i)).
pose chi i := @CharacteristicFunction.value R X (S i).
have hc i : is_characteristic_function (S i) (chi i) :=
  @CharacteristicFunction.laws R X (S i).
pose u (n : nat) x := \sum_(0 <= i < n) d*chi i x.
have step n x : u n.+1 x = u n x + d*chi n x.
  by rewrite /u big_nat_recr.
have zero x : u O x = 0 by rewrite /u big_nil.
have cap n x : u n x <= n%:R*d.
  elim: n=> [|n ih]; first by rewrite zero mul0r.
  rewrite step -[n.+1%:R]natr1 mulrDl mul1r.
  case: (pselect (S n x))=> mem.
  - by rewrite (characteristic_on_set (hc n) mem) mulr1; lra.
  - by rewrite (characteristic_off_set (hc n) mem) mulr0; lra.
have hi n x : u n x <= g x.
  elim: n=> [|n ih]; first by rewrite zero; exact: lower.
  rewrite step; case: (pselect (S n x))=> mem.
  - rewrite (characteristic_on_set (hc n) mem) mulr1.
    have le := (hs n).2.2.1 x mem.
    by rewrite /t -[n.+1%:R]natr1 mulrDl mul1r in le; have := cap n x; lra.
  - by rewrite (characteristic_off_set (hc n) mem) mulr0 addr0.
have lo n x (dx : D x) v : v <= f x -> v <= t n -> v <= u n x + d.
  elim: n v=> [|n ih] v vf vt.
  - by rewrite zero add0r; rewrite /t mul1r in vt.
  rewrite step; case: (pselect (S n x))=> mem.
  - rewrite (characteristic_on_set (hc n) mem) mulr1.
    have sub : v-d <= t n.
      by rewrite /t -[n.+2%:R]natr1 mulrDl mul1r in vt; rewrite /t; lra.
    have le := ih (v-d) (ltac:(by lra)) sub; by lra.
  - rewrite (characteristic_off_set (hc n) mem) mulr0 addr0.
    apply: (ih v vf); apply: (le_trans vf).
    rewrite leNgt; apply/negP=> gt; exact (mem ((hs n).2.1 x dx gt)).
pose N := Num.bound `|b/d|.
have bound : b <= t N.
  have le : b/d < N%:R := le_lt_trans (ler_norm _) (archi_boundP (normr_ge0 _)).
  rewrite ltr_pdivrMr // in le; by rewrite /t -[N.+1%:R]natr1 mulrDl mul1r; lra.
pose value (mu : set X -> \bar R) := \sum_(0 <= i < N) d*fine (mu (S i)).
have iu mu (fm : @aer_contact_finite_measure R X mu) : int mu (u N) (value mu).
  have each i (_ : i \in index_iota O N) :
      int mu (fun x => d*chi i x) (d*fine (mu (S i))).
    exact (@real_total_integral_scale R X _ (aer_contact_is_measure fm)
      _ _ d (@aer_contact_borel_integral R X _ fm (S i) (hs i).1)).
  exact (@aer_contact_integral_sum R X mu fm _
    (fun (i : nat) x => d*chi i x) (fun i => d*fine (mu (S i))) (index_iota O N) each).
have add := @real_total_integral_add R X _ mn _ _ _ _ (iu nu fn)
  (@constant_integral R X nu mn (aer_contact_finite fn) d).
have le := @aer_contact_integral_le_on R X nu fn D _ _ _ _ null fi add
  (fun x dx => lo N x dx _ (lexx _) (le_trans (@upper x dx) bound)).
have ge := @real_total_integral_le R X h mh _ _ _ _ (iu h fh) gi (hi N).
have cmp : p*value nu <= value h.
  rewrite /value mulr_sumr; apply: ler_sum=> i _.
  rewrite mulrCA; exact (ler_wpM2l (ltW dp) (hs i).2.2.2).
apply: (le_trans (ler_wpM2l pp le)).
by rewrite mulrDr [d*_]mulrC mulrA; exact (lerD (le_trans cmp ge) (lexx _)).
Qed.
End Layers.
