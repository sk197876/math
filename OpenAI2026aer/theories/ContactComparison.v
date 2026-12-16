(** OpenAI (2026), Lemma 4.1. Choose first the top scale,
    then the probability which maximises its own potential
    on the compact entrance boundary. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval finmap cardinality normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground CompactMetricSubset TopologicalProductMaps
  CompactMaximum InnerNorm InnerMetric GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCoordinateMetric FiniteCoordinates RealCurveDerivativeUP
  EuclideanCoordinateLineTopology InnerNormedTopology
  RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From Federer Require Import MeasureUP RadonMeasureUP MeasureSupport
  RealSegmentIntegralDifference SummableRealFunctionUP
  MeasureSubsetIntegral LebesgueScalarMeasure.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactAction ContactActionAlgebra
  ContactInterval ContactPrimitive ContactDerivative ContactPotential
  ContactHeat ContactConvolution ContactMaximum ContactDomain ContactCarrier
  ContactPenalty ContactSigns ContactProbability ContactSource.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Comparison.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (metric_product [the metricType R of X]
  [the metricType R of line]).
Local Notation e := (@coordinate_basis R n).
Local Notation der := (@has_real_curve_derivative R).
Local Notation V := [the metricType R of X].
Variable D : set Y.
Variable E : set X.
Variable k : X * line -> line.
Local Notation P := (@aer_contact_potential R X k).
Local Notation F := (@aer_contact_increment R n k).
Local Notation Z := [the metricType R of (@metric_subset R V E)].
Local Notation entrance := (@aer_contact_entrance R V D E).
Local Notation K := [the metricType R of (metric_subset entrance)].
Local Notation prob := (@aer_contact_probability R K).
Let j (z : Z) := (val z : X).
Let l := @aer_contact_space R V D E.
Local Notation H := (@aer_contact_convolution R n Z j).

(** Source for [aer_contact_representatives]: blueprint ct:new-continuation.
    A single translation brings the point into E while
    preserving the domain and all translates of the kernel. *)
Definition aer_contact_representatives :=
  forall x s, D (x,s) -> exists y, E y /\ D (y,s) /\
    forall z t, k (y-z,t) = k (x-z,t).

Variables a c : R.
Variables p q : 'I_n -> X * line -> line.
Hypothesis dom : @aer_contact_domain R V a c D.
Hypothesis ce : compact E.
Hypothesis reps : aer_contact_representatives.
Hypothesis heat : @aer_contact_heat R n a k p q.
Hypothesis flat : @aer_contact_oscillation R n k.
Variable A : (Z -> R) -> R.
Variables b m : R.
Hypothesis act : @aer_contact_action R Z setT A b.
Hypothesis mp : 0 < m.
Hypothesis mass : A (fun _ => 1) = m.
Local Notation B := (@aer_contact_residual R K Z l A m).
Let cz := @compact_metric_subset_whole R V E ce.
Let cj := @metric_subset_inclusion_continuous R V E.
Let cl := @aer_contact_space_continuous R V D E.
Let cs := @aer_contact_time_continuous R V D E.
Let cx := @aer_contact_point_continuous R V D E.
Let ck := @aer_contact_carrier_compact R V a c D E dom ce.
Let cont := @aer_contact_heat_continuous R n a k p q heat.
Let ap := aer_contact_bottom_pos dom.
Let cp := lt_trans ap (aer_contact_top_gt dom).

Local Lemma nonempty : (@setT K) !=set0.
Proof.
have [y [ey _]] := @reps 0 c (@aer_contact_above R V a c D dom 0 c (lexx c)).
exact (@aer_contact_carrier_nonempty R V a c D E dom (ex_intro _ y ey)).
Qed.

Local Lemma valid mu :
    prob mu -> @aer_contact_action R Z setT (B mu) (b + m).
Proof.
exact (@aer_contact_residual_action R K Z l A m b ck cl act mp mu).
Qed.

Local Lemma translated (h : X * line -> line) :
    continuous h ->
    continuous (fun w : Z * K => h ((val w.2).1 - j w.1,(val w.2).2)).
Proof.
move=> ch; exact (@aer_contact_shift R n Z j cj K h _ _ ch cx cs).
Qed.

Local Lemma translate_penalty (mu : allard_weak_space R K) (T d : R) x s :
    D (x,s) -> exists y, E y /\ D (y,s) /\
      @aer_contact_penalty R n Z j (B mu) k T d (y,s) =
      @aer_contact_penalty R n Z j (B mu) k T d (x,s).
Proof.
move=> dx; have [y [ey [dy eq]]] := @reps x s dx.
exists y; split; first exact ey.
split; first exact dy.
have same : (fun z => P T (y-j z,s)) = (fun z => P T (x-j z,s)).
  apply: funext=> z.
  have h : (fun v => v * k (y-j z,v)) = (fun v => v * k (x-j z,v)).
    by apply: funext=> v; rewrite eq.
  exact (congr1 (fun g => @aer_contact_integral R 0 T g -
    @aer_contact_integral R 0 (Num.max 0 s) g) h).
exact (congr1 (fun g => B mu g - d * s) same).
Qed.

Local Lemma difference (f g d s r eps : R) :
    d * r < eps -> g - d * (s+r) <= f - d*s -> -eps <= f - g.
Proof. by rewrite mulrDr; move=> le cmp; lra. Qed.

(** Source for [aer_contact_strip]: blueprint ct:contact.
    The penalty bounds the possible increase of the unpenalised
    potential by e for every increment between zero and C. *)
Theorem aer_contact_strip (C e : R) : 0 <= C -> 0 < e ->
    exists mu, prob mu /\ forall y, measure_support mu y ->
      forall r, 0 <= r <= C -> -e <= H (B mu) (F r) (val y).
Proof.
move=> C0 ep.
pose S := c + C.
have S0 : 0 <= S := addr_ge0 (ltW cp) C0.
have norm : 0 <= b + m := addr_ge0 (aer_contact_action_norm act) (ltW mp).
have [d [dp de]] := @aer_contact_scale R C e C0 ep.
have [T [st small]] := @aer_contact_small_end R n Z j cj k S (b + m) d
  cont flat S0 norm dp.
have tp := le_trans S0 st.
pose f (w : Z * K) := P T ((val w.2).1 - j w.1,(val w.2).2).
pose v (w : K) : line := d * (val w).2.
have cf : continuous f := @translated (P T)
  (@aer_contact_potential_continuous R X k cont T tp).
have cv : continuous v.
  move=> w; exact (@continuousM R K (fun _ => d) _ w
    (@cst_continuous K line d w) (@cs w)).
have [mu [pr best]] := @aer_contact_source_selfmax R K Z l A m b
  ck cz cl act f v nonempty cf cv.
have hm := @valid mu pr.
have zero := @aer_contact_residual_mass R K Z l A m ck mass mu pr.
pose u := @aer_contact_penalty R n Z j (B mu) k T d.
have cu : continuous u := @aer_contact_penalty_continuous R n Z j cj
  (B mu) k T d (b + m) cz hm cont tp.
have strict x s : D (x,s) -> s <= S ->
    @aer_contact_strict_heat R n u x s.
  move=> dx ss; have as' := @aer_contact_bottom_le R V a c D dom x s dx.
  have sp := lt_le_trans ap as'.
  exact (@aer_contact_penalty_strict R n Z j cj (B mu) k T d
    (b + m) cz hm a p q x s heat sp as' (le_trans ss st)
    (small (B mu) hm zero x s sp ss)).
have maxu := @aer_contact_maximum R n u a c S D E dom ce cu
  (@translate_penalty mu T d) strict.
exists mu; split; first exact pr.
move=> y hy r /andP[rp rc].
pose x := (val y).1; pose s := (val y).2.
have dx := @aer_contact_raised_domain R V a c D E dom y r rp.
have sc := (andP (@aer_contact_time_bounds R V a c D E dom y)).2.
have [w [ew le]] := maxu x (s+r) dx (lerD sc rc).
pose z : K := Sub w (mem_set ew).
have h : u (val z) <= u (val y) := best y hy z.
rewrite /z SubK in h.
have cmp : u (x,s+r) <= u (x,s) := le_trans le h.
change (is_true (-e <= H (B mu) (F r) (x,s))).
rewrite (@aer_contact_increment_value R n k cont Z j (B mu)
  (b+m) cj hm T r x s tp).
have dt : d * r < e.
  by rewrite mulrC; exact (le_lt_trans (ler_wpM2r (ltW dp) rc) de).
change (is_true (H (B mu) (P T) (x,s+r) - d * (s+r) <=
  H (B mu) (P T) (x,s) - d * s)) in cmp.
exact (@difference _ _ d s r e dt cmp).
Qed.

(** Source for [aer_contact_comparison_limit]: blueprint ct:contact.
    One probability satisfies all the inequalities on the
    unbounded set of scales. *)
Theorem aer_contact_comparison_limit :
    exists mu, prob mu /\ forall y, measure_support mu y ->
      forall r, 0 <= r -> 0 <= H (B mu) (F r) (val y).
Proof.
pose f r (w : Z * K) := F r ((val w.2).1 - j w.1,(val w.2).2).
have cf r : continuous (f r) :=
  @translated (F r) (@aer_contact_increment_continuous R n k cont r).
exact (@aer_contact_source_stability R K Z l A m b ck cz cl
  act f cf aer_contact_strip).
Qed.

(** Source for [aer_contact_inequalities]: blueprint ct:contact.
    This form uses a bounded source functional on a compact set
    of representatives and its mass m. *)
Theorem aer_contact_inequalities :
    exists mu, prob mu /\ forall y, measure_support mu y ->
      0 <= H (B mu) k (val y) /\ forall v, (val y).2 <= v ->
        exists w, 0 <= w /\
          is_measure_subset_integral (@lebesgue_scalar_measure R) `[(val y).2,v]
            (real_total_integrand
              (fun t => t * H (B mu) k ((val y).1,t))) w%:E.
Proof.
have [mu [pr good]] := aer_contact_comparison_limit.
exists mu; split; first exact pr.
move=> y hy.
have sp := lt_le_trans ap (andP
  (@aer_contact_time_bounds R V a c D E dom y)).1.
exact (@aer_contact_signs R n k cont Z j (B mu) (b+m) cj cz
  (@valid mu pr) (val y).1 (val y).2 sp (good y hy)).
Qed.
End Comparison.
