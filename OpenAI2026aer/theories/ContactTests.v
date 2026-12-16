(** OpenAI (2026), proof of Proposition 4.3.
    The Gaussian stopping tests on the finite mesh. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  NonnegativeSumSupport.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  MeasureRestriction TopologicalBorel RealTotalCharacteristicBounds.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactTransfer ContactBorelSource ContactMeasure
  ContactRoom ContactGaussianComparison ContactThreshold.
From Federer Require Import CompactMetricSubset TopologicalProductMaps.
From OpenAI2026aer Require Import ContactAction ContactConvolution ContactHeat
  ContactBorel ContactOscillation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Tests.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variable l : R.
Local Notation cube := (@aer_contact_cube R n l).
Local Notation v := (@aer_contact_lattice_vector R n l).
Local Notation K := (@aer_contact_gaussian R n l).
Local Notation measure := (set X -> \bar R).
Local Notation F := (@aer_contact_average R n K).
Local Notation C := (@aer_contact_oscillation_constant R n).
Variable tau : measure.
Hypothesis lp : 0 < l.
Hypothesis ft : @aer_contact_finite_measure R V tau.
Let mt := aer_contact_is_measure ft.
Variable s : R.
Hypothesis sp : 0 < s.

(** Source for [aer_contact_average_continuous]: blueprint eq:ct:stopping-q.
    After choosing compact representatives the average is
    continuous in the centre at any positive scale. *)
Theorem aer_contact_average_continuous :
    continuous (fun x : X => (F tau (x,s) : line)).
Proof.
have [k [p [q [heat [per [_ eq]]]]]] := @aer_contact_periodised_heat R n s l sp lp.
have ck := @aer_contact_heat_continuous R n s k p q heat.
have ce := @aer_contact_cube_compact R n l.
have [r [br rep]] := @aer_contact_borel_cover R n l cube ce
  (@aer_contact_cover_cube R n l lp).
pose T := [the metricType R of (@metric_subset R V cube)].
pose j (z : T) := (val z : X).
pose A := @aer_contact_pull R V T r tau.
have cz := @compact_metric_subset_whole R V cube ce.
have cj := @metric_subset_inclusion_continuous R V cube.
have act := @aer_contact_pull_action R V T r cz br tau ft.
have ch := @aer_contact_convolution_continuous R n T j A _ cj cz act k ck.
have same : (fun x : X => (F tau (x,s) : line)) =
    (fun x => @aer_contact_convolution R n T j A k (x,s)).
  apply: funext=> x; rewrite /F /aer_contact_convolution /A /aer_contact_pull /=.
  congr (@radon_value R V tau _); apply: funext=> y.
  have [z yz] := rep y.
  by rewrite /K (eq _ s (lexx _)) /j yz opprB addrA addrAC per.
rewrite same.
have pair : continuous (fun x : X => (x,(s : line))).
  apply: topological_pair_continuous; last exact: cst_continuous.
  by move=> x; exact: cvg_id.
move=> x; exact (@continuous_comp X (X * line)%type line _ _ x (pair x)
  (ch (x,s))).
Qed.

(** Source for [aer_contact_average_periodic]: blueprint eq:ct:stopping-q. *)
Theorem aer_contact_average_periodic x z :
    F tau (x+v z,s) = F tau (x,s).
Proof.
rewrite /F /=; congr (@radon_value R V tau _); apply: funext=> y.
by rewrite addrAC (@aer_contact_gaussian_periodic R n l s lp sp).
Qed.

(** Source for [aer_contact_average_dilate]: blueprint eq:ct:contact-envelope.
    This compares the current average with an average at a
    strictly larger test scale. *)
Theorem aer_contact_average_dilate (x : X) (t : R) :
    s <= t -> F tau (x,s) <= (t/s)^+n * F tau (x,t).
Proof.
move=> st; have tp := lt_le_trans sp st.
have fs := @aer_contact_gaussian_integral R n l lp tau x s ft sp.
have gt := @aer_contact_gaussian_integral R n l lp tau x t ft tp.
have ht := @real_total_integral_scale R X _ mt _ _ ((t/s)^+n) gt.
apply: (@real_total_integral_le R X _ mt _ _ _ _ fs ht)=> y.
exact (@aer_contact_kernel_dilate R n l lp (x-y) s t sp st).
Qed.

(** Source for [aer_contact_average_oscillation]: blueprint eq:ct:q-gradient.
    The price of moving a centre is estimated by the
    average at twice the original scale. *)
Theorem aer_contact_average_oscillation (x y : X) :
    mdist x y <= s ->
    `|F tau (x,s)-F tau (y,s)| <= (C*mdist x y/s) * F tau (x,2*s).
Proof.
move=> near.
have fx := @aer_contact_gaussian_integral R n l lp tau x s ft sp.
have fy := @aer_contact_gaussian_integral R n l lp tau y s ft sp.
have tp := mulr_gt0 (ltr0n R 2) sp.
have gt := @aer_contact_gaussian_integral R n l lp tau x (2*s) ft tp.
have ht := @real_total_integral_scale R X _ mt _ _ (C*mdist x y/s) gt.
have diff z : `|K (x-z,s) - K (y-z,s)| <= C*mdist x y/s * K (x-z,2*s).
  have eq : mdist (x-z) (y-z) = mdist x y.
    by rewrite !inner_metric_distanceE opprD addrACA subrr addr0.
  have h := @aer_contact_kernel_oscillation R n l lp (x-z) (y-z) s sp
    (ltac:(by rewrite eq)).
  by rewrite eq in h.
rewrite ler_norml; apply/andP; split.
- rewrite lerNl opprB.
  apply: (@real_total_integral_le R X _ mt _ _ _ _
    (@real_total_integral_subtract R X _ mt _ _ _ _ fy fx) ht)=> z.
  by have := diff z; rewrite ler_norml=> /andP[lo _]; lra.
- apply: (@real_total_integral_le R X _ mt _ _ _ _
    (@real_total_integral_subtract R X _ mt _ _ _ _ fx fy) ht)=> z.
  by have := diff z; rewrite ler_norml=> /andP[_ hi].
Qed.

Variable e : R.

(** Source for [aer_contact_stopping_test]: blueprint eq:ct:stopping-q.
    The number e is the value of the density envelope at
    the test scale. *)
Definition aer_contact_stopping_test (x : X) : line := F tau (x,s)/e.
Local Notation Q := aer_contact_stopping_test.

(** Source for [aer_contact_stopping_continuous]: blueprint eq:ct:stopping-q. *)
Lemma aer_contact_stopping_continuous : continuous Q.
Proof.
move=> x; exact (@continuousM R X (fun x => F tau (x,s)) (fun _ => e^-1)
  x (@aer_contact_average_continuous x) (@cst_continuous X line _ x)).
Qed.

(** Source for [aer_contact_stopping_periodic]: blueprint eq:ct:stopping-q. *)
Lemma aer_contact_stopping_periodic x z : Q (x+v z) = Q x.
Proof. by rewrite /Q aer_contact_average_periodic. Qed.

(** Source for [aer_contact_stopping_oscillation]: blueprint
    eq:ct:q-gradient. Only the envelope at twice the
    scale enters the variation estimate for a fixed test. *)
Theorem aer_contact_stopping_oscillation (x y : X) (A : R) :
    0 < e -> mdist x y <= s -> F tau (x,2*s) <= A*e ->
    `|Q y-Q x| <= C*A*mdist x y/s.
Proof.
move=> ep near bound.
have cp := ltW (@aer_contact_oscillation_positive R n).
have pos := divr_ge0 (mulr_ge0 cp (mdist_ge0 x y)) (ltW sp).
have h := le_trans (@aer_contact_average_oscillation x y near)
  (ler_wpM2l pos bound).
have ie : 0 < e^-1 by rewrite invr_gt0.
rewrite /Q -mulrBl normrM (gtr0_norm ie) ler_pdivrMr // distrC.
apply: (le_trans h); rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End Tests.
