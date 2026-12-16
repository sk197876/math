(** OpenAI (2026), proof of Proposition 4.3.
    At a bad centre the convolution of the projected
    measure is bounded by an exponentially small multiple
    of the background convolution at twice the scale. *)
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
From OpenAI2026aer Require Import ContactRadial.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Bad.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation G s := (@aer_gaussian R V 0 s n).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (@real_power R (2*pi) (-(n%:R/2))).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation ball := (@metric_closed_ball R V).
Variable l : R.
Local Notation K := (@aer_contact_gaussian R n l).
Local Notation measure := (set X -> \bar R).
Local Notation F := (@aer_contact_average R n K).
Local Notation cube := (@aer_contact_cube R n l).
Local Notation room := (@aer_contact_room R n l).
Hypothesis lp : 0 < l.

(** Source for [aer_contact_ball_constant]: blueprint eq:ct:bad-tail.
    The value of the Euclidean Gaussian at unit distance
    and unit scale. *)
Definition aer_contact_ball_constant := Z * E (-(1/2)).
Local Notation B := aer_contact_ball_constant.

(** Source for [aer_contact_ball_constant_pos]: blueprint eq:ct:bad-tail. *)
Lemma aer_contact_ball_constant_pos : 0 < B.
Proof.
have pos := real_trigonometry_pi_positive
  (circular_trig_basic (@CircularTrigonometry.laws R)).
apply: mulr_gt0; last exact (real_exponential_positive laws _).
exact (real_power_strictly_positive _ (mulr_gt0 (ltr0n R 2) pos)).
Qed.

Variable x : X.
Variable s : R.
Hypothesis sp : 0 < s.
Variable h : measure.
Hypothesis fh : @aer_contact_finite_measure R V h.
Let mh := aer_contact_is_measure fh.
Let profile (t : line) : line := Z * (s^+n)^-1 * @aer_contact_bell R (t/s).

Local Lemma value y : G s (x-y) = profile (mdist x y).
Proof. by rewrite /aer_gaussian aer_contact_difference_distance. Qed.

Local Lemma positive : 0 <= Z * (s^+n)^-1.
Proof.
apply: mulr_ge0; first exact (real_power_nonnegative _ _).
by rewrite invr_ge0 exprn_ge0 ?ltW.
Qed.

Local Lemma down (u w : R) :
    0 <= u -> u <= w -> profile w <= profile u.
Proof.
move=> up uw; apply: (ler_wpM2l positive).
have ip : 0 <= s^-1 by rewrite invr_ge0 ltW.
have le := ler_wpM2r ip uw.
have sq := lerXn2r 2 (mulr_ge0 up ip) (mulr_ge0 (le_trans up uw) ip) le.
by rewrite /aer_contact_bell real_exponential_order; lra.
Qed.

(** Source for [aer_contact_ball_mass]: blueprint eq:ct:bad-tail.
    The central term suffices for the lower bound on
    the convolution. *)
Theorem aer_contact_ball_mass :
    B * fine (h (ball x s)) <= s^+n * F h (x,s).
Proof.
have sn := exprn_gt0 n sp.
have bp := aer_contact_ball_constant_pos.
have val : profile s = B / s^+n.
  by rewrite /profile /B /aer_contact_bell divff ?gt_eqF // expr1n mulrAC.
have test y (hy : ball x s y) : B/s^+n <= K (x-y,s).
  rewrite -val; apply: (le_trans (@down _ _ (mdist_ge0 x y) hy)).
  rewrite -value; exact (@aer_contact_kernel_lower R n l lp _ _ sp).
have mb := @aer_contact_borel_sets R V _ fh (ball x s)
  (closed_borel_set (@metric_closed_ball_closed R V x s)).
have le := @real_total_integral_level_lower_bound R X h mh (ball x s)
  _ _ (B/s^+n) mb (divr_gt0 bp sn)
  (@aer_contact_gaussian_integral R n l lp h x s fh sp)
  (fun y => ltW (@aer_contact_gaussian_positive R n l (x-y) s lp sp)) test.
rewrite -(@aer_contact_finite_value R V h fh (ball x s)) -EFinM lee_fin in le.
by rewrite mulrAC ler_pdivrMr // [F h (x,s)*_]mulrC in le.
Qed.

Variable nu : measure.
Hypothesis fn : @aer_contact_finite_measure R V nu.
Hypothesis null : nu (~` cube) = 0%E.
Let mn := aer_contact_is_measure fn.
Variables J a : R.
Hypothesis jp : 0 < J.
Hypothesis ap : 0 <= a.
Hypothesis space : room x (J*s).
Let tail := E (-(J^+2/4))*2^+n.
Let f (y : X) := K (x-y,s) - tail * K (x-y,2*s).

Local Lemma upper y : cube y -> f y <= profile (mdist x y).
Proof.
move=> cy; rewrite /f lerBlDr -value.
apply: (@aer_contact_kernel_far R n l lp _ _ J _ sp (ltW jp)
  (ltW (@aer_gaussian_positive R V 0 s n sp (x-y))))=> z close.
have eq : z = 0.
  apply: contrapT=> neq; have nz : z != 0 by apply/eqP.
  by have := @aer_contact_other_images R n l lp x _ y z space cy nz;
    rewrite leNgt close.
by rewrite eq aer_contact_lattice_zero addr0; split=> //; exact: lexx.
Qed.

Local Lemma far y : cube y -> J*s < mdist x y -> f y <= 0.
Proof.
move=> cy dist; rewrite /f lerBlDr.
apply: (@aer_contact_kernel_far R n l lp _ _ J _ sp (ltW jp) (lexx _))=> z close.
case: (eqVneq z 0)=> ez.
- by rewrite ez aer_contact_lattice_zero addr0 aer_contact_difference_distance
    ltNge (ltW dist) in close.
- by have := @aer_contact_other_images R n l lp x _ y z space cy ez;
    rewrite leNgt close.
Qed.

(** Source for [aer_contact_bad_tail]: blueprint eq:ct:bad-tail.
    Apply the radial comparison to the central Euclidean
    term. All distant terms are bounded before summation.
    The remaining Gaussian has twice the original scale. *)
Theorem aer_contact_bad_tail :
    F h (x,s) <= a*F nu (x,s) ->
    (forall r, 0 < r <= J*s ->
      2*a*fine (nu (ball x r)) <= fine (h (ball x r))) ->
    F h (x,s) <= 2*a*tail*F nu (x,2*s).
Proof.
move=> cmp bad.
have cp : continuous profile.
  have ratio : continuous (fun t : line => (t/s : line)).
    move=> t; exact (@continuousM R line id (fun _ => s^-1) t
      (@cvg_id line (nbhs t)) (@cst_continuous line line _ t)).
  move=> t; exact (@continuousM R line (fun _ => Z*(s^+n)^-1)
    (fun z => @aer_contact_bell R (z/s)) t (@cst_continuous line line _ t)
    (@continuous_comp line line line _ _ t (@ratio t) (@aer_contact_bell_continuous R _))).
have tp : 0 < 2*s by move: sp; lra.
have fi := @real_total_integral_subtract R X _ mn _ _ _ _
  (@aer_contact_gaussian_integral R n l lp nu x s fn sp)
  (@real_total_integral_scale R X _ mn _ _ tail
    (@aer_contact_gaussian_integral R n l lp nu x _ fn tp)).
have gi := @aer_contact_gaussian_integral R n l lp h x s fh sp.
have below y : profile (mdist x y) <= K (x-y,s).
  by rewrite -value; exact (@aer_contact_kernel_lower R n l lp _ _ sp).
have price : 0 <= 2*a by move: ap; lra.
have le := @aer_contact_radial R V h nu fh fn cube null x (J*s) (2*a)
  (mulr_gt0 jp sp) price profile cp down bad f (fun y => K (x-y,s))
  upper far below _ _ (fun y => ltW (@aer_contact_gaussian_positive R n l
    (x-y) s lp sp)) fi gi.
by nra.
Qed.
End Bad.
