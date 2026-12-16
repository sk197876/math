(** OpenAI (2026), Lemma 5.1. The residual exceptional measure. *)
From mathcomp Require Import finmap.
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
From Federer Require Import CountablyClosedFamilyUP CenteredBallCoverUP
  FiniteCoverMeasureBounds.
From OpenAI2026aer Require Import ContactCover ContactBad ContactPacking.

From Federer Require Import RealSubsetIntegralGraph RestrictedIntegralIdentity
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP
  CharacteristicFunctionUP CharacteristicFunctionSealed.
From OpenAI2026aer Require Import ContactIntegrals ContactFarRadon.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessResidual.
Variable R : realType.
Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation ball := (@metric_closed_ball R V).
Variable l : R.
Local Notation K := (@aer_contact_gaussian R n l).
Local Notation measure := (set X -> \bar R).
Local Notation F := (@aer_contact_average R n K).
Local Notation cube := (@aer_contact_cube R n l).
Local Notation room := (@aer_contact_room R n l).
Local Notation cell := (@aer_contact_cell R n l).
Local Notation P := (@aer_contact_packing_constant R n).
Local Notation B := (@aer_contact_ball_constant R n).
Variable mu : measure.
Hypothesis lp : 0 < l.
Hypothesis fm : @aer_contact_finite_measure R V mu.
Hypothesis rm : is_radon_measure mu.
Let mm := aer_contact_is_measure fm.
Local Notation cut D := (measure_restrict mu D).
Variable x : X.
Variable s : R.
Hypothesis sp : 0 < s.
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation law := (@CharacteristicFunction.laws R X).
Local Notation test D := (fun z : X => chi D z * K (x-z,s)).
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_excess_finite_cut]: blueprint ex:bottom.
    The chosen subset need only be Borel. *)
Lemma aer_excess_finite_cut D :
    borel_set D -> @aer_contact_finite_measure R V (cut D).
Proof.
move=> bd.
have [me [re le]] := @aer_contact_far_restriction R n mu D mm rm bd.
constructor; first exact me.
- exact (@borel_regular_borel_measurable R V _ me (radon_borel_regular me re)).
exact (le_lt_trans (le _) (aer_contact_finite fm)).
Qed.

(** Source for [aer_excess_average_cut]: blueprint ex:bottom.
    This is the ambient test by the restricted Gaussian. *)
Lemma aer_excess_average_cut D :
    borel_set D -> int (test D) (F (cut D) (x,s)).
Proof.
move=> bd.
have sub := (@restricted_integral_zero_extension_iff R X mu mm D _ _
  (@aer_contact_borel_sets R V _ fm _ bd)).1
  (@aer_contact_gaussian_integral R n l lp _ x s (aer_excess_finite_cut bd) sp).
have on z (dz : D z) : chi D z * K (x-z,s) = K (x-z,s).
  by rewrite (characteristic_on_set (law _) dz) mul1r.
have off z (dz : ~ D z) : chi D z * K (x-z,s) = 0.
  by rewrite (characteristic_off_set (law _) dz) mul0r.
exact ((@real_subset_integral_total R X mu D (fun z => K (x-z,s))
  (test D) _ on off).1 sub).
Qed.

(** Source for [aer_excess_average_sub]: blueprint ex:bottom. *)
Lemma aer_excess_average_sub D :
    borel_set D -> F (cut D) (x,s) <= F mu (x,s).
Proof.
move=> bd.
apply: (@real_total_integral_le R X mu mm _ _ _ _ (aer_excess_average_cut bd)
  (@aer_contact_gaussian_integral R n l lp mu x s fm sp))=> z.
case: (pselect (D z))=> dz.
- by rewrite (characteristic_on_set (law _) dz) mul1r.
rewrite (characteristic_off_set (law _) dz) mul0r.
exact (ltW (@aer_contact_gaussian_positive R n l _ _ lp sp)).
Qed.

(** Source for [aer_excess_average_twice]: blueprint ex:bottom.
    The loss under doubling is the volume ratio. *)
Lemma aer_excess_average_twice :
    F mu (x,s) <= 2^+n * F mu (x,2*s).
Proof.
have st : s <= 2*s by move: sp; lra.
have tp := lt_le_trans sp st.
have sum := @real_total_integral_scale R X _ mm _ _ (2^+n)
  (@aer_contact_gaussian_integral R n l lp _ x _ fm tp).
apply: (@real_total_integral_le R X mu mm _ _ _ _
  (@aer_contact_gaussian_integral R n l lp _ x s fm sp) sum)=> z.
have le := @aer_contact_kernel_dilate R n l lp (x-z) _ _ sp st.
by rewrite mulfK ?(gt_eqF sp) in le.
Qed.

Variable J : R.
Let tail := E (-(J^+2/4))*2^+n.

(** Source for [aer_excess_residual]: blueprint ex:bottom.
    Outside the neighbourhood of H, all contributions from
    H have Gaussian decay at distance J times the scale. *)
Theorem aer_excess_residual D H :
    0 < J -> room x (J*s) -> mu (~` cube) = 0%E ->
    borel_set D -> borel_set (D `\` H) -> ball x (J*s) `<=` ~` H ->
    F (cut D) (x,s) <= tail*F mu (x,2*s) + F (cut (D `\` H)) (x,s).
Proof.
move=> jp space null bd br away.
have tp := mulr_gt0 (ltr0n R 2) sp.
have sum := @real_total_integral_scale R X _ mm _ _ tail
  (@aer_contact_gaussian_integral R n l lp _ x _ fm tp).
apply: (@aer_contact_integral_le_on R V _ fm cube _ _ _ _ null
  (aer_excess_average_cut bd)
  (real_total_integral_add mm sum (aer_excess_average_cut br)))=> z cz.
have pos := ltW (@aer_contact_gaussian_positive R n l (x-z) _ lp sp).
have ge := mulr_ge0 (ltW (real_exponential_positive laws (-(J^+2/4))))
  (exprn_ge0 n (ler0n R 2)).
have tailn := mulr_ge0 ge (ltW (@aer_contact_gaussian_positive R n l (x-z) _ lp tp)).
case: (pselect (D z))=> dz; last first.
  have out : ~ (D `\` H) z by move=> [in0 _]; exact (dz in0).
  by rewrite (characteristic_off_set (law _) dz)
    (characteristic_off_set (law _) out) !mul0r addr0.
rewrite (characteristic_on_set (law _) dz) mul1r.
case: (pselect ((D `\` H) z))=> rz.
- by rewrite (characteristic_on_set (law _) rz) mul1r lerDr.
rewrite (characteristic_off_set (law _) rz) mul0r addr0.
rewrite -[leRHS]add0r.
apply: (@aer_contact_kernel_far R n l lp _ _ J _ sp (ltW jp) (lexx _))=> u close.
case: (eqVneq u 0)=> eu.
- rewrite eu aer_contact_lattice_zero addr0 aer_contact_difference_distance in close.
  by exfalso; apply: rz; split=> //; exact (away _ (ltW close)).
by have := @aer_contact_other_images R n l lp x _ z u space cz eu;
  rewrite leNgt close.
Qed.
End ExcessResidual.
