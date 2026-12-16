(** OpenAI (2026), Proposition 4.3. Absorption of the
    two errors of Lemma 2.9 on the parent ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricSubsetBackground
  CompactMetricSubset CompactMetricFiniteRadon SubtypeCompactHausdorff
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral MeasureScaleIntegral SummableRealFunctionUP
  MeasureIntegralUniqueness RadonMeasureUP RadonBorelRegularity
  MeasurePushforward ProperMapUP RadonProperPushforward
  RadonWeightedPushforwardIntegral OpenSubspaceMeasure
  SubspaceBorelRegularMeasure RestrictedIntegralIdentity
  PartialZeroExtension MeasureIntegralGraphEquivalence
  FunctionLatticeUP CompactSupportFunctionUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From OpenAI2026aer Require Import ContactProbability ContactRadon GaussianDivergence.

From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  InnerNormedTopology NormMetricScaleContinuity.
From OpenAI2026aer Require Import ContactCell ContactRoom ContactWeight
  ContactTrace ContactPlacement.

From OpenAI2026aer Require Import ContactPlacementTests ContactChartBalls
  InwardSignedWeight GaussianKernel GaussianCutoff GaussianProbes SeparationTranslation SeparationLocalisation ContactCombination NearHitControl.

From Federer Require Import Hom RealPower RealExponentialUP RealExponentialSealed
  RealExponentialLaws CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationError.
Variables (R : realType) (n : nat).
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variable x : X.
Variable r : R.
Let l := 16*r.
Local Notation D := (@metric_closed_ball R V x (4*r)).
Local Notation B := [the metricType R of (@metric_subset R V D)].
Local Notation S := (@aer_contact_cube R n l).
Local Notation Z := [the metricType R of (@metric_subset R V S)].
Local Notation j := (fun z : Z => (val z : X)).
Local Notation centre := (@aer_contact_midpoint R n l).
Local Notation measure := (set X -> \bar R).
Local Notation compact_measure := (set Z -> \bar R).
Local Notation d := (@aer_contact_displacement R n x r).
Local Notation weight := (@aer_contact_placed_weight R n x r).
Variable a : R.
Local Notation place := (@aer_contact_placed_measure R n x r a).

Variables (rho P Q : measure).
Hypotheses (rp : 0 < r) (ap : 0 < a)
  (mr : is_measure rho) (rr : is_radon_measure rho)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q).
Local Notation tau := (@aer_contact_total R V rho P Q).
Local Notation I := (radon_value (place tau)).
Local Notation unshift := (fun z : Z => j z - d).
Local Notation v := (@radon_value R V).
Local Notation charge g := (a*(v rho g+v P g+v Q g)).
Variables (y : X) (s : R).
Hypothesis sp : 0 < s.
Local Notation W := (aer_gaussian_weight (y-d) s).
Local Notation GG := (@aer_gaussian R V y s n).

(** Source for [aer_separation_error_weight]: blueprint
    eq:ct:nearhit-bank. In the compact integral the centre
    and the variable undergo the same translation. *)
Lemma aer_separation_error_weight (f : X -> line) :
  continuous f -> (forall z, 0 <= f z) -> (forall z, ~ D z -> f z = 0) ->
  I (fun z => W f (unshift z)) = charge (W f).
Proof.
move=> cf pos off.
have ck := @euclidean_closed_metric_ball_compact R n x (4*r).
have pg := aer_gaussian_weight_test (y-d) ck cf off sp.
have ng z := @aer_gaussian_weight_nonnegative R n (y-d) s sp f z (pos z).
have fo z (out : ~ D z) : W f z = 0.
  by rewrite /aer_gaussian_weight /aer_local_gaussian (off _ out) !mul0r.
have mt := @aer_contact_total_measure R V rho P Q mr mp mq.
have rt := @aer_contact_total_radon R V rho P Q mr rr mp pr mq rq.
rewrite -(@aer_contact_total_test R V rho P Q mr rr mp pr mq rq _ (conj pg ng)).
exact (@aer_contact_placed_weight_test R n x r a rp ap tau mt rt (W f) pg.1 fo).
Qed.

Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z0 := (pow (2*pi) (-(n%:R/2))).

(** Source for [aer_separation_error]: blueprint
    eq:ct:nearhit-bank. Keep the uncut Euclidean Gaussian
    and a quarter of the density floor. *)
Theorem aer_separation_error (T M k gamma C J D0 : R)
    (f eta : X -> R) (df : R_n R n -> Hom (R_n R n) R^o) :
  let delta := E (-T) in
  1 <= T -> 402 <= L T -> 0 <= C -> 32*C <= L T ->
  0 < k -> (2+M+1)/k <= L T -> 0 <= gamma -> gamma <= E (-(k*T)) ->
  0 <= J -> 0 <= D0 -> 16*((C+J*D0)*Z0*5) <= L T ->
  M+1 <= L T -> 4*(2+n%:R+1+1) <= T ->
  r <= 1 -> delta <= s -> T*s <= r ->
  I (fun _ => 1) <= delta*r^+n*E (2*T) ->
  aer_chart_cutoff (y-d) D r f eta df -> (forall z, eta z <= D0/r) ->
  C*gamma*charge (W f) + J*charge (W eta) <=
    pow T (-M)/4*(I (fun z => GG (j z))+delta).
Proof.
move=> delta t1 big cn ct kp high gn small jn dn thick large dt r1 low room total cut cap.
have cz := @compact_metric_subset_whole R V S (@aer_contact_cube_compact R n l).
have cj := @aer_separation_unshift R n x r.
have ck := @euclidean_closed_metric_ball_compact R n x (4*r).
have [mt [rt _]] := @aer_contact_placed_laws R n x r a rp ap tau
  (@aer_contact_total_measure R V rho P Q mr mp mq)
  (@aer_contact_total_radon R V rho P Q mr rr mp pr mq rq).
have dp := ltW (real_exponential_positive (@RealExponential.laws R) (-T)).
have b := @aer_near_hit_control R n (y-d) T s r D f eta df Z unshift
  (place tau) cz cj mt rt J C D0 2 M k gamma delta t1 big cn ct kp high gn
  small jn dn thick large dt dp (introT andP (conj (ltW rp) r1)) low room
  total ck cut cap.
have fo z (out : ~ D z) := (aer_cutoff_outside cut out).1.
have eo z (out : ~ D z) := (aer_cutoff_outside cut out).2.
have one := aer_separation_error_weight (aer_chart_cutoff_continuous cut)
  (fun z => (andP (aer_cutoff_values cut z)).1) fo.
have two := aer_separation_error_weight (aer_cutoff_envelope cut) (aer_cutoff_positive cut) eo.
have same : (fun z : Z => GG (j z)) =
    (fun z : Z => @aer_gaussian R V (y-d) s n (unshift z)).
  by apply: funext=> z; exact (@aer_separation_translate_gaussian R n x r y s _).
by rewrite -one -two same.
Qed.
End SeparationError.
