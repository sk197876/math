(** OpenAI (2026), proof of Proposition 4.3.
    Physical patches and envelope bounds on small nodes. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP FiniteSignedRealIntegral MeasureIntegralUniqueness
  RadonCompactScalarIntegral CompactSupportFunctionUP.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerNormInequalities RealNormUP NormMetric InnerNormTopologyAdapters
  NormClassZeroTopology NormDifferentialUP NormClassOneUP NormRegularity
  HilbertFormCompactness MetricClosedBalls EuclideanClosedBallCompact CoveringFamilyUP
  MeasureScaleIntegral MeasureRestriction MeasurePushforward RestrictedIntegralIdentity
  RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel
  NormCoordinateSystemUP TensorUP Hom MeasureSubsetIntegral RealMetricBackground
  RealSubsetIntegralGraph.
From OpenAI2026aer Require Import BaseDilation DilationBall CoordinateGradient MassVariation
  VariationOpen ScalarSelection ScalarScale RealIntegrals CompactCoordinates.
From OpenAI2026aer Require Import TotalVariation VariationTest.

From Federer Require Import NormMetricScaleContinuity.
From OpenAI2026aer Require Import InwardSignedWeight.

From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import SeparationDilation SeparationEnvelope SeparationDepth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmallDilation.
Variables (R : realType) (n m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation N := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).
Variables (a : T) (s : R).
Hypothesis sp : 0 < s.
Local Notation F := (aer_base_dilation a s).
Local Notation G := (aer_base_inverse a s).
Variables (x : Y) (r : R) (psi : T -> E).
Local Notation patch y u := ((fun z => psi (F z)) @` (B y u)).

(** Source for [aer_contact_small_outer]: blueprint
    eq:ct:bottom-sup. The enlarged support condition is
    imposed on the open ball in the original coordinates. *)
Lemma aer_contact_small_outer :
    psi @` (B (F x) (2*(s*r))) = patch x (2*r).
Proof.
by rewrite [2*(s*r)]mulrCA -(@aer_separation_dilation_open R m a s sp x (2*r)) image_comp.
Qed.

(** Source for [aer_contact_small_inner]: blueprint
    eq:ct:bottom-sup and eq:ct:group-budget. The majority
    for the radius r over four is on a ball of radius r
    over sixty-four. *)
Lemma aer_contact_small_inner (P : set X -> Prop) :
    (forall y, mdist x y <= r -> P (patch y (r/64))) ->
    forall z, @mdist R Y (F x) z <= s*r ->
      P (psi @` (B z (s*r/64))).
Proof.
move=> many z near.
have short : mdist x (G z) <= r.
  by rewrite -(ler_pM2l sp) -(aer_inward_scaled_distance a sp)
    (aer_base_inverseK a sp).
have same := @aer_separation_dilation_open R m a s sp (G z) (r/64).
rewrite (aer_base_inverseK a sp) mulrA in same.
by rewrite -same image_comp; exact (many _ short).
Qed.

(** Source for [aer_contact_small_inside]: blueprint
    eq:ct:node-hypotheses. Pass the inclusion of the
    fourfold enlargement to the compact physical chart. *)
Lemma aer_contact_small_inside (Z Q : set Y) :
    F @` Z `<=` Q -> C x (4*r) `<=` Z ->
    C (F x) (4*(s*r)) `<=` Q.
Proof.
move=> into room.
rewrite mulrCA -(@aer_separation_dilation_closed R m a s sp x (4*r)).
by move=> _ [y hy <-]; apply: into; exists y=> //; exact (room _ hy).
Qed.

Local Notation L := (@RealExponential.logarithm R).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation depth := (@aer_separation_depth R).
Local Notation env := (@aer_separation_envelope R).
Local Notation bottom := (@aer_separation_bottom R).

(** Source for [aer_contact_small_envelope]: blueprint
    eq:ct:small-envelope. Use the bound at index twice
    the generation on the whole interval of node radii. *)
Theorem aer_contact_small_envelope (i : nat) (N0 J b t : R) :
    0 <= N0 -> 0 <= J -> 1 <= t ->
    16+J*(20*N0+7) <= L t -> (L t)^+201 <= b -> b <= t ->
    (i <= depth N0 t)%N -> bottom b t/t^+2 <= r ->
    env J t (2*i) r <= exp0 (-(2*b)).
Proof.
move=> nn jn t1 high poly bt idx low.
have tp := lt_le_trans ltr01 t1.
have bn : 0 <= bottom b t :=
  ltW (real_exponential_positive (@RealExponential.laws R) _).
have lo : bottom b t/t^+4 <= r.
  apply: (le_trans _ low); apply: (ler_wpM2l bn).
  by rewrite (lef_pV2 (exprn_gt0 4 tp) (exprn_gt0 2 tp)); apply: ler_weXn2l.
have step : (2*i <= 2*depth N0 t+4)%N.
  exact (leq_trans (leq_mul (leqnn 2) idx) (leq_addr _ _)).
have large : 16+J*(20*N0+7)+2*0 <= L t by rewrite mulr0 addr0.
have [_ _ tiny _] := @aer_separation_small R N0 J 0 b t (2*i)%N r nn jn
  (lexx _) t1 large poly bt step lo.
by rewrite mulNr in tiny; exact (ltW tiny).
Qed.
End SmallDilation.
