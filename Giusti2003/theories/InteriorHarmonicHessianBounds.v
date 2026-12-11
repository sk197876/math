(** Giusti (2003), section 10.2, equations (10.30)–(10.31).
    The interior comparison applies the gradient estimates to all
    directional derivatives. There is no separate normal column to
    recover in a full ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanCoordinateTopology FiniteCoordinates
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness Hom CoveringFamilyUP MetricClosedBalls
  NormDifferentialUP NormClassZeroArithmetic NormRegularity NormRegularityOperations
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms ConstantEllipticHarmonic
  EllipticDirectionalDerivative EllipticLocalMeasurability EllipticTestGradient
  EllipticL2 EllipticFiniteTestIntegrals ClassOneWeakHarmonic RegularityHomColumns
  CurrentMapDifferential MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasureIntegralAlmostEquality MeasureIntegralGraphEquivalence SummableRealFunctionUP
  PartialFunctionBasic MeasurableFunctionUP RadialHolderExtensionPolar
  RealPower RealPowerNaturalHausdorff RealPowerSuccessor RealPowerContinuity.
From Giusti2003 Require Import BoundarySquareRestriction BoundaryGradientMeanComparison DirichletGradientAssembly.
From Giusti2003 Require Import InteriorAffineHarmonicComparison InteriorHarmonicValueLipschitz
  InteriorHarmonicColumnLtwo BoundaryBoundedVolumeMoments.
From Federer Require Import EllipticHarmonicDirectional.
From Giusti2003 Require Import InteriorHarmonicGradientDecay InteriorHarmonicGradientOscillation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorUniformHarmonicHessianBounds.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation YT := (inner_metric_space hY).
Variables (A : S_m H R^o 2) (c M : R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Hypotheses (hcM : c <= M)
  (hM : (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M%:E)%E)
  (hStrong : @is_strong_ellipticity_bound R m k A c).
Local Notation D U f := (@current_map_differential R m k U f).
Local Notation e := (@coordinate_basis R m).
Local Notation B b t := (metric_open_ball b t).
Local Notation hmu b t := (measure_restrict_is_measure hm (B b t)).
Local Notation mu b t := (measure_restrict Leb (B b t)).
Local Notation I b t f b0 := (is_measure_integral (mu b t) (real_total_integrand f) b0%:E).
Local Notation mass t := (euclidean_unit_ball_volume R m*t^+m).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation exponent := (-((m%:R:R)/2)-1).

Local Notation vi U f i := (@elliptic_directional_derivative R m k U (e i) f).
Local Notation Hf U f i := (D U (vi U f i)).
Local Notation sq F := (fun x => \sum_(i < m) (NH (F i x))^+2).

Theorem giusti_10_30_interior_harmonic_hessian_decay_uniform :
  exists K : R, 0 <= K /\ forall (U : set X) (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (b : E) rho t (a : 'I_m -> R),
    0 < t -> t <= rho -> B b rho `<=` [set x : E | U x] ->
    (forall i, I b rho (fun x => (NH (Hf U f i x))^+2) (a i)) ->
    exists d, I b t (sq (fun i => Hf U f i)) d /\ 0 <= d <= K*(t/rho)^+m*(\sum_i a i).
Proof.
have [K [hK hDecay]] := @giusti_10_28_interior_harmonic_gradient_decay_uniform R m k A c M hcM hM hStrong.
exists K; split; first exact hK.
move=> U f hHarm b rho t a ht htR hU hA.
have hEx i : exists d, I b t (fun x => (NH (Hf U f i x))^+2) d /\ 0 <= d <= K*(t/rho)^+m*a i.
  have hv := @elliptic_harmonic_directional R m k U A (e i) f hHarm.
  have [d [_ [hd hD]]] := @hDecay U (vi U f i) hv b rho t (a i) ht htR hU (hA i).
  by exists d.
have [d hd] := choice hEx.
exists (\sum_i d i); split.
- exact: (@elliptic_finite_test_integrals_sum R E (mu b t) (hmu b t) 'I_m _ _ (fun i => (hd i).1)).
apply/andP; split.
- by apply: sumr_ge0=> i _; exact: (andP (hd i).2).1.
rewrite mulr_sumr.
by apply: ler_sum=> i _; exact: (andP (hd i).2).2.
Qed.

Theorem giusti_10_31_interior_harmonic_hessian_oscillation_uniform :
  exists K : R, 0 <= K /\ forall (U : set X) (hOpen : forall x, U x -> norm_domain_interior NX U x)
    (hUM : measure_measurable Leb (U : set E)) (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (b : E) rho t (a : 'I_m -> R) (L0 : 'I_m -> H),
    0 < t -> t <= rho -> B b rho `<=` [set x : E | U x] ->
    (forall i, I b rho (fun x => (NH (Hf U f i x-L0 i))^+2) (a i)) ->
    exists (avg : 'I_m -> 'I_m -> 'I_k -> R) d,
      (forall i l j, I b t (fun x => Hf U f i x (e l) j) (avg i l j*mass t)) /\
      I b t (sq (fun i x => Hf U f i x-build (avg i))) d /\
      0 <= d <= K*(t/rho)^+m.+2*(\sum_i a i).
Proof.
have [K [hK hOsc]] := @giusti_10_29_interior_harmonic_gradient_oscillation_uniform R m k A c M hcM hM hStrong.
exists K; split; first exact hK.
move=> U hOpen hUM f hHarm b rho t a L0 ht htR hU hA.
have hEx i : exists p : ('I_m -> 'I_k -> R) * R,
    (forall l j, I b t (fun x => Hf U f i x (e l) j) (p.1 l j*mass t)) /\
    I b t (fun x => (NH (Hf U f i x-build p.1))^+2) p.2 /\
    0 <= p.2 <= K*(t/rho)^+m.+2*a i.
  have hv := @elliptic_harmonic_directional R m k U A (e i) f hHarm.
  have [avg [d [hAvg [hd hD]]]] := @hOsc U hOpen hUM (vi U f i) hv b rho t (a i) (L0 i) ht htR hU (hA i).
  by exists (avg,d).
have [p hp] := choice hEx.
exists (fun i => (p i).1),(\sum_i (p i).2); split; first by move=> i; exact: (hp i).1.
split.
- exact: (@elliptic_finite_test_integrals_sum R E (mu b t) (hmu b t) 'I_m _ _ (fun i => (hp i).2.1)).
apply/andP; split.
- by apply: sumr_ge0=> i _; exact: (andP (hp i).2.2).1.
rewrite mulr_sumr.
by apply: ler_sum=> i _; exact: (andP (hp i).2.2).2.
Qed.
End InteriorUniformHarmonicHessianBounds.

Section InteriorHarmonicHessianBounds.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation YT := (inner_metric_space hY).
Variables (U : set X) (A : S_m H R^o 2) (c M : R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Hypotheses (hOpen : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set E)) (hcM : c <= M)
  (hM : (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M%:E)%E)
  (hStrong : @is_strong_ellipticity_bound R m k A c).
Local Notation D f := (@current_map_differential R m k U f).
Local Notation e := (@coordinate_basis R m).
Local Notation B b t := (metric_open_ball b t).
Local Notation hmu b t := (measure_restrict_is_measure hm (B b t)).
Local Notation mu b t := (measure_restrict Leb (B b t)).
Local Notation I b t f b0 := (is_measure_integral (mu b t) (real_total_integrand f) b0%:E).
Local Notation mass t := (euclidean_unit_ball_volume R m*t^+m).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation exponent := (-((m%:R:R)/2)-1).

Local Notation vi f i := (@elliptic_directional_derivative R m k U (e i) f).
Local Notation Hf f i := (D (vi f i)).
Local Notation sq F := (fun x => \sum_(i < m) (NH (F i x))^+2).

Theorem giusti_10_30_interior_harmonic_hessian_decay :
  exists K : R, 0 <= K /\ forall (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (b : E) rho t (a : 'I_m -> R),
    0 < t -> t <= rho -> B b rho `<=` [set x : E | U x] ->
    (forall i, I b rho (fun x => (NH (Hf f i x))^+2) (a i)) ->
    exists d, I b t (sq (fun i => Hf f i)) d /\ 0 <= d <= K*(t/rho)^+m*(\sum_i a i).
Proof.
have [K [hK hEstimate]] := @giusti_10_30_interior_harmonic_hessian_decay_uniform R m k A c M hcM hM hStrong.
exists K; split; first exact hK.
exact: (@hEstimate U).
Qed.

Theorem giusti_10_31_interior_harmonic_hessian_oscillation :
  exists K : R, 0 <= K /\ forall (f : X -> Y), is_constant_elliptic_harmonic U A f ->
  forall (b : E) rho t (a : 'I_m -> R) (L0 : 'I_m -> H),
    0 < t -> t <= rho -> B b rho `<=` [set x : E | U x] ->
    (forall i, I b rho (fun x => (NH (Hf f i x-L0 i))^+2) (a i)) ->
    exists (avg : 'I_m -> 'I_m -> 'I_k -> R) d,
      (forall i l j, I b t (fun x => Hf f i x (e l) j) (avg i l j*mass t)) /\
      I b t (sq (fun i x => Hf f i x-build (avg i))) d /\
      0 <= d <= K*(t/rho)^+m.+2*(\sum_i a i).
Proof.
have [K [hK hEstimate]] := @giusti_10_31_interior_harmonic_hessian_oscillation_uniform R m k A c M hcM hM hStrong.
exists K; split; first exact hK.
exact: (@hEstimate U hOpen hUM).
Qed.

End InteriorHarmonicHessianBounds.
