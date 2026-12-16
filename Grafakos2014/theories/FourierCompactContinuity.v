(** Grafakos (2014), Proposition 2.2.11(1)–(2), p. 109.
    The transform of a summable field supported in a bounded set
    has Borel components. The finite first moment gives a Lipschitz bound. *)
From mathcomp Require Import all_boot all_order all_algebra ring
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  EuclideanLebesgueDimensions RealMetricBackground Bilinear
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic VectorDaniellPairingMeasurability
  CircularTrigonometrySealed CircularScalarLipschitz
  LipschitzUP MetricLocalLipschitzContinuity BorelFunctionUP BorelFunctionBasic.
From Grafakos2014 Require Import FourierPhase FourierDerivative FourierSummability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FourierCompactContinuity.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation M := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Local Notation TF := (@grafakos_fourier_real_function R n).
Local Notation A := (@grafakos_fourier_angle R n).
Local Notation C := (@grafakos_fourier_cos R n).
Local Notation S := (@grafakos_fourier_sin R n).
Local Notation tau := (2*@CircularTrigonometry.half_period R).
Variable f : T -> M.
Variables (B a : R).
Hypotheses (hB : 0 <= B) (hOff : forall x, B < NX x -> f x = 0).
Hypotheses (hF : summable_real_functions Leb f) (hA : Int (fun x => `|f x|) a).
Local Notation M0 := (`|tau|*B*a).

Local Lemma phase_frequency_bound x v w :
  `|A v x-A w x| <= `|tau|*NX x*NX (v-w).
Proof.
have e : A v x-A w x = tau*euclidean_inner_product x (v-w).
  by rewrite /grafakos_fourier_angle (bilBr (@euclidean_inner_bilinear R n)) mulrBr.
rewrite e normrM -mulrA.
exact: (@ler_wpM2l R _ (normr_ge0 tau) _ _ (inner_cauchy hX x (v-w))).
Qed.

Local Lemma bounded_kernel_integral_difference (k : T -> T -> R) v w c d :
  (forall x, `|k v x-k w x| <= `|A v x-A w x|) ->
  Int (fun x => k v x*f x) c -> Int (fun x => k w x*f x) d ->
  `|c-d| <= M0*NX (v-w).
Proof.
move=> hk hv hw.
pose L := (`|tau|*B*NX (v-w)).
have hL := @real_total_integral_scale R T Leb hLeb _ _ L hA.
have hDiff := @real_total_integral_subtract R T Leb hLeb _ _ _ _ hv hw.
have hDom x : `|k v x*f x-k w x*f x| <= L*`|f x|.
  case: (leP (NX x) B)=> hx.
  2: by rewrite (@hOff x hx) !mulr0 subrr normr0 mulr0.
  rewrite -mulrBl normrM.
  apply: (@ler_wpM2r R _ (normr_ge0 (f x))).
  apply: le_trans (hk x) _.
  apply: le_trans (phase_frequency_bound x v w) _.
  apply: (@ler_wpM2r R _ (inner_norm_nonnegative hX (v-w))).
  exact: (@ler_wpM2l R _ (normr_ge0 tau) _ _ hx).
have [e [he hLe]] := @real_total_dominated_integral R T Leb hLeb _ _ _ hDiff.1 hL hDom.
have eD := EFin_inj (measure_integral_unique hDiff he).
have eM : L*a = M0*NX (v-w) by rewrite /L; ring.
exact: (eq_ind _ (fun z => `|z| <= M0*NX (v-w)) (eq_ind _ (fun z => `|e| <= z) hLe _ eM) _ (esym eD)).
Qed.

Theorem grafakos_2_2_11_compact_frequency_bound v w :
  `|(TF f v).1-(TF f w).1| <= M0*NX (v-w) /\
  `|(TF f v).2-(TF f w).2| <= M0*NX (v-w).
Proof.
have [hCv [hSv _]] := @grafakos_fourier_lone_integrable R n f a hF hA v.
have [hCw [hSw _]] := @grafakos_fourier_lone_integrable R n f a hF hA w.
split.
- exact: (@bounded_kernel_integral_difference C v w _ _
    (fun x => @circular_cosine_nonexpanding R (A v x) (A w x)) hCv hCw).
have h := @bounded_kernel_integral_difference S v w _ _
  (fun x => @circular_sine_nonexpanding R (A v x) (A w x)) hSv hSw.
have e : -(TF f v).2 - (-(TF f w).2) = -((TF f v).2-(TF f w).2).
  by ring.
by rewrite e normrN in h.
Qed.

Theorem grafakos_2_2_11_compact_transform_borel :
  is_borel_function (fun x : T => ((TF f x).1 : M)) /\
  is_borel_function (fun x : T => ((TF f x).2 : M)).
Proof.
have [_ [_ [ha _]]] := @grafakos_fourier_lone_integrable R n f a hF hA (0:T).
have ha0 := le_trans (normr_ge0 _) ha.
have hm0 : 0 <= M0 by rewrite !mulr_ge0 ?normr_ge0.
have hCont (g : T -> M) :
    (forall x y, `|g x-g y| <= M0*NX (x-y)) -> continuous g.
  move=> hg.
  apply: metric_local_lipschitz_continuous_whole=> x _.
  exists setT; split; first exact: filterT.
  exists (M0+1); split; first exact: ltr_wpDl hm0 (@ltr01 R).
  split; first exact: addr_ge0 hm0 ler01.
  move=> v w _ _; rewrite real_line_metric_distanceE inner_metric_distanceE.
  apply: le_trans (hg v w) _.
  by apply: ler_wpM2r; [exact: inner_norm_nonnegative|rewrite lerDl].
split; apply: continuous_borel_function; apply: hCont=> x y.
- exact: (@grafakos_2_2_11_compact_frequency_bound x y).1.
exact: (@grafakos_2_2_11_compact_frequency_bound x y).2.
Qed.
End FourierCompactContinuity.
