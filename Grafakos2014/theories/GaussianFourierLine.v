(** Grafakos (2014), Example 2.2.9, pp. 108–109.
    The contour integral has the same value as at zero shift.
    Completing the square gives the Fourier transform on the line. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology num_normedtype normed_module ring.
From Federer Require Import RealMetricBackground MeasureIntegralUniqueness MeasureIntegralUP
  LebesgueScalarMeasure SummableRealFunctionUP SummableRealArithmetic EllipticEnergySums
  RealExponentialUP RealExponentialSealed RealTrigonometryUP TopologicalProductMaps
  CircularTrigonometryUP CircularTrigonometrySealed.
From Grafakos2014 Require Import GaussianNormalization GaussianContourDifferential
  GaussianContourContinuity GaussianContourBounds GaussianContourDerivativeIntegral
  GaussianContourShiftIntegral.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianFourierLine.
Variable R : realType.
Local Notation M := (real_line_metric R).
Local Notation P := [the topologicalType of (M*M)%type].
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation Int f a := (is_measure_integral L (real_total_integrand f) a%:E).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation cos := (@CircularTrigonometry.cosine R).
Local Notation sin := (@CircularTrigonometry.sine R).
Local Notation hE := (@RealExponential.laws R).
Local Notation hTrig := (circular_trig_basic (@CircularTrigonometry.laws R)).
Local Notation C := (@grafakos_gaussian_contour_real R).
Local Notation S := (@grafakos_gaussian_contour_imaginary R).
Local Notation Cd := (@grafakos_gaussian_contour_real_dt R).
Local Notation Sd := (@grafakos_gaussian_contour_imaginary_dt R).
Local Notation uC := (fun p : M*M => (C p.1 p.2 : M)).
Local Notation uS := (fun p : M*M => (S p.1 p.2 : M)).
Local Notation dC := (fun p : M*M => (Cd p.1 p.2 : M)).
Local Notation dS := (fun p : M*M => (Sd p.1 p.2 : M)).
Local Notation g := (fun t : R => exp (-pi*t^+2)).

Local Lemma contour_interval_bound (a b s : R) :
  s \in `[a,b] -> `|s| <= `|a|+`|b|.
Proof.
rewrite in_itv=> hs.
have hs' : a <= s <= b := hs.
have /andP [hsA hsB] := hs'.
have ha : -(`|a|) <= a by rewrite lerNl -normrN; exact: ler_norm.
have hb : b <= `|a|+`|b|.
  by apply: le_trans (ler_norm b) _; rewrite addrC lerDl normr_ge0.
rewrite ler_norml; apply/andP; split.
- apply: le_trans _ (le_trans ha hsA).
  by rewrite lerN2 lerDl normr_ge0.
exact: le_trans hsB hb.
Qed.

Local Lemma contour_shift_derivatives_zero s :
  Int (fun t : R => Cd t s) 0 /\ Int (fun t : R => Sd t s) 0.
Proof.
have [_ [_ [hc hs]]] := @grafakos_gaussian_contour_continuous R.
have slice_continuous (f : P -> M) : continuous f -> continuous (fun t : M => f (t,s)).
  move=> hf.
  have hi := @topological_pair_continuous M M M id (fun _ => s)
    (fun _ => cvg_id) (fun t => @cst_continuous M M s t).
  by move=> t; exact: (continuous_comp (@hi t) (@hf (t,s))).
have hBound t := @grafakos_2_2_9_gaussian_contour_bounds R `|s| t s (lexx _).
have hDer t := @grafakos_2_2_9_gaussian_contour_derivative_bounds R `|s| t s (lexx _).
split.
- exact: (@grafakos_2_2_9_horizontal_derivative_integral R
    (fun t => C t s) (fun t => Cd t s) `|s| (slice_continuous dC hc)
    (fun t => (@grafakos_2_2_9_gaussian_contour_derivatives R t s).1)
    (fun t => (hBound t).1) (fun t => (hDer t).1)).
exact: (@grafakos_2_2_9_horizontal_derivative_integral R
  (fun t => S t s) (fun t => Sd t s) `|s| (slice_continuous dS hs)
  (fun t => (@grafakos_2_2_9_gaussian_contour_derivatives R t s).2.1)
  (fun t => (hBound t).2) (fun t => (hDer t).2)).
Qed.

Local Lemma contour_shift_equal a b :
  a <= b ->
  (exists c : R, Int (fun t : R => C t a) c /\ Int (fun t : R => C t b) c) /\
  (exists d : R, Int (fun t : R => S t a) d /\ Int (fun t : R => S t b) d).
Proof.
move=> hab.
pose B := `|a|+`|b|.
have hB s : s \in `[a,b] -> `|s| <= B := @contour_interval_bound a b s.
have [hC [hS [hCd hSd]]] := @grafakos_gaussian_contour_continuous R.
have hNeg : continuous (fun p : M*M => (-Sd p.1 p.2 : M)).
  by move=> p; exact: (@continuousN R R^o P dS p (@hSd p)).
have hF t s : s \in `[a,b] ->
    `|C t s| <= @grafakos_gaussian_contour_envelope R B t /\
    `|S t s| <= @grafakos_gaussian_contour_envelope R B t.
  move=> hs; exact: (@grafakos_2_2_9_gaussian_contour_bounds R B t s (hB s hs)).
have hG t s : s \in `[a,b] ->
    `|-Sd t s| <= @grafakos_gaussian_contour_derivative_envelope R B t /\
    `|Cd t s| <= @grafakos_gaussian_contour_derivative_envelope R B t.
  move=> hs; rewrite normrN.
  have [hCd' hSd'] := @grafakos_2_2_9_gaussian_contour_derivative_bounds R B t s (hB s hs).
  by split.
have hZero s : Int (fun t : R => -Sd t s) 0.
  have h := @real_total_integral_scale R R L hL _ 0 (-1) (@contour_shift_derivatives_zero s).2.
  have e : (fun t : R => (-1)*Sd t s) = fun t : R => -Sd t s.
    by apply: funext=> t; rewrite mulN1r.
  by rewrite e mulr0 in h.
split.
- exact: (@grafakos_2_2_9_contour_shift_integral R uC (fun p => -Sd p.1 p.2) a b B
    hab hB hC hNeg (fun t s => (@grafakos_2_2_9_gaussian_contour_derivatives R t s).2.2.1)
    (fun t s hs => (hF t s hs).1) (fun t s hs => (hG t s hs).1) (fun s _ => hZero s)).
exact: (@grafakos_2_2_9_contour_shift_integral R uS dC a b B
  hab hB hS hCd (fun t s => (@grafakos_2_2_9_gaussian_contour_derivatives R t s).2.2.2)
  (fun t s hs => (hF t s hs).2) (fun t s hs => (hG t s hs).2)
  (fun s _ => (@contour_shift_derivatives_zero s).1)).
Qed.

Theorem grafakos_2_2_9_gaussian_contour_value s :
  Int (fun t : R => C t s) 1 /\ Int (fun t : R => S t s) 0.
Proof.
have eC : (fun t : R => C t 0) = g.
  apply: funext=> t; rewrite /grafakos_gaussian_contour_real expr0n // sub0r
    mulr0 (real_cosine_zero hTrig) mulr1.
  congr (exp _); ring.
have eS : (fun t : R => S t 0) = fun _ : R => 0.
  by apply: funext=> t; rewrite /grafakos_gaussian_contour_imaginary
    mulr0 (real_sine_zero hTrig) mulr0.
have hC0 := @grafakos_2_2_9_unit_gaussian_integral R.
have hS0 := @elliptic_zero_total_integral R R L hL.
rewrite -eC in hC0; rewrite -eS in hS0.
case: (leP 0 s)=> hs.
- have [[c [hCa hCb]] [d [hSa hSb]]] := @contour_shift_equal 0 s hs.
  have eC' := EFin_inj (measure_integral_unique hCa hC0).
  have eS' := EFin_inj (measure_integral_unique hSa hS0).
  by rewrite eC' in hCb; rewrite eS' in hSb.
have [[c [hCa hCb]] [d [hSa hSb]]] := @contour_shift_equal s 0 (ltW hs).
have eC' := EFin_inj (measure_integral_unique hCb hC0).
have eS' := EFin_inj (measure_integral_unique hSb hS0).
by rewrite eC' in hCa; rewrite eS' in hSa.
Qed.

Theorem grafakos_2_2_9_gaussian_fourier_line s :
  Int (fun t : R => g t*cos (2*pi*t*s)) (g s) /\
  Int (fun t : R => -g t*sin (2*pi*t*s)) 0.
Proof.
have [hC hS] := @grafakos_2_2_9_gaussian_contour_value s.
have hEC := @real_total_integral_scale R R L hL _ 1 (g s) hC.
have hES := @real_total_integral_scale R R L hL _ 0 (g s) hS.
have eG t : g s*exp (pi*(s^+2-t^+2)) = g t.
  rewrite -(real_exponential_add hE).
  congr (exp _); ring.
have eC : (fun t : R => g s*C t s) = (fun t => g t*cos (2*pi*t*s)).
  by apply: funext=> t; rewrite /grafakos_gaussian_contour_real mulrA eG.
have eS : (fun t : R => g s*S t s) = (fun t => -g t*sin (2*pi*t*s)).
  by apply: funext=> t; rewrite /grafakos_gaussian_contour_imaginary mulrA mulrN eG.
by rewrite eC mulr1 in hEC; rewrite eS mulr0 in hES.
Qed.
End GaussianFourierLine.
