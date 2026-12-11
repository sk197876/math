(** Federer (1969), 5.2.10, p. 546, John's formulae. If chi is Hölder
    continuous with compact support and
      F(x) = int int_{O*(m,1)} |xi(w)| chi(x - w) dH^(m-1) xi dL^m w
    for m odd, then Lap^((m+1)/2) F = c(m) chi with
      c(m) = (-1)^((m-1)/2) (m-1)! H^(m-1)(S^(m-1))^2 beta_1(m,1);
    if
      F(x) = int int_{O*(m,1)} log|xi(w)| chi(x - w) dH^(m-1) xi dL^m w
    for m even, then Lap^(m/2) F = c(m) chi with
      c(m) = (-1)^((m-2)/2) 2^(m-2) [((m-2)/2)!]^2 H^(m-1)(S^(m-1))^2.
    The iterated integral is taken in Federer's order: the inner
    integral k(w) = int_{O*(m,1)} |xi(w)| dH^(m-1) xi, respectively
    int_{O*(m,1)} log|xi(w)| dH^(m-1) xi for w <> 0, is a number, the
    vector chi(x - w) is a constant factor of the inner integrand, and
    F = chi * k is the convolution of 5.2.7, p. 541. By
    LaplacianProjectionDual.v, k = beta_1(m,1) H^(m-1)(S^(m-1)) r,
    respectively k = H^(m-1)(S^(m-1)) (log o r + b) on R^m \ {0}; the
    formulae follow from those of LaplacianConvolutionPower.v and
    LaplacianLogShift.v. As there, chi takes values in a separable Banach
    space U. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates RealNormUP
  NormMetric
  CompleteMetricUP RealExponentialSealed RealPower VectorDaniellHypotheses
  EuclideanLebesgueDimensions MeasureUP PartialFunctionUP
  PartialFunctionBasic MeasurableFunctionUP MeasureIntegralUP
  MeasureSubsetIntegral MeasureIntegralUniqueness SummableRealFunctionUP
  EssentialKernelConvolutionUP EulerGamma EulerGammaHalfParameters
  EuclideanHomInnerCharts EuclideanOrthogonalInvariantMeasures
  HausdorffMeasure ProjectionBeta LaplacianOperator LaplacianConvolutionStep
  LaplacianConvolutionCritical LaplacianConvolutionPower LaplacianLogShift
  LaplacianProjectionSphere LaplacianProjectionDual.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section JohnFormulae.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R 1).
Local Notation ipP := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ipP).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation HomXY := (Hom X Y).
Local Notation MH := (inner_metric_space (@euclidean_hom_inner_productP R m 1)).
Local Notation HH := (@hausdorff_measure R MH (m - 1)).
Local Notation Ostar := (euclidean_orthogonal_projections R m 1).
Local Notation log := (@RealExponential.logarithm R).
Variable U : lmodType R.
Variable NU : U -> R.
Hypothesis hNU : is_real_norm NU.
Hypothesis hSepU : is_separable_normed_space hNU.
Hypothesis hCU : is_complete_metric_space (real_norm_metric_space hNU).
Local Notation scal := (fun (u : U) (a : R^o) => a *: u).
Local Notation conv f K g := (is_bilinear_kernel_convolution hNU scal f K g).

(** Source for [sphere_mass_positive]: Federer 3.2.13, p. 251:
    H^(m-1)(S^(m-1)) > 0. *)
Lemma sphere_mass_positive (hm : (0 < m)%N) : 0 < sphere_mass R m.
Proof.
rewrite (@sphere_mass_gamma R m hm); apply: divr_gt0; last first.
  exact: euler_gamma_positive.
by apply: mulr_gt0=> //; apply: exprn_gt0; exact: euler_gamma_positive.
Qed.

(** Source for [federer_5_2_10_john_odd]: Federer 5.2.10, p. 546, John's
    formula for m odd:
      Lap^((m+1)/2) F = (-1)^((m-1)/2) (m-1)! H^(m-1)(S^(m-1))^2
        beta_1(m,1) chi
    for F(x) = int int_{O*(m,1)} |xi(w)| chi(x - w) dH^(m-1) xi dL^m w;
    here k(w) is the inner integral and F = chi * k. *)
Theorem federer_5_2_10_john_odd (hodd : odd m) (f F : X -> U) (k : X -> R)
    (r beta delta : R) :
  0 < delta <= 1 -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, r < N x -> f x = 0) ->
  (forall w, is_measure_subset_integral HH Ostar
    (real_total_integrand (fun xi : HomXY => NY (xi w))) (k w)%:E) ->
  conv f (fun w => (k w : R^o)) F ->
  is_iterated_laplacian hNU (m.+1)./2 setT F
    (fun x => ((-1) ^+ (m.-1)./2 * (m.-1)`!%:R * sphere_mass R m ^+ 2
      * @projection_beta R m 1 (odd_gt0 hodd) 1%:E) *: f x).
Proof.
move=> hDelta hBeta hHol hOff hk hconv.
set hm := odd_gt0 hodd.
set C := @projection_beta R m 1 hm 1%:E * sphere_mass R m.
have hkw w : k w = C * N w.
  have h := federer_5_2_10_projection_integral hm w.
  by move: (measure_integral_unique (hk w) h)=> [->].
have hconv' : conv f (fun w => C * N w) F.
  by move: hconv; congr (conv f _ F); apply: funext=> w; rewrite hkw.
have hr : 0 <= `|r| by [].
have hOff' x : `|r| < N x -> f x = 0.
  by move=> hx; apply: hOff; exact: le_lt_trans (ler_norm r) hx.
have [M [beta' [delta' [hM hBound hMeas _ _]]]] :=
  holder_reduction hNU hDelta hBeta hHol hOff'.
have h1 : 0 < m%:R + (1 : R) by rewrite ltr_wpDl // ler0n.
have [g hg] := power_convolution_exists hSepU hCU hm hM hBound hOff' hMeas h1.
have hg' : conv f (fun w => (N w : R^o)) g.
  move: hg; congr (conv f _ g); apply: funext=> w.
  by rewrite real_power_one_exponent // inner_norm_nonnegative.
have hF := convolution_scale_unique hg' hconv'.
have hL := federer_5_2_10_odd_convolution hSepU hCU hodd hDelta hBeta hHol
  hOff hg'.
have hIt := iterated_laplacian_rescale (c := C) (f' := F) (fun x _ => hF x)
  hL.
apply: (iterated_laplacian_value_agreement _ hIt)=> x _.
rewrite scalerA /C; congr (_ *: _).
move: (@projection_beta R m 1 hm 1%:E) (sphere_mass R m) ((m.-1)`!%:R : R)
  ((-1) ^+ (m.-1)./2 : R)=> B S a s.
by ring.
Qed.

(** Source for [federer_5_2_10_john_even]: Federer 5.2.10, p. 546,
    John's formula for m even:
      Lap^(m/2) F = (-1)^((m-2)/2) 2^(m-2) [((m-2)/2)!]^2
        H^(m-1)(S^(m-1))^2 chi
    for F(x) = int int_{O*(m,1)} log|xi(w)| chi(x - w) dH^(m-1) xi dL^m w;
    here k(w) is the inner integral for w <> 0 and F = chi * k. *)
Theorem federer_5_2_10_john_even (hm : (0 < m)%N) (f F : X -> U)
    (k : X -> R) (r beta delta : R) :
  ~~ odd m -> 0 < delta <= 1 -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, r < N x -> f x = 0) ->
  (forall w, w != 0 -> is_measure_subset_integral HH Ostar
    (real_total_integrand (fun xi : HomXY => log (NY (xi w)))) (k w)%:E) ->
  conv f (fun w => (k w : R^o)) F ->
  is_iterated_laplacian hNU m./2 setT F
    (fun x => ((-1) ^+ (m - 2)./2 * 2 ^+ (m - 2) * ((m - 2)./2)`!%:R ^+ 2
      * sphere_mass R m ^+ 2) *: f x).
Proof.
move=> hev hDelta hBeta hHol hOff hk hconv.
have [c [_ hc]] := @federer_5_2_10_log_projection_integral R m hm.
have hS0 := sphere_mass_positive hm.
pose S := sphere_mass R m.
pose b := c / S.
have hkw w : w != 0 -> k w = S * (log (N w) + b).
  move=> hw; have h := hc w hw.
  move: (measure_integral_unique (hk w hw) h)=> [->].
  by rewrite /b /S; field; rewrite gt_eqF.
have hconv' : conv f (fun w => (S * (log (N w) + b) : R^o)) F.
  exact: (kernel_punctured_agreement hm hkw hconv).
have hr : 0 <= `|r| by [].
have hOff' x : `|r| < N x -> f x = 0.
  by move=> hx; apply: hOff; exact: le_lt_trans (ler_norm r) hx.
have [M [beta' [delta' [hM hBound hMeas _ _]]]] :=
  holder_reduction hNU hDelta hBeta hHol hOff'.
have [g hg] := log_shift_convolution_exists hSepU hCU b hm hM hBound
  hOff' hMeas.
have hF := convolution_scale_unique hg hconv'.
have hL := even_log_shift_convolution hSepU hCU hev hm hDelta hBeta hHol hOff
  hg.
have hIt := iterated_laplacian_rescale (c := S) (f' := F) (fun x _ => hF x)
  hL.
apply: (iterated_laplacian_value_agreement _ hIt)=> x _.
rewrite scalerA /S; congr (_ *: _).
move: (sphere_mass R m) ((-1) ^+ (m - 2)./2 : R) (2 ^+ (m - 2) : R)
  (((m - 2)./2)`!%:R : R)=> S' s p a.
by ring.
Qed.
End JohnFormulae.
