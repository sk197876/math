(** Federer (1969), 5.2.10, p. 546: the Laplacians of the convolutions
    of a Hölder continuous function chi with compact support with the
    kernels r^(2-m), log o r, r and log o r, where r(x) = |x|:
      r^(2-m) * chi is of class 2,
        D_i (r^(2-m) * chi)(x) = int (2-m) w_i |w|^(-m) chi(x-w) dL^m w,
        Lap (r^(2-m) * chi) = (2-m) H^(m-1)(S^(m-1)) chi;
      Lap [(log o r) * chi] = H^1(S^1) chi if m = 2;
      Lap^((m+1)/2) (r * chi) = (-1)^((m-1)/2) (m-1)! H^(m-1)(S^(m-1)) chi
        if m is odd;
      Lap^(m/2) [(log o r) * chi]
        = (-1)^((m-2)/2) 2^(m-2) [((m-2)/2)!]^2 H^(m-1)(S^(m-1)) chi
        if m is even.
    Federer states these for chi : R^m -> R^(n-m); here chi takes values
    in any separable Banach space U, of which R^(n-m) is an instance, and
    the product of a vector u and a real kernel value a is a u. Hölder
    continuity means h_delta(chi) <= beta for some 0 < delta <= 1. The
    number H^(m-1)(S^(m-1)) is written [sphere_mass R m]; see
    [sphere_massE] in LaplacianConvolutionCritical.v. The proof proceeds
    as Federer indicates: by 5.2.7 each Laplacian of a convolution with
    r^lambda, lambda > 2 - m, is the convolution with Lap r^lambda, and
    the last Laplacian is the critical case of LaplacianConvolutionCritical.v,
    with the constants of 5.2.10, p. 545. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring zify.
From Federer Require Import Hom TensorUP GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness FiniteCoordinates
  RealNormUP NormMetric CompleteMetricUP NormDifferentialUP NormClassOneUP
  NormRegularity NormRegularityOperations NormBoundedBilinearUP
  NormPartialDerivative RealExponentialUP RealExponentialSealed RealPower
  RealPowerSuccessor RealPowerNaturalHausdorff VectorDaniellHypotheses
  EuclideanLebesgueDimensions MeasureUP PartialFunctionUP
  PartialFunctionBasic MeasurableFunctionUP MeasureVectorIntegralUP
  TotalVectorIntegralArithmetic LocallyIntegrableVectorFieldUP
  EssentialHomogeneityUP EssentialKernelConvolutionUP
  EssentialKernelLocalIntegral EssentialKernelConvolutionExistence
  LocalUniquenessExample LaplacianOperator LaplacianRadialProfile
  LaplacianRadialPower LaplacianRadialIterated LaplacianKernelHomogeneity
  LaplacianConvolutionStep LaplacianConvolutionCritical.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ConvolutionPower.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ipP := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ipP).
Local Notation hN := (inner_norm_real_norm ipP).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hmu := (euclidean_lebesgue_is_measure R m).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation log := (@RealExponential.logarithm R).
Variable U : lmodType R.
Variable NU : U -> R.
Hypothesis hNU : is_real_norm NU.
Hypothesis hSepU : is_separable_normed_space hNU.
Hypothesis hCU : is_complete_metric_space (real_norm_metric_space hNU).
Local Notation UT := (real_norm_metric_space hNU).
Local Notation scal := (fun (u : U) (a : R^o) => a *: u).
Local Notation conv f K g := (is_bilinear_kernel_convolution hNU scal f K g).

(** Source for [holder_exponent_half]: Federer 5.2.10, p. 546: a
    bounded function with h_delta(chi) <= beta, 0 < delta <= 1, has
    h_(delta/2)(chi) <= beta + 2 M, where M bounds |chi|. This reduces
    the case delta = 1 to the exponents 0 < delta < 1 of 5.2.8. *)
Lemma holder_exponent_half (f : X -> U) (beta delta M : R) :
  0 < delta <= 1 -> 0 <= beta -> 0 <= M -> (forall z, NU (f z) <= M) ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  forall x y,
    NU (f x - f y) <= (beta + 2 * M) * real_power (N (x - y)) (delta / 2).
Proof.
move=> /andP[hd0 hd1] hb hM hBound hHol x y.
have hh : 0 < delta / 2 by rewrite divr_gt0.
have hd : 0 <= N (x - y) := inner_norm_nonnegative ipP _.
move: (hHol x y) hd; move: (N (x - y))=> d hHd hd.
have hq := real_power_nonnegative d (delta / 2).
have hbM : 0 <= beta + 2 * M by rewrite addr_ge0 // mulr_ge0.
have [hle|hgt] := lerP d 1.
  have hq1 : real_power d (delta / 2) <= 1.
    by have := real_power_monotone hd hle hh; rewrite real_power_one_base.
  have hsq : real_power d delta <= real_power d (delta / 2).
    have -> : real_power d delta = real_power d (delta / 2) ^+ 2.
      rewrite -(real_power_natural_exponent 2 hq).
      rewrite real_power_positive_iterate ?ltr0n //.
      by congr real_power; field.
    by rewrite expr2 ler_piMr.
  apply: (le_trans hHd); apply: (le_trans (ler_wpM2l hb hsq)).
  by rewrite ler_wpM2r // lerDl mulr_ge0.
have hq1 : 1 <= real_power d (delta / 2).
  by have := real_power_monotone ler01 (ltW hgt) hh;
    rewrite real_power_one_base.
have hT := real_seminorm_triangle hNU.1 (f x) (- f y).
rewrite (real_seminorm_negate hNU.1) in hT.
have h2 : NU (f x - f y) <= 2 * M.
  by move: (hBound x) (hBound y) hT; move: (NU (f x)) (NU (f y))
    (NU (f x - f y))=> a b c ha hb' hc; lra.
apply: (le_trans h2); apply: (@le_trans _ _ ((beta + 2 * M) * 1)).
  by rewrite mulr1 lerDr.
exact: ler_wpM2l.
Qed.

(** Source for [odd_iteration_constant]: Federer 5.2.10, p. 545, for
    m = 2k + 1: prod_(i<k) (1 - 2i)(m - 1 - 2i) times (2 - m) equals
    (-1)^k (m-1)!. *)
Lemma odd_iteration_constant (k : nat) : m = (k.*2).+1 ->
  power_iteration_constant m (1 : R) k * (2 - m%:R) =
    (-1) ^+ k * (m.-1)`!%:R.
Proof.
move=> hmk.
have hmR : m%:R = 2 * k%:R + 1 :> R by rewrite hmk -natr1 -mul2n natrM.
have hm1 : m.-1 = k.*2 by rewrite hmk.
rewrite /power_iteration_constant big_split /=.
rewrite [\prod_(i < k) (_ - 2 + 1 - _)](eq_bigr
  (fun i : 'I_k => 2 * k%:R - 2 * i%:R)); last first.
  by move=> i _; rewrite hmR; ring.
have hp : \prod_(i < k.+1) (1 - 2 * i%:R : R) =
    (\prod_(i < k) (1 - 2 * i%:R)) * (1 - 2 * k%:R).
  by rewrite big_ord_recr.
rewrite double_product_reverse hm1 -(odd_constant_identity R k) hp hmR.
ring.
Qed.

(** Source for [even_iteration_constant]: Federer 5.2.10, p. 545, for
    m = 2j + 4: (m - 2) prod_(i<j) (-2 - 2i)(m - 4 - 2i) times (2 - m)
    equals (-1)^(j+1) 2^(m-2) [(j+1)!]^2. *)
Lemma even_iteration_constant (j : nat) : m = (2 * j + 4)%N ->
  (m%:R - 2) * power_iteration_constant m (-2 : R) j * (2 - m%:R) =
    (-1) ^+ j.+1 * 2 ^+ (m - 2) * (j.+1)`!%:R ^+ 2.
Proof.
move=> hmn.
have hmR : m%:R = 2 * j%:R + 4 :> R by rewrite hmn natrD natrM.
have hm2' : (m - 2)%N = (j.*2).+2 by rewrite hmn -mul2n; lia.
rewrite /power_iteration_constant big_split /=.
rewrite [\prod_(i < j) (_ - 2 + -2 - _)](eq_bigr
  (fun i : 'I_j => 2 * j%:R - 2 * i%:R)); last first.
  by move=> i _; rewrite hmR; ring.
rewrite double_product_reverse negative_double_product hm2' factS natrM.
by rewrite !exprS -addnn exprD hmR -natr1; ring.
Qed.

(** Source for [power_kernel_critical]: Federer 5.2.10, p. 546: the
    kernel r^(2-m) satisfies the hypotheses of the critical case, with
    D_i r^(2-m)(w) = (2-m) w_i |w|^(-m) and c = 2 - m. *)
Lemma power_kernel_critical :
  [/\ forall i (w : X), w != 0 ->
      has_norm_partial_derivative (fun t : R^o => `|t|)
        (fun x => (real_power (N x) (2 - m%:R) : R^o)) w i
        ((2 - m%:R) * w i * real_power (N w) (- m%:R)),
    forall i, kernel_positively_homogeneous (1 - m%:R)
      (fun w : X => ((2 - m%:R) * w i * real_power (N w) (- m%:R) : R^o)),
    is_laplacian hR punctured
      (fun x => (real_power (N x) (2 - m%:R) : R^o)) (fun _ => 0) &
    forall u : X, N u = 1 ->
      \sum_i u i * ((2 - m%:R) * u i * real_power (N u) (- m%:R)) =
        2 - m%:R].
Proof.
split.
- move=> i w hw; have h := radial_power_partial (2 - m%:R) i hw.
  have hE : 2 - m%:R - 2 = - m%:R :> R by ring.
  by rewrite hE in h.
- move=> i; have -> : 1 - m%:R = - m%:R + 1 :> R by ring.
  exact: radial_coordinate_homogeneous.
- apply: (laplacian_value_agreement _ (federer_5_2_10_power m (2 - m%:R))).
  move=> x _; have hE : m%:R - 2 + (2 - m%:R) = 0 :> R by ring.
  by rewrite hE mulr0 mul0r.
- by move=> u hu; exact: radial_coordinate_sphere.
Qed.

(** Source for [log_kernel_critical]: Federer 5.2.10, p. 546: for
    m = 2 the kernel log o r satisfies the hypotheses of the critical
    case, with D_i (log o r)(w) = w_i |w|^(-2) and c = 1. *)
Lemma log_kernel_critical : m = 2%N ->
  [/\ is_essentially_homogeneous_kernel N (2 - m%:R)
      (fun x : X => (log (N x) : R^o)),
    forall i, kernel_positively_homogeneous (1 - m%:R)
      (fun w : X => (1 * w i * real_power (N w) (-2) : R^o)),
    is_laplacian hR punctured (fun x => (log (N x) : R^o)) (fun _ => 0) &
    forall u : X, N u = 1 ->
      \sum_i u i * (1 * u i * real_power (N u) (-2)) = 1].
Proof.
move=> hm2; have hmR : m%:R = 2 :> R by rewrite hm2.
split.
- have hE : 2 - m%:R = 0 :> R by rewrite hmR subrr.
  by rewrite hE; exact: radial_log_essential.
- move=> i; have -> : 1 - m%:R = -2 + 1 :> R by rewrite hmR; ring.
  exact: radial_coordinate_homogeneous.
- apply: (laplacian_value_agreement _ (federer_5_2_10_log R m)).
  by move=> x _; rewrite hmR subrr mul0r.
- by move=> u hu; exact: radial_coordinate_sphere.
Qed.

Section Input.
Variables (f : X -> U) (r M : R).
Hypotheses (hm : (0 < m)%N) (hr : 0 <= r) (hM : 0 <= M).
Hypothesis hBound : forall z, NU (f z) <= M.
Hypothesis hOff : forall x, r < N x -> f x = 0.
Hypothesis hMeas : is_measure_measurable_function mu
  (partial_function_total (fun x => (f x : UT))).

(** Source for [power_convolution_exists]: Federer 5.2.7, p. 542:
    chi * r^lambda exists for lambda > -m. *)
Lemma power_convolution_exists (lambda : R) : 0 < m%:R + lambda ->
  exists h, conv f (fun w => (real_power (N w) lambda : R^o)) h.
Proof.
move=> hdeg.
have hC0 := (norm_class_zeroP hN hR punctured _).1
  (federer_5_2_10_power_smooth m lambda 0).
have hLoc := essential_kernel_compact_norm_integral hR hm hdeg hC0
  (radial_power_essential m lambda).
exact: (bilinear_kernel_convolution_exists (scalar_pairing_bounded hNU) hM
  hBound hOff hSepU (scalar_norm_separable R) hSepU hCU hMeas hLoc).
Qed.

(** Source for [convolution_scale_unique]: Federer 5.2.7, p. 542:
    chi * (a K) = a (chi * K). *)
Lemma convolution_scale_unique (K : X -> R^o) (a : R) (h h1 : X -> U) :
  conv f K h -> conv f (fun w => a * K w) h1 -> forall x, h1 x = a *: h x.
Proof.
move=> hK hK1 x.
have hs := total_vector_integral_scale hmu a (hK x).
have hE : (fun w => (a *: scal (f (x - w)) (K w) : UT)) =
    (fun w => (scal (f (x - w)) (a * K w) : UT)).
  by apply: funext=> w; rewrite /= scalerA.
rewrite hE in hs.
exact: (measure_vector_integral_unique (hK1 x) hs).
Qed.

(** Source for [convolution_power_iteration]: Federer 5.2.10, p. 546,
    "proceeding in the above manner": if m + lambda - 2i > 2 for i < j,
    then Lap^j (chi * r^lambda) = c chi * r^(lambda - 2j) with the
    constant c of Lap^j r^lambda = c r^(lambda - 2j). *)
Lemma convolution_power_iteration (lambda : R) (j : nat) (g : X -> U) :
  (forall i, (i < j)%N -> 2 < m%:R + lambda - 2 * i%:R) ->
  conv f (fun w => (real_power (N w) lambda : R^o)) g ->
  exists h, conv f (fun w => (real_power (N w) (lambda - 2 * j%:R) : R^o)) h
    /\ is_iterated_laplacian hNU j setT g
      (fun x => power_iteration_constant m lambda j *: h x).
Proof.
elim: j=> [|j IH] hdeg hconv.
  exists g; split; first by rewrite mulr0n mulr0 subr0.
  by move=> x _; rewrite /power_iteration_constant big_ord0 scale1r.
have [h [hc hit]] := IH (fun i hi => hdeg i (leqW hi)) hconv.
have hd : 2 < m%:R + (lambda - 2 * j%:R).
  by rewrite addrA; exact: hdeg j (ltnSn j).
have [h1 [hc1 hl1]] := convolution_laplacian_step hSepU hCU hm hd hr hM
  hBound hOff hMeas (federer_5_2_10_power_smooth m _)
  (radial_power_essential m _) (federer_5_2_10_power m _) hc.
have hd2 : 0 < m%:R + (lambda - 2 * j%:R - 2).
  by move: hd; move: (m%:R) (lambda - 2 * j%:R)=> a b ha; lra.
have [h2 hc2] := power_convolution_exists hd2.
have hh1 := convolution_scale_unique hc2 hc1.
exists h2; split.
  have -> : lambda - 2 * j.+1%:R = lambda - 2 * j%:R - 2.
    by rewrite -natr1; ring.
  exact: hc2.
apply: (iterated_laplacian_succ hit).
have hS := laplacian_rescale (c := power_iteration_constant m lambda j)
  (f' := fun x => power_iteration_constant m lambda j *: h x)
  (fun x _ => erefl) hl1.
apply: (laplacian_value_agreement _ hS)=> x _.
rewrite hh1 scalerA /power_iteration_constant big_ord_recr /=.
by congr (_ *: _); ring.
Qed.
End Input.

(** Source for [power_critical_convolution]: Federer 5.2.10, p. 546,
    for 0 < delta < 1. *)
Lemma power_critical_convolution (f g : X -> U) (r beta delta : R) :
  (0 < m)%N -> 0 <= r -> 0 < delta < 1 -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, r < N x -> f x = 0) ->
  conv f (fun w => (real_power (N w) (2 - m%:R) : R^o)) g ->
  exists G : 'I_m -> X -> U,
    (forall i, conv f
      (fun w => (2 - m%:R) * w i * real_power (N w) (- m%:R)) (G i)) /\
    (forall i x, has_norm_partial_derivative NU g x i (G i x)) /\
    is_laplacian hNU setT g (fun x => ((2 - m%:R) * sphere_mass R m) *: f x).
Proof.
move=> hm hr hDelta hBeta hHol hOff hconv.
have [hP hH hL hS] := power_kernel_critical.
exact: (critical_convolution_laplacian hSepU hCU hm hr hDelta hBeta hHol hOff
  (federer_5_2_10_power_smooth m _) (radial_power_essential m _) hP hH hL hS
  hconv).
Qed.

(** Source for [holder_reduction]: Federer 5.2.10, p. 546: a Hölder
    continuous function with compact support, 0 < delta <= 1, is bounded,
    measurable, and Hölder continuous with an exponent in ]0,1[. *)
Lemma holder_reduction (f : X -> U) (r beta delta : R) :
  0 < delta <= 1 -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, r < N x -> f x = 0) ->
  exists M beta' delta', [/\ 0 <= M, forall z, NU (f z) <= M,
    is_measure_measurable_function mu
      (partial_function_total (fun x => (f x : UT))),
    0 < delta' < 1 & 0 <= beta' /\
    forall x y, NU (f x - f y) <= beta' * real_power (N (x - y)) delta'].
Proof.
move=> hDelta hBeta hHol hOff.
have [hd0 hd1] := andP hDelta.
have [[M [hM hBound]] hMeas] := holder_compact_bounded hNU hd0 hBeta hHol hOff.
exists M, (beta + 2 * M), (delta / 2); split=> //.
  by rewrite divr_gt0 //=; lra.
split; first by rewrite addr_ge0 // mulr_ge0.
exact: holder_exponent_half.
Qed.

(** Source for [federer_5_2_10_convolution]: Federer 5.2.10, p. 546:
    if chi is Hölder continuous with compact support, then r^(2-m) * chi
    is of class 2,
      D_i (r^(2-m) * chi)(x) = int (2-m) w_i |w|^(-m) chi(x-w) dL^m w,
      Lap (r^(2-m) * chi) = (2-m) H^(m-1)(S^(m-1)) chi. *)
Theorem federer_5_2_10_convolution (f g : X -> U) (r beta delta : R) :
  (0 < m)%N -> 0 < delta <= 1 -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, r < N x -> f x = 0) ->
  conv f (fun w => (real_power (N w) (2 - m%:R) : R^o)) g ->
  exists G : 'I_m -> X -> U,
    (forall i, conv f
      (fun w => (2 - m%:R) * w i * real_power (N w) (- m%:R)) (G i)) /\
    (forall i x, has_norm_partial_derivative NU g x i (G i x)) /\
    is_laplacian hNU setT g (fun x => ((2 - m%:R) * sphere_mass R m) *: f x).
Proof.
move=> hm hDelta hBeta hHol hOff hconv.
have hr : 0 <= `|r| by [].
have hOff' x : `|r| < N x -> f x = 0.
  by move=> hx; apply: hOff; exact: le_lt_trans (ler_norm r) hx.
have [M [beta' [delta' [_ _ _ hDelta' [hBeta' hHol']]]]] :=
  holder_reduction hDelta hBeta hHol hOff'.
exact: (power_critical_convolution hm hr hDelta' hBeta' hHol' hOff' hconv).
Qed.

(** Source for [federer_5_2_10_log_convolution]: Federer 5.2.10, p. 546:
    if m = 2 and chi is Hölder continuous with compact support, then
    (log o r) * chi is of class 2,
      D_i [(log o r) * chi](x) = int w_i |w|^(-2) chi(x-w) dL^2 w,
      Lap [(log o r) * chi] = H^1(S^1) chi. *)
Theorem federer_5_2_10_log_convolution (f g : X -> U) (r beta delta : R) :
  m = 2%N -> 0 < delta <= 1 -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, r < N x -> f x = 0) ->
  conv f (fun w => (log (N w) : R^o)) g ->
  exists G : 'I_m -> X -> U,
    (forall i, conv f (fun w => 1 * w i * real_power (N w) (-2)) (G i)) /\
    (forall i x, has_norm_partial_derivative NU g x i (G i x)) /\
    is_laplacian hNU setT g (fun x => (1 * sphere_mass R m) *: f x).
Proof.
move=> hm2 hDelta hBeta hHol hOff hconv.
have hm : (0 < m)%N by rewrite hm2.
have hr : 0 <= `|r| by [].
have hOff' x : `|r| < N x -> f x = 0.
  by move=> hx; apply: hOff; exact: le_lt_trans (ler_norm r) hx.
have [M [beta' [delta' [_ _ _ hDelta' [hBeta' hHol']]]]] :=
  holder_reduction hDelta hBeta hHol hOff'.
have [hE hH hL hS] := log_kernel_critical hm2.
exact: (critical_convolution_laplacian hSepU hCU hm hr hDelta' hBeta' hHol'
  hOff' (federer_5_2_10_log_smooth R m) hE
  (fun i w hw => radial_log_partial i hw)
  hH hL hS hconv).
Qed.

(** Source for [federer_5_2_10_odd_convolution]: Federer 5.2.10, p. 546:
    if m is odd and chi is Hölder continuous with compact support, then
      Lap^((m+1)/2) (r * chi)
        = (-1)^((m-1)/2) (m-1)! H^(m-1)(S^(m-1)) chi. *)
Theorem federer_5_2_10_odd_convolution (f g : X -> U) (r beta delta : R) :
  odd m -> 0 < delta <= 1 -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, r < N x -> f x = 0) ->
  conv f (fun w => (N w : R^o)) g ->
  is_iterated_laplacian hNU (m.+1)./2 setT g
    (fun x => ((-1) ^+ (m.-1)./2 * (m.-1)`!%:R * sphere_mass R m) *: f x).
Proof.
move=> hodd hDelta hBeta hHol hOff hconv.
have hm : (0 < m)%N := odd_gt0 hodd.
have hmk := odd_pred_double hodd.
move: hmk; set k := (m.-1)./2=> hmk; clearbody k.
have hmR : m%:R = 2 * k%:R + 1 :> R by rewrite hmk -natr1 -mul2n natrM.
have hr : 0 <= `|r| by [].
have hOff' x : `|r| < N x -> f x = 0.
  by move=> hx; apply: hOff; exact: le_lt_trans (ler_norm r) hx.
have [M [beta' [delta' [hM hBound hMeas hDelta' [hBeta' hHol']]]]] :=
  holder_reduction hDelta hBeta hHol hOff'.
have hconv1 : conv f (fun w => (real_power (N w) 1 : R^o)) g.
  have -> : (fun w : X => (real_power (N w) 1 : R^o)) = (fun w => N w).
    apply: funext=> w; rewrite real_power_one_exponent //.
    exact: inner_norm_nonnegative.
  exact: hconv.
have hdeg i : (i < k)%N -> 2 < m%:R + 1 - 2 * i%:R :> R.
  move=> hi; have hiR : i%:R + 1 <= k%:R :> R by rewrite natr1 ler_nat.
  by rewrite hmR; move: hiR; move: (i%:R) (k%:R)=> a b hab; lra.
have [h [hc hit]] := convolution_power_iteration hm hr hM hBound hOff' hMeas
  hdeg hconv1.
have hx : 1 - 2 * k%:R = 2 - m%:R :> R by rewrite hmR; ring.
rewrite hx in hc.
have [G [_ [_ hLap]]] := power_critical_convolution hm hr hDelta' hBeta' hHol'
  hOff' hc.
have hS := laplacian_rescale (c := power_iteration_constant m 1 k)
  (f' := fun x => power_iteration_constant m 1 k *: h x) (fun x _ => erefl)
  hLap.
have hIt := iterated_laplacian_succ hit hS.
have hk : (m.+1)./2 = k.+1 by rewrite hmk -doubleS doubleK.
rewrite hk.
apply: (iterated_laplacian_value_agreement _ hIt)=> x _.
rewrite scalerA mulrA odd_iteration_constant //.
Qed.

(** Source for [federer_5_2_10_even_convolution]: Federer 5.2.10,
    p. 546: if m is even and chi is Hölder continuous with compact
    support, then
      Lap^(m/2) [(log o r) * chi]
        = (-1)^((m-2)/2) 2^(m-2) [((m-2)/2)!]^2 H^(m-1)(S^(m-1)) chi. *)
Theorem federer_5_2_10_even_convolution (f g : X -> U) (r beta delta : R) :
  ~~ odd m -> (0 < m)%N -> 0 < delta <= 1 -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, r < N x -> f x = 0) ->
  conv f (fun w => (log (N w) : R^o)) g ->
  is_iterated_laplacian hNU m./2 setT g
    (fun x => ((-1) ^+ (m - 2)./2 * 2 ^+ (m - 2) * ((m - 2)./2)`!%:R ^+ 2
      * sphere_mass R m) *: f x).
Proof.
move=> hev hm hDelta hBeta hHol hOff hconv.
have hm2 : (2 <= m)%N.
  by case: m hev hm=> [|[|n]] //.
have hr : 0 <= `|r| by [].
have hOff' x : `|r| < N x -> f x = 0.
  by move=> hx; apply: hOff; exact: le_lt_trans (ler_norm r) hx.
have [M [beta' [delta' [hM hBound hMeas hDelta' [hBeta' hHol']]]]] :=
  holder_reduction hDelta hBeta hHol hOff'.
have hmk := even_sub_two_double hev hm2.
move: hmk; set k := (m - 2)./2=> hmk; clearbody k.
move: hmk; case: k=> [|j] hmk.
  (* m = 2: the logarithmic kernel is critical *)
  have [G [_ [_ hLap]]] := federer_5_2_10_log_convolution hmk hDelta hBeta
    hHol hOff hconv.
  have hk : m./2 = 1%N by rewrite hmk.
  have hm0 : (m - 2)%N = 0%N by rewrite hmk.
  rewrite hk hm0 /=; exists (fun x => (1 * sphere_mass R m) *: f x).
  split=> // x _.
  by rewrite expr0 !mul1r fact0 expr1n mul1r.
(* m = 2j + 4: one step from log o r, then j steps from r^(-2) *)
have hmn : m = (2 * j + 4)%N by rewrite hmk doubleS -mul2n; lia.
have hmR : m%:R = 2 * j%:R + 4 :> R by rewrite hmn natrD natrM.
have hd0 : 2 < m%:R + 0 :> R.
  by rewrite addr0 hmR; move: (ler0n R j); move: (j%:R)=> a ha; lra.
have [h1 [hc1 hl1]] := convolution_laplacian_step hSepU hCU hm hd0 hr hM
  hBound hOff' hMeas (federer_5_2_10_log_smooth R m) (radial_log_essential R m)
  (federer_5_2_10_log R m) hconv.
have hdm2 : 0 < m%:R + -2 :> R.
  by rewrite hmR; move: (ler0n R j); move: (j%:R)=> a ha; lra.
have [h2 hc2] := power_convolution_exists hm hM hBound hOff' hMeas hdm2.
have hh1 := convolution_scale_unique hc2 hc1.
have hdeg i : (i < j)%N -> 2 < m%:R + -2 - 2 * i%:R :> R.
  move=> hi; have hiR : i%:R + 1 <= j%:R :> R by rewrite natr1 ler_nat.
  by rewrite hmR; move: hiR; move: (i%:R) (j%:R)=> a b hab; lra.
have [h3 [hc3 hit]] := convolution_power_iteration hm hr hM hBound hOff'
  hMeas hdeg hc2.
have hx : -2 - 2 * j%:R = 2 - m%:R :> R by rewrite hmR; ring.
rewrite hx in hc3.
have [G [_ [_ hLap]]] := power_critical_convolution hm hr hDelta' hBeta' hHol'
  hOff' hc3.
pose C := power_iteration_constant m (-2 : R) j.
have hit1 := iterated_laplacian_rescale (c := m%:R - 2) (f' := h1)
  (fun x _ => hh1 x) hit.
have hS := laplacian_rescale (c := (m%:R - 2) * C)
  (f' := fun x => (m%:R - 2) *: (C *: h3 x)) (fun x _ => scalerA _ _ _) hLap.
have hk : m./2 = j.+2.
  rewrite hmn (_ : (2 * j + 4 = (j.+2).*2)%N) ?doubleK //.
  by rewrite -mul2n; lia.
rewrite hk; exists h1; split=> //.
apply: (iterated_laplacian_value_agreement _
  (iterated_laplacian_succ hit1 hS))=> x _.
rewrite scalerA; congr (_ *: _).
by rewrite -(even_iteration_constant hmn) /C; ring.
Qed.
End ConvolutionPower.
