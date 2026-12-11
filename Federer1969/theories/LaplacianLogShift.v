(** Federer (1969), 5.2.10, p. 546: the kernel of John's formula for m
    even is int_{O*(m,1)} log|xi(w)| dH^(m-1) xi
      = H^(m-1)(S^(m-1)) (log|w| + b)     for w <> 0,
    with a constant b. Adding a constant to a function does not change
    its derivatives (3.1.11, p. 223); hence log o r + b has the same
    regularity, essential homogeneity (5.2.7, p. 541), partial
    derivatives and Laplacian as log o r on R^m \ {0}, and
      Lap^(m/2) [(log o r + b) * chi]
        = (-1)^((m-2)/2) 2^(m-2) [((m-2)/2)!]^2 H^(m-1)(S^(m-1)) chi
    for m even, as in LaplacianConvolutionPower.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring zify.
From Federer Require Import Hom TensorUP GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness FiniteCoordinates
  RealNormUP NormMetric CompleteMetricUP NormDifferentialUP NormClassOneUP
  NormRegularity NormRegularityOperations NormBoundedBilinearUP
  NormPartialDerivative NormedCurveDerivativeUP NormIteratedDirectionalUP
  RealExponentialUP
  RealExponentialSealed RealPower VectorDaniellHypotheses
  EuclideanLebesgueDimensions MeasureUP PartialFunctionUP
  PartialFunctionBasic MeasurableFunctionUP MeasureVectorIntegralUP
  TotalVectorIntegralArithmetic EssentialHomogeneityUP
  EssentialKernelConvolutionUP EssentialKernelLocalIntegral
  EssentialKernelConvolutionExistence LocalUniquenessExample
  LaplacianOperator LaplacianRadialProfile LaplacianRadialPower
  LaplacianRadialIterated LaplacianKernelHomogeneity
  LaplacianConvolutionStep LaplacianConvolutionCritical
  LaplacianConvolutionPower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ConstantShift.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation e := (@coordinate_basis R m).
Variable Y : lmodType R.
Variable NY : Y -> R.
Hypothesis hNY : is_real_norm NY.

(** Source for [shift_difference]: (a + c) - (b + c) = a - b. *)
Lemma shift_difference (a b c : Y) : (a + c) - (b + c) = a - b.
Proof. by rewrite opprD addrACA subrr addr0. Qed.

(** Source for [iterated_directional_shift]: Federer 3.1.11, p. 223:
    for a nonempty sequence of directions, the iterated directional
    derivatives of f + c are those of f. *)
Lemma iterated_directional_shift (s : seq X) :
  forall (A : X -> Prop) (f : X -> Y) (c : Y) (v a : X) (y : Y),
  has_norm_iterated_directional NY A f (v :: s) a y ->
  has_norm_iterated_directional NY A (fun x => f x + c) (v :: s) a y.
Proof.
elim: s=> [|w s IH] A f c v a y.
  move=> [g [hg [hdom hlim]]].
  exists (fun x => g x + c); split.
    by move=> x z [hx ->]; rewrite (hg x (f x)).
  have hD : (fun x => exists z, A x /\ z = f x + c) =
      (fun x => exists z, A x /\ z = f x).
    apply: funext=> x; apply: propext.
    by split=> [[z [hx _]]|[z [hx _]]]; [exists (f x)|exists (f x + c)].
  split; first by rewrite /= hD.
  move: hlim; congr (punctured_norm_limit _ _ _).
  by apply: funext=> t; rewrite shift_difference.
move=> [g [hg [hdom hlim]]].
have hiff x z :
    has_norm_iterated_directional NY A (fun x => f x + c) (w :: s) x z <->
    has_norm_iterated_directional NY A f (w :: s) x z.
  split; last exact: IH.
  move=> h; have h' := IH A (fun x => f x + c) (- c) w x z h.
  have hf : (fun x => f x + c + - c) = f by apply: funext=> u; rewrite addrK.
  by rewrite hf in h'.
exists g; split; first by move=> x z /hiff; exact: hg.
have hD : (fun x => exists z,
    has_norm_iterated_directional NY A (fun x => f x + c) (w :: s) x z) =
  (fun x => exists z, has_norm_iterated_directional NY A f (w :: s) x z).
  apply: funext=> x; apply: propext.
  by split=> [[z /hiff hz]|[z /hiff hz]]; exists z.
by rewrite hD.
Qed.

(** Source for [laplacian_shift]: Federer 5.2.10, p. 545:
    Lap (f + c) = Lap f. *)
Lemma laplacian_shift (A : X -> Prop) (f g : X -> Y) (c : Y) :
  is_laplacian hNY A f g -> is_laplacian hNY A (fun x => f x + c) g.
Proof.
move=> [hf hg]; split.
  apply: (norm_class_add hf); apply: norm_class_constant=> x hx.
  exact: ((norm_class_continuous hf) x hx).1.
move=> x hx; have [p [hp hgx]] := hg x hx.
by exists p; split=> // i; exact: iterated_directional_shift.
Qed.

(** Source for [partial_derivative_shift]: Federer 3.1.1, p. 211:
    D_i (f + c) = D_i f. *)
Lemma partial_derivative_shift (f : X -> Y) (c : Y) (a : X) (i : 'I_m)
    (y : Y) :
  has_norm_partial_derivative NY f a i y ->
  has_norm_partial_derivative NY (fun x => f x + c) a i y.
Proof.
rewrite /has_norm_partial_derivative.
congr (punctured_norm_limit _ _ _).
by apply: funext=> t; rewrite shift_difference.
Qed.
End ConstantShift.

Section LogShift.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ipP := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ipP).
Local Notation hN := (inner_norm_real_norm ipP).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation log := (@RealExponential.logarithm R).
Variable b : R.
Local Notation K := (fun x : X => (log (N x) + b : R^o)).

(** Source for [log_shift_smooth]: Federer 5.2.10, p. 545: log o r + b
    is of class infinity on R^m \ {0}. *)
Lemma log_shift_smooth : norm_class_all_orders hN hR punctured K.
Proof.
move=> k; apply: (norm_class_add (federer_5_2_10_log_smooth R m k)).
by apply: norm_class_constant=> x hx; exact: punctured_interior.
Qed.

(** Source for [log_shift_essential]: Federer 5.2.7, p. 541: log o r + b
    is essentially homogeneous of degree 0. *)
Lemma log_shift_essential : is_essentially_homogeneous_kernel N 0 K.
Proof.
have [P [Q [hP [hQ hK]]]] := radial_log_essential R m.
exists P, (fun x => Q x + b); split=> //; split.
  move=> x t hx ht.
  by rewrite hQ // real_power_zero_exponent !scale1r.
by move=> x hx; rewrite {1}hK // addrA.
Qed.

(** Source for [log_shift_laplacian]: Federer 5.2.10, p. 545:
    Lap (log o r + b) = (m - 2) r^(-2) on R^m \ {0}. *)
Lemma log_shift_laplacian :
  is_laplacian hR punctured K
    (fun x => (m%:R - 2) * real_power (N x) (-2)).
Proof. exact: (laplacian_shift (b : R^o) (federer_5_2_10_log R m)). Qed.

(** Source for [log_shift_partial]: Federer 5.2.10, p. 546:
    D_i (log o r + b)(w) = w_i |w|^(-2) for w <> 0. *)
Lemma log_shift_partial (i : 'I_m) (w : X) : w != 0 ->
  has_norm_partial_derivative abs K w i (1 * w i * real_power (N w) (-2)).
Proof. by move=> hw; exact: partial_derivative_shift (radial_log_partial i hw).
Qed.
End LogShift.

Section LogShiftConvolution.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ipP := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ipP).
Local Notation hN := (inner_norm_real_norm ipP).
Local Notation mu := (@euclidean_lebesgue_measure R m).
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
Variable b : R.
Local Notation K := (fun x : X => (log (N x) + b : R^o)).

(** Source for [log_shift_convolution_exists]: Federer 5.2.7, p. 542:
    chi * (log o r + b) exists for chi bounded, measurable, with compact
    support. *)
Lemma log_shift_convolution_exists (f : X -> U) (r M : R) :
  (0 < m)%N -> 0 <= M -> (forall z, NU (f z) <= M) ->
  (forall x, r < N x -> f x = 0) ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => (f x : UT))) ->
  exists h, conv f K h.
Proof.
move=> hm hM hBound hOff hMeas.
have hdeg : 0 < m%:R + (0 : R) by rewrite addr0 ltr0n.
have hC0 := (norm_class_zeroP hN hR punctured _).1 (log_shift_smooth m b 0).
have hLoc := essential_kernel_compact_norm_integral hR hm hdeg hC0
  (log_shift_essential m b).
exact: (bilinear_kernel_convolution_exists (scalar_pairing_bounded hNU) hM
  hBound hOff hSepU (scalar_norm_separable R) hSepU hCU hMeas hLoc).
Qed.

(** Source for [even_log_shift_convolution]: Federer 5.2.10, p. 546: if
    m is even and chi is Hölder continuous with compact support, then
      Lap^(m/2) [(log o r + b) * chi]
        = (-1)^((m-2)/2) 2^(m-2) [((m-2)/2)!]^2 H^(m-1)(S^(m-1)) chi. *)
Theorem even_log_shift_convolution (f g : X -> U) (r beta delta : R) :
  ~~ odd m -> (0 < m)%N -> 0 < delta <= 1 -> 0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, r < N x -> f x = 0) ->
  conv f K g ->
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
  holder_reduction hNU hDelta hBeta hHol hOff'.
have hmk := even_sub_two_double hev hm2.
move: hmk; set k := (m - 2)./2=> hmk; clearbody k.
move: hmk; case: k=> [|j] hmk.
  (* m = 2: the kernel log o r + b is critical *)
  have [hE hH hL hS] := log_kernel_critical R hmk.
  have hE' : is_essentially_homogeneous_kernel N (2 - m%:R) K.
    have -> : 2 - m%:R = 0 :> R by rewrite hmk subrr.
    exact: log_shift_essential.
  have hL' := laplacian_shift (b : R^o) hL.
  have [G [_ [_ hLap]]] := critical_convolution_laplacian hSepU hCU hm hr
    hDelta' hBeta' hHol' hOff' (log_shift_smooth m b) hE'
    (fun i w hw => log_shift_partial b i hw) hH hL' hS hconv.
  have hk : m./2 = 1%N by rewrite hmk.
  have hm0 : (m - 2)%N = 0%N by rewrite hmk.
  rewrite hk hm0 /=; exists (fun x => (1 * sphere_mass R m) *: f x).
  split=> // x _.
  by rewrite expr0 !mul1r fact0 expr1n mul1r.
(* m = 2j + 4: one step from log o r + b, then j steps from r^(-2) *)
have hmn : m = (2 * j + 4)%N by rewrite hmk doubleS -mul2n; lia.
have hmR : m%:R = 2 * j%:R + 4 :> R by rewrite hmn natrD natrM.
have hd0 : 2 < m%:R + 0 :> R.
  by rewrite addr0 hmR; move: (ler0n R j); move: (j%:R)=> a ha; lra.
have [h1 [hc1 hl1]] := convolution_laplacian_step hSepU hCU hm hd0 hr hM
  hBound hOff' hMeas (log_shift_smooth m b) (log_shift_essential m b)
  (log_shift_laplacian m b) hconv.
have hdm2 : 0 < m%:R + -2 :> R.
  by rewrite hmR; move: (ler0n R j); move: (j%:R)=> a ha; lra.
have [h2 hc2] := power_convolution_exists hSepU hCU hm hM hBound hOff' hMeas
  hdm2.
have hh1 := convolution_scale_unique hc2 hc1.
have hdeg i : (i < j)%N -> 2 < m%:R + -2 - 2 * i%:R :> R.
  move=> hi; have hiR : i%:R + 1 <= j%:R :> R by rewrite natr1 ler_nat.
  by rewrite hmR; move: hiR; move: (i%:R) (j%:R)=> a c hac; lra.
have [h3 [hc3 hit]] := convolution_power_iteration hSepU hCU hm hr hM hBound
  hOff' hMeas hdeg hc2.
have hx : -2 - 2 * j%:R = 2 - m%:R :> R by rewrite hmR; ring.
rewrite hx in hc3.
have [G [_ [_ hLap]]] := power_critical_convolution hSepU hCU hm hr hDelta'
  hBeta' hHol' hOff' hc3.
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
by rewrite -(even_iteration_constant R hmn) /C; ring.
Qed.
End LogShiftConvolution.
