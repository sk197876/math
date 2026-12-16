(** Grafakos (2014), Example 2.2.9, p. 109.
    The line formula extends to every finite dimension by
    separation of the coordinates and the trigonometric
    addition formulas. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  EuclideanLebesgueDimensions EuclideanBlockCoordinates EuclideanBlockLinear EuclideanOneCoordinate
  EuclideanBallVolume EuclideanSeparatedIntegral EuclideanFiniteProductIntegral
  PointMassIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP SummableRealArithmetic
  RealExponentialUP RealExponentialSealed RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed.
From Grafakos2014 Require Import FourierPhase.
From Grafakos2014 Require Import GaussianFourierLine GaussianKernel.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianFourierProduct.
Variable R : realType.
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation cos := (@CircularTrigonometry.cosine R).
Local Notation sin := (@CircularTrigonometry.sine R).
Local Notation hE := (@RealExponential.laws R).
Local Notation hT := (@CircularTrigonometry.laws R).
Local Notation T m := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N m := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Leb m := (@euclidean_lebesgue_measure R m).
Local Notation hLeb m := (@euclidean_lebesgue_is_measure R m).
Local Notation I m f a := (is_measure_integral (Leb m) (real_total_integrand f) a%:E).
Local Notation angle m := (@grafakos_fourier_angle R m).
Local Notation C m := (@grafakos_fourier_cos R m).
Local Notation S m := (@grafakos_fourier_sin R m).

Local Notation G := (@grafakos_gaussian R _).

Local Lemma gaussian_block m n (x : T (m+n)) :
  G x = G (euclidean_block_split x).1*G (euclidean_block_split x).2.
Proof.
have hx := @euclidean_block_join_inner R m n (euclidean_block_split x) (euclidean_block_split x).
rewrite !euclidean_block_splitK in hx.
rewrite /grafakos_gaussian !inner_norm_sqr hx -(real_exponential_add hE).
congr (exp _); ring.
Qed.

Local Lemma gaussian_angle_block m n (x y : T (m+n)) :
  angle (m+n) y x =
    angle m (euclidean_block_split y).1 (euclidean_block_split x).1+
    angle n (euclidean_block_split y).2 (euclidean_block_split x).2.
Proof.
have h := @euclidean_block_join_inner R m n (euclidean_block_split x) (euclidean_block_split y).
rewrite !euclidean_block_splitK in h.
by rewrite /grafakos_fourier_angle h mulrDr.
Qed.

Local Definition gaussian_fourier_integrals n (xi : T n) :=
  I n (fun x : T n => G x*C n xi x) (G xi) /\
  I n (fun x : T n => -G x*S n xi x) 0.

Local Lemma gaussian_fourier_block m n (xi : T (m+n)) :
  gaussian_fourier_integrals (euclidean_block_split xi).1 ->
  gaussian_fourier_integrals (euclidean_block_split xi).2 ->
  gaussian_fourier_integrals xi.
Proof.
move=> [hc1 hs1] [hc2 hs2].
have hReal := @real_total_integral_subtract R (T (m+n)) (Leb (m+n)) (hLeb (m+n))
  _ _ _ _ (euclidean_separated_integral hc1 hc2) (euclidean_separated_integral hs1 hs2).
have hImag := @real_total_integral_add R (T (m+n)) (Leb (m+n)) (hLeb (m+n))
  _ _ _ _ (euclidean_separated_integral hs1 hc2) (euclidean_separated_integral hc1 hs2).
have eC (x : T (m+n)) :
    G x*C (m+n) xi x =
    (G (euclidean_block_split x).1*C m (euclidean_block_split xi).1 (euclidean_block_split x).1)*
    (G (euclidean_block_split x).2*C n (euclidean_block_split xi).2 (euclidean_block_split x).2)-
    (-G (euclidean_block_split x).1*S m (euclidean_block_split xi).1 (euclidean_block_split x).1)*
    (-G (euclidean_block_split x).2*S n (euclidean_block_split xi).2 (euclidean_block_split x).2).
  rewrite {1}(@gaussian_block m n x) /grafakos_fourier_cos /grafakos_fourier_sin
    (@gaussian_angle_block m n x xi) (circular_trig_cosine_add hT).
  ring.
have eS (x : T (m+n)) :
    -G x*S (m+n) xi x =
    (-G (euclidean_block_split x).1*S m (euclidean_block_split xi).1 (euclidean_block_split x).1)*
    (G (euclidean_block_split x).2*C n (euclidean_block_split xi).2 (euclidean_block_split x).2)+
    (G (euclidean_block_split x).1*C m (euclidean_block_split xi).1 (euclidean_block_split x).1)*
    (-G (euclidean_block_split x).2*S n (euclidean_block_split xi).2 (euclidean_block_split x).2).
  rewrite {1}(@gaussian_block m n x) /grafakos_fourier_cos /grafakos_fourier_sin
    (@gaussian_angle_block m n x xi) (circular_trig_sine_add hT).
  ring.
rewrite /gaussian_fourier_integrals gaussian_block.
split.
- rewrite mul0r subr0 in hReal.
  apply: (measure_integral_graph_equivalent _ hReal)=> x z.
  by rewrite !real_total_integrand_graph eC.
rewrite mul0r mulr0 addr0 in hImag.
apply: (measure_integral_graph_equivalent _ hImag)=> x z.
by rewrite !real_total_integrand_graph eS.
Qed.

Local Lemma gaussian_fourier_dimension_one (xi : T 1) :
  gaussian_fourier_integrals xi.
Proof.
pose scalar := @euclidean_one_project R.
have eG x : G x = exp (-pi*(scalar x)^+2).
  by rewrite /grafakos_gaussian -inner_norm_topologyE euclidean_norm_one /scalar /euclidean_one_project -normrX ger0_norm ?sqr_ge0.
have eA x : angle 1 xi x = 2*pi*scalar x*scalar xi.
  rewrite /grafakos_fourier_angle /euclidean_inner_product big_ord1 /scalar /euclidean_one_project.
  by rewrite mulrA.
have [hC hS] := @grafakos_2_2_9_gaussian_fourier_line R (scalar xi).
rewrite /gaussian_fourier_integrals eG.
split.
- have h := @euclidean_scalar_function_integral R _ _ hC.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite !real_total_integrand_graph eG /grafakos_fourier_cos eA.
have h := @euclidean_scalar_function_integral R _ _ hS.
apply: (measure_integral_graph_equivalent _ h)=> x z.
by rewrite !real_total_integrand_graph eG /grafakos_fourier_sin eA.
Qed.

Theorem grafakos_2_2_9_gaussian_fourier n (xi : T n) :
  I n (fun x : T n => G x*C n xi x) (G xi) /\
  I n (fun x : T n => -G x*S n xi x) 0.
Proof.
change (gaussian_fourier_integrals xi).
elim: n xi=> [|n ih] xi.
- have eA x : angle 0 xi x = 0 by rewrite /grafakos_fourier_angle /euclidean_inner_product big_ord0 mulr0.
  have eG (x : T 0) : G x = 1.
    rewrite /grafakos_gaussian inner_norm_sqr /euclidean_inner_product big_ord0 mulr0.
    exact: real_exponential_zero hE.
  rewrite /gaussian_fourier_integrals eG.
  split.
  + have h := @point_mass_real_integral R (T 0) 0 (fun _ => 1).
    apply: (measure_integral_graph_equivalent _ h)=> x z.
    by rewrite !real_total_integrand_graph eG /grafakos_fourier_cos eA (real_cosine_zero (circular_trig_basic hT)) mulr1.
  have h := @point_mass_real_integral R (T 0) 0 (fun _ => 0).
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite !real_total_integrand_graph /grafakos_fourier_sin eA (real_sine_zero (circular_trig_basic hT)) mulr0.
move: xi; rewrite -addn1=> xi.
exact: (@gaussian_fourier_block n 1 xi (ih _) (gaussian_fourier_dimension_one _)).
Qed.
End GaussianFourierProduct.
