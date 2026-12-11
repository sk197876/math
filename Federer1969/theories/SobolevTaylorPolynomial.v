(** Federer (1969), 5.2.4, p. 538, the polynomial terms in
    Taylor's formula integrated over the ball. *)
From mathcomp Require Import all_boot all_order all_algebra reals
  classical_sets constructive_ereal topology ring.
From Federer Require Import Hom InnerProductUP InnerNorm RealNormUP NormMetric
  LinearBasis OrthonormalFamilies SymmetricFormInner ContinuousMultilinearUP NormHigherDifferentialUP
  MeasureUP MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  PartialFunctionBasic MeasurableFunctionUP
  SobolevTaylorDiagonal SobolevHilbertDifferential SobolevSquareIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [sobolev_taylor_coefficient_on_ball]: the first inequality
    for each integrated polynomial term in Federer 5.2.4, p. 538.
    The term's exact factorial combines with the Hilbert norm bound
    from 1.10.6, and the point-to-centre distance is bounded by the radius. *)
Lemma sobolev_taylor_coefficient_on_ball (R : realType)
    (X Y : lmodType R) (B : X -> X -> R) (C : Y -> Y -> R)
    (hB : is_inner_product B) (hC : is_inner_product C)
    m (e : 'I_m -> X) (he : is_basis e) (hOrth : orthonormal_family B e)
    (Z : nat -> lmodType R)
    (ev : forall i, {ffun 'I_i -> X} -> Hom (Z i) Y)
    (ZN : forall i, Z i -> R)
    (hZ : forall i, is_continuous_multilinear_space (inner_norm hB) (inner_norm hC)
      (@ev i) (@ZN i))
    (A : X -> Prop) (f : X -> Y) i x v (z : Z i) (r : R) :
  has_norm_higher_differential (inner_norm hB) ev ZN A f i x z ->
  inner_norm hB v <= r ->
  inner_norm hC (((i`!)%:R)^-1 *: @ev i [ffun _ : 'I_i => v] z) <=
    (r^+i / Num.sqrt ((i`!)%:R : R)) *
      sobolev_hilbert_differential_length hC e (@ev i) z.
Proof.
move=> hD hv.
have [phi [hPhi hBound]] :=
  @sobolev_taylor_diagonal_bound R X Y B C hB hC m e he Z ev ZN hZ A f i x z hD.
have hNorm := @sobolev_hilbert_differential_lengthE R X Y (Z i) B C hB hC
  m i e he hOrth (@ev i) z phi hPhi.
rewrite hNorm.
apply: le_trans (hBound v) _.
have hNonneg : 0 <= symmetric_form_norm hB hC he i phi.
  rewrite -hNorm; exact: sqrtr_ge0.
have hFactor : 0 <= (Num.sqrt ((i`!)%:R : R))^-1 by rewrite invr_ge0 sqrtr_ge0.
have hv0 := inner_norm_nonnegative hB v.
have hp := lerXn2r i hv0 (le_trans hv0 hv) hv.
have hs := ler_wpM2r hNonneg (ler_wpM2l hFactor hp).
by move: hs; rewrite [(Num.sqrt _ )^-1 * r^+i]mulrC.
Qed.

(** Source for [sobolev_taylor_integrated_polynomial_majorant]: the
    second inequality for each Taylor term in Federer 5.2.4, p. 538.
    It bounds the integral of the nonnegative polynomial majorant
    by the square root of the ball volume times its L2 datum. *)
Lemma sobolev_taylor_integrated_polynomial_majorant (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (g : X -> R)
    (M r a : R) i :
  mu setT = M%:E -> 0 <= r -> 0 <= a -> (forall x, 0 <= g x) ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => (g x : real_norm_metric_space (scalar_absolute_value_norm R)))) ->
  is_measure_integral mu (real_total_integrand (fun x => (g x)^+2)) (a^+2)%:E ->
  exists c : R,
    is_measure_integral mu
      (real_total_integrand (fun x => (r^+i / Num.sqrt ((i`!)%:R : R)) * g x)) c%:E /\
    c <= (Num.sqrt M * (r^+i / Num.sqrt ((i`!)%:R : R))) * a.
Proof.
move=> hM hr ha hg hMeas hI.
have ha2 : 0 <= a^+2 := sqr_ge0 a.
have [J [hJ /andP [_ hLe]]] := @sobolev_finite_measure_schwarz R X mu hm M
  (a^+2) g hM ha2 hg hMeas hI.
rewrite sqrtr_sqr (ger0_norm ha) in hLe.
pose k := r^+i / Num.sqrt ((i`!)%:R : R).
have hk : 0 <= k by rewrite /k divr_ge0 ?exprn_ge0 ?sqrtr_ge0.
exists (k*J); split.
- exact: (@real_total_integral_scale R X mu hm g J k hJ).
- have hRight : k * (Num.sqrt M * a) = Num.sqrt M * k * a by ring.
  by move: (ler_wpM2l hk hLe); rewrite hRight.
Qed.
