(** Allard (1972), blueprint lemma new:mono (sections6to8.tex), restating
    5.1(3), pp. 445–446, for points which need not lie in the support:
    the proof of [allard_new_mono_statement]. The monotonicity of
    r^(-k) ||V|| B(y,r) exp(Lambda r) on 0 < r < R follows from the
    comparison [allard_5_1_monotone_step], derived from 5.1(1); a radius
    r with ||V|| B(y,r) = 0 is trivial. The density exists by the
    monotonicity and the bounds 1 - Lambda r <= exp(-Lambda r) <= 1. The
    value at r = R follows by letting the radius increase to R. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal topology ring lra.
From Federer Require Import EuclideanInnerProduct InnerMetric MetricClosedBalls
  MetricSubsetBackground EuclideanClosedBallCompact EuclideanBallVolume MetricDensities
  PartialFunctionUP RealExponentialUP RealExponentialSealed MeasureUP MeasureBasic
  MeasurePushforward MeasureSupportUP MeasureSupport RadonMeasureUP ExtendedRealBounds
  PositiveRadiusLimits PositiveRadiusLimitBounds PositiveRadiusLowerApproximation
  PositiveRadiusEventualCongruence.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardRadialLocalVarifold AllardRadialMonotoneLimit
  AllardMonotonicityFormula AllardMonotonicityLemmaStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [allard_power_gap]: elementary estimate used in the proof of
    blueprint new:mono for the radius R: if 0 <= s <= D, then
    D^m - s^m <= m D^(m-1) (D - s). Supporting result. *)
Lemma allard_power_gap (R : realType) (D s : R) (m : nat) :
  0 <= s -> s <= D -> D^+m - s^+m <= m%:R * D^+m.-1 * (D - s).
Proof.
move=> s0 sD; have D0 := le_trans s0 sD.
rewrite subrXX mulrC; apply: ler_wpM2r; first by rewrite subr_ge0.
have term (i : 'I_m) : D^+(m.-1 - i) * s^+i <= D^+m.-1.
  have i_le : (i <= m.-1)%N by rewrite -ltnS (ltn_predK (ltn_ord i)).
  have split_power : D^+m.-1 = D^+(m.-1 - i) * D^+i by rewrite -exprD subnK.
  rewrite split_power; apply: ler_wpM2l; first exact: exprn_ge0.
  by apply: lerXn2r; rewrite ?nnegrE.
apply: le_trans (ler_sum _ (fun i _ => term i)) _.
by rewrite sumr_const card_ord mulr_natl.
Qed.

(** Source for [allard_power_left_limit]: elementary limit used in the
    proof of blueprint new:mono for the radius R: if 0 <= A, 0 < r < D and
    A s^m <= Q for r <= s < D, then A D^m <= Q. Supporting result. *)
Lemma allard_power_left_limit (R : realType) (A Q r D : R) (m : nat) :
  0 <= A -> 0 < r -> r < D -> (forall s, r <= s -> s < D -> A * s^+m <= Q) ->
  A * D^+m <= Q.
Proof.
move=> A0 r0 rD bounded.
rewrite leNgt; apply/negP=> Q_lt.
have D0 : 0 <= D := ltW (lt_trans r0 rD).
pose B := m%:R * D^+m.-1.
have B0 : 0 <= B by rewrite mulr_ge0 ?ler0n ?exprn_ge0.
pose delta := A * D^+m - Q.
have delta0 : 0 < delta by rewrite subr_gt0.
have AB0 : 0 <= A * B by rewrite mulr_ge0.
have AB1 : 0 < A * B + 1 by rewrite ltr_wpDl.
pose e := delta / (A * B + 1).
have e0 : 0 < e by rewrite divr_gt0.
have eE : e * (A * B + 1) = delta by rewrite divfK ?gt_eqF.
pose s := Num.max r (D - e).
have rs : r <= s by rewrite le_max lexx.
have sD : s < D by rewrite gt_max rD ltrBlDr ltrDl.
have Ds : D - s <= e by rewrite lerBlDr -lerBlDl le_max lexx orbT.
have gap := allard_power_gap m (ltW (lt_le_trans r0 rs)) (ltW sD).
rewrite -/B in gap.
have A_gap := ler_wpM2l A0 gap.
rewrite mulrBr mulrA in A_gap.
have AB_gap : A * B * (D - s) <= A * B * e by rewrite ler_wpM2l.
have := bounded s rs sD.
rewrite leNgt=> /negP; apply.
rewrite mulrDr mulr1 in eE.
rewrite /delta in eE.
nra.
Qed.

Section AllardMonotonicityLemma.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation exp := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation alpha := (euclidean_unit_ball_volume R k).

(** Source for [allard_local_weight_compact_finite]: Allard 2.8 and 3.1,
    p. 431: the weight ||V|| of a varifold V in an open set U of R^n is a
    Radon measure on U; here, if ||delta V|| is a Radon measure on U, the
    weight of a compact subset of U is finite. Supporting result. *)
Lemma allard_local_weight_compact_finite (U : set X)
    (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R) (C : set X) :
  open U -> @allard_local_varifold R n k U V ->
  (forall K : set X, compact K -> K `<=` U ->
    (@allard_local_total_first_variation R n k U V K < +oo)%E) ->
  compact C -> C `<=` U ->
  (varifold_weight (@allard_local_to_ambient R n k U V) C < +oo)%E.
Proof.
move=> open_U is_V finite_local compact_C C_U.
have [Z [H [is_Z _ [_ [C_H _]] _ [same_weight _]]]] :=
  @allard_radial_local_varifold R n k U V C is_V open_U compact_C C_U finite_local.
rewrite -(same_weight C C_H).
exact: (@radon_compact_finite R X _ (allard_3_1 is_Z).2 C compact_C).
Qed.

(** Source for [allard_monotonicity_density]: Allard blueprint, lemma
    new:mono (sections6to8.tex), without the standing hypothesis 1 <= k of
    section 6, which the proof does not use: if V is a k-dimensional
    varifold in an open set W of R^n, ||delta V|| is a Radon measure on W,
    0 < R, B(y,R) ⊆ W, 0 <= Lambda and
    ||delta V|| B(y,r) <= Lambda ||V|| B(y,r) for 0 < r < R, then
    r^(-k) ||V|| B(y,r) exp(Lambda r) is nondecreasing on 0 < r < R,
    Theta^k(||V||, y) exists, and
    alpha(k) Theta^k(||V||, y) <= r^(-k) ||V|| B(y,r) exp(Lambda r)
      <= R^(-k) ||V|| B(y,R) exp(Lambda R)
    for 0 < r <= R. Supporting result. *)
Theorem allard_monotonicity_density (W : set X)
    (V : set (@metric_subset R GB (pi @^-1` W)) -> \bar R) (y : X) (Rad Lambda : R) :
  open W -> @allard_local_varifold R n k W V ->
  let mu := varifold_weight (@allard_local_to_ambient R n k W V) in
  let variation := @allard_local_total_first_variation R n k W V in
  (forall C : set X, compact C -> C `<=` W -> (variation C < +oo)%E) ->
  0 < Rad -> Ball y Rad `<=` W -> 0 <= Lambda ->
  (forall r, 0 < r -> r < Rad ->
    (variation (Ball y r) <= Lambda%:E * mu (Ball y r))%E) ->
  let phi r := (r ^+ k)^-1 * fine (mu (Ball y r)) * exp (Lambda * r) in
  (forall r s, 0 < r -> r <= s -> s < Rad -> phi r <= phi s) /\
  exists c : R, partial_function_graph (metric_density k mu) y c%:E /\
    forall r, 0 < r -> r <= Rad -> alpha * c <= phi r /\ phi r <= phi Rad.
Proof.
move=> open_W is_V mu variation finite_local Rad0 ball_W Lambda0 bound phi.
have measure_ambient := measure_pushforward_is_measure set_val is_V.1.
have mu_ge0 (A : set X) : (0 <= mu A)%E := measure_nonnegative measure_ambient _.
have ball_sub t : t <= Rad -> Ball y t `<=` W.
  by move=> tR z hz; apply: ball_W; exact: le_trans hz tR.
have finite t : t <= Rad -> mu (Ball y t) \is a fin_num.
  move=> tR; rewrite ge0_fin_numE ?mu_ge0 //.
  exact (allard_local_weight_compact_finite open_W is_V finite_local
    (@euclidean_closed_metric_ball_compact R n y t) (ball_sub t tR)).
have exp_positive t : 0 < exp t := real_exponential_positive laws t.
have phi_ge0 t : 0 < t -> 0 <= phi t.
  move=> t0; rewrite /phi mulr_ge0 ?(ltW (exp_positive _)) // mulr_ge0 ?fine_ge0 ?mu_ge0 //.
  by rewrite invr_ge0 exprn_ge0 // (ltW t0).
have monotone r s : 0 < r -> r <= s -> s < Rad -> phi r <= phi s.
  move=> r0 rs sRad.
  have [<-|r_ne_s] := eqVneq r s; first exact: lexx.
  have r_lt_s : r < s by rewrite lt_neqAle r_ne_s rs.
  have [mass0|mass_ne0] := eqVneq (fine (mu (Ball y r))) 0.
    rewrite /phi mass0 mulr0 mul0r.
    by apply: phi_ge0; exact: lt_le_trans r0 rs.
  have mass_r : 0 < fine (mu (Ball y r)).
    by rewrite lt_neqAle eq_sym mass_ne0 fine_ge0 ?mu_ge0.
  apply: (@allard_5_1_monotone_step R n k W V y r s Lambda open_W is_V finite_local r0
    r_lt_s (ball_sub s (ltW sRad)) mass_r Lambda0).
  move=> t /andP [rt ts]; apply: bound; first exact: lt_le_trans r0 rt.
  exact: le_lt_trans ts sRad.
have phi_scaled s : 0 < s -> phi s * s^+k = fine (mu (Ball y s)) * exp (Lambda * s).
  move=> s0; rewrite /phi mulrAC [(s^+k)^-1 * _ * s^+k]mulrAC mulVf ?mul1r //.
  by rewrite expf_neq0 // gt_eqF.
have upper_Rad r : 0 < r -> r <= Rad -> phi r <= phi Rad.
  move=> r0 rRad; have [->|r_ne] := eqVneq r Rad; first exact: lexx.
  have r_lt : r < Rad by rewrite lt_neqAle r_ne rRad.
  pose M := fine (mu (Ball y Rad)).
  pose Q := M * exp (Lambda * Rad).
  have bounded s : r <= s -> s < Rad -> phi r * s^+k <= Q.
    move=> rs sRad; have s0 : 0 < s := lt_le_trans r0 rs.
    have mass_le : fine (mu (Ball y s)) <= M.
      rewrite /M fine_le ?finite ?(ltW sRad) //.
      apply: measure_mono measure_ambient _ _ _.
      by move=> z hz; exact: le_trans hz (ltW sRad).
    have exp_le : exp (Lambda * s) <= exp (Lambda * Rad).
      rewrite leNgt (real_exponential_strict_order laws) -leNgt.
      by rewrite ler_wpM2l // (ltW sRad).
    apply: le_trans (_ : phi s * s^+k <= Q).
      by rewrite ler_wpM2r ?exprn_ge0 ?(ltW s0) // monotone.
    rewrite phi_scaled //; apply: ler_pM=> //; first exact: fine_ge0 (mu_ge0 _).
    exact: ltW (exp_positive _).
  have limit := allard_power_left_limit (phi_ge0 r r0) r0 r_lt bounded.
  have phiRad : phi Rad = Q / Rad^+k by rewrite /phi /Q /M -mulrA mulrC.
  by rewrite phiRad ler_pdivlMr ?exprn_gt0.
have alpha0 : 0 < alpha := (euclidean_unit_ball_volumeE R k).2.
pose g t := phi t / alpha.
have g_ge0 t : 0 < t -> t < Rad -> 0 <= g t.
  by move=> t0 _; rewrite /g divr_ge0 ?phi_ge0 // (ltW alpha0).
have g_monotone r s : 0 < r -> r <= s -> s < Rad -> g r <= g s.
  by move=> r0 rs sRad; rewrite /g ler_pM2r ?invr_gt0 // monotone.
have [c [c0 upper_g lower_g c_le]] :=
  @allard_radial_monotone_limit R Rad g Rad0 g_ge0 g_monotone.
pose f := metric_ball_density k mu y.
have densityE t : 0 < t -> t <= Rad ->
    f t = (fine (mu (Ball y t)) / (alpha * t^+k))%:E.
  move=> t0 tR; have := finite t tR; rewrite /f /metric_ball_density.
  case: (mu (Ball y t)) => [m _| |] //=.
  by rewrite inver gt_eqF ?metric_ball_density_denominator_positive // -EFinM.
have gE t : 0 < t ->
    fine (mu (Ball y t)) / (alpha * t^+k) * exp (Lambda * t) = g t.
  by move=> t0; rewrite /g /phi invfM; ring.
have density_ge0 t : 0 < t -> 0 <= fine (mu (Ball y t)) / (alpha * t^+k).
  move=> t0; rewrite divr_ge0 ?fine_ge0 ?mu_ge0 //.
  exact: ltW (metric_ball_density_denominator_positive k t0).
have f_le_g t : 0 < t < Rad -> (f t <= (g t)%:E)%E.
  move=> /andP [t0 tR]; rewrite (densityE t t0 (ltW tR)) lee_fin -(gE t t0).
  apply: ler_peMr; first exact: density_ge0.
  apply: le_trans (real_exponential_tangent laws (Lambda * t)).
  by rewrite lerDl mulr_ge0 // (ltW t0).
have upper_f : (positive_radius_upper_limit f <= c%:E)%E.
  have [_ upper_le] := positive_radius_limits_eventual_comparison Rad0 f_le_g.
  by rewrite -upper_g.
have lower_d d : 0 < d -> d < Rad -> ((c - c * Lambda * d)%:E <= positive_radius_lower_limit f)%E.
  move=> d0 dRad; apply: positive_radius_lower_eventual_bound d0 _.
  move=> t /andP [t0 td]; have tRad := lt_trans td dRad.
  rewrite (densityE t t0 (ltW tRad)) lee_fin.
  have product := real_exponential_add laws (Lambda * t) (- (Lambda * t)).
  rewrite subrr (real_exponential_zero laws) in product.
  have densityE' : fine (mu (Ball y t)) / (alpha * t^+k) = g t * exp (- (Lambda * t)).
    by rewrite -(gE t t0) -[_ * exp (Lambda * t) * _]mulrA -product mulr1.
  rewrite densityE'.
  have tangent := real_exponential_tangent laws (- (Lambda * t)).
  have c_g := c_le t t0 tRad.
  have exp_ge := ltW (exp_positive (- (Lambda * t))).
  have Lt_d : Lambda * t <= Lambda * d by rewrite ler_wpM2l // (ltW td).
  nra.
have lower_f : (c%:E <= positive_radius_lower_limit f)%E.
  apply/lee_subgt0Pr=> e e0.
  pose K := c * Lambda.
  have K0 : 0 <= K by rewrite mulr_ge0.
  have K1 : 0 < K + 1 by rewrite ltr_wpDl.
  have half0 : 0 < Rad / 2 by lra.
  have half_lt : Rad / 2 < Rad by lra.
  pose d := Num.min (Rad / 2) (e / (K + 1)).
  have d0 : 0 < d by rewrite lt_min half0 divr_gt0.
  have dRad : d < Rad by rewrite gt_min half_lt.
  have d_le : d * (K + 1) <= e by rewrite -ler_pdivlMr // ge_min lexx orbT.
  apply: le_trans (lower_d d d0 dRad); rewrite -EFinB lee_fin -/K.
  nra.
have ordered := positive_radius_limits_ordered f.
have upperE : positive_radius_upper_limit f = c%:E.
  by apply/eqP; rewrite eq_le upper_f (le_trans lower_f ordered).
have lowerE : positive_radius_lower_limit f = c%:E.
  by apply/eqP; rewrite eq_le lower_f (le_trans ordered upper_f).
have alpha_c t : 0 < t -> t < Rad -> alpha * c <= phi t.
  move=> t0 tRad; have := c_le t t0 tRad.
  by rewrite /g ler_pdivlMr // mulrC.
split; first exact: monotone.
exists c; split; first by split.
move=> r r0 rRad; split; last exact: upper_Rad.
have [->|r_ne] := eqVneq r Rad.
  have half0 : 0 < Rad / 2 by lra.
  have half_lt : Rad / 2 < Rad by lra.
  apply: le_trans (alpha_c _ half0 half_lt) _.
  exact: upper_Rad half0 (ltW half_lt).
by apply: alpha_c; rewrite // lt_neqAle r_ne rRad.
Qed.

(** Source for [allard_new_mono]: Allard blueprint, lemma new:mono
    (sections6to8.tex): if V is a k-dimensional varifold in an open set
    W of R^n, ||delta V|| is a Radon measure on W, y in W, 0 < R,
    B(y,R) ⊆ W, 0 <= Lambda and ||delta V|| B(y,r) <= Lambda ||V|| B(y,r)
    for 0 < r < R, then r^(-k) ||V|| B(y,r) exp(Lambda r) is nondecreasing
    on 0 < r < R, Theta^k(||V||, y) exists, and
    alpha(k) Theta^k(||V||, y) <= r^(-k) ||V|| B(y,r) exp(Lambda r)
      <= R^(-k) ||V|| B(y,R) exp(Lambda R)
    for 0 < r <= R. Direct formalisation. *)
Theorem allard_new_mono : allard_new_mono_statement R n k.
Proof.
move=> W V y Rad Lambda _ open_W is_V mu variation finite_local _ Rad0 ball_W Lambda0 bound.
exact (allard_monotonicity_density open_W is_V finite_local Rad0 ball_W Lambda0 bound).
Qed.

Section Domain.
Variable U : set X.
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (varifold_weight (@allard_local_to_ambient R n k U V)).
Local Notation variation := (@allard_local_total_first_variation R n k U V).

(** Source for [allard_5_1_3]: Allard 5.1(3), p. 445: suppose V in V_k(U),
    ||delta V|| is a Radon measure on U, 0 <= Lambda < oo, a in spt ||V||,
    0 < R < dist(a, R^n ~ U), and ||delta V|| B(a,r) <= Lambda ||V|| B(a,r)
    for 0 < r < R. Then r^(-k) ||V|| B(a,r) exp(Lambda r) is nondecreasing
    on 0 < r < R, and Theta^k(||V||, a) is a real number. The hypothesis
    R < dist(a, R^n ~ U) is written B(a,R) ⊆ U, which is equivalent for
    open U; the hypothesis a in spt ||V|| is not used. Direct
    formalisation. *)
Theorem allard_5_1_3 (a : X) (Lambda Rad : R) :
  open U -> @allard_local_varifold R n k U V ->
  (forall C : set X, compact C -> C `<=` U -> (variation C < +oo)%E) ->
  0 <= Lambda -> measure_support mu a -> 0 < Rad -> Ball a Rad `<=` U ->
  (forall r, 0 < r -> r < Rad -> (variation (Ball a r) <= Lambda%:E * mu (Ball a r))%E) ->
  (forall r s, 0 < r -> r <= s -> s < Rad ->
    (r ^+ k)^-1 * fine (mu (Ball a r)) * exp (Lambda * r) <=
    (s ^+ k)^-1 * fine (mu (Ball a s)) * exp (Lambda * s)) /\
  exists c : R, partial_function_graph (metric_density k mu) a c%:E.
Proof.
move=> open_U is_V finite_local Lambda0 _ Rad0 ball_U bound.
have [monotone [c [density _]]] :=
  allard_monotonicity_density open_U is_V finite_local Rad0 ball_U Lambda0 bound.
by split; [exact: monotone | exists c].
Qed.

(** Source for [allard_5_1_2_monotonicity]: Allard 5.1(2), p. 445, first
    two assertions: suppose V in V_k(U) is stationary, a in U and
    0 < R < dist(a, R^n ~ U). Then Theta^k(||V||, a) exists, and
    t^(-k) ||V|| B(a,t) is nondecreasing on 0 < t < R, with
    alpha(k) Theta^k(||V||, a) <= t^(-k) ||V|| B(a,t) for 0 < t <= R.
    Stationarity is written ||delta V|| U = 0, as in 4.2; the radius
    condition is written B(a,R) ⊆ U, which is equivalent for open U, and
    the monotonicity on 0 < t < dist(a, R^n ~ U) is the union of the
    assertions for these R. Partial formalisation: the integral formula
    and the upper semicontinuity of Theta^k(||V||, .) are not included. *)
Theorem allard_5_1_2_monotonicity (a : X) (Rad : R) :
  open U -> @allard_local_varifold R n k U V -> variation U = 0%E ->
  0 < Rad -> Ball a Rad `<=` U ->
  (forall r s, 0 < r -> r <= s -> s < Rad ->
    (r ^+ k)^-1 * fine (mu (Ball a r)) <= (s ^+ k)^-1 * fine (mu (Ball a s))) /\
  exists c : R, partial_function_graph (metric_density k mu) a c%:E /\
    forall r, 0 < r -> r <= Rad -> alpha * c <= (r ^+ k)^-1 * fine (mu (Ball a r)).
Proof.
move=> open_U is_V stationary Rad0 ball_U.
have measure_variation := allard_local_total_first_variation_is_measure is_V.
have zero (A : set X) : A `<=` U -> variation A = 0%E.
  move=> A_U; apply/eqP; rewrite eq_le measure_nonnegative // andbT -stationary.
  exact: measure_mono measure_variation _ _ A_U.
have finite_local (C : set X) : compact C -> C `<=` U -> (variation C < +oo)%E.
  by move=> _ C_U; rewrite zero // ltey.
have bound r : 0 < r -> r < Rad ->
    (variation (Ball a r) <= 0%:E * mu (Ball a r))%E.
  move=> _ r_lt; rewrite mul0e zero //.
  by move=> z hz; apply: ball_U; exact: le_trans hz (ltW r_lt).
have [monotone [c [density bounds]]] :=
  allard_monotonicity_density open_U is_V finite_local Rad0 ball_U (lexx 0) bound.
have expE t : exp (0 * t) = 1 by rewrite mul0r (real_exponential_zero laws).
split.
  move=> r s r0 rs sRad; have := monotone r s r0 rs sRad.
  by rewrite !expE !mulr1.
exists c; split=> // r r0 rRad; have [lower _] := bounds r r0 rRad.
by rewrite expE mulr1 in lower.
Qed.

End Domain.

End AllardMonotonicityLemma.
