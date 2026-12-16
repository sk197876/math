(** MK2, Lemma 9.12, eq:decay:graphs-pinning.
    Choose a point bounded by the quadratic mean on the small
    ball, then use the Lipschitz bound on the larger ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal normedtype lra ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerNormedTopology RealPower RealPowerNaturalHausdorff
  EuclideanBallVolume EuclideanLebesgueDimensions MetricClosedBalls CoveringFamilyUP
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison MeasureIntegralGraphEquivalence
  MeasureIntegralOrderEquality FiniteMeasureBoundedNorm
  ExtendedRealOrderTopology PartialFunctionUP PartialExtendedOrderLoci SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma mk2_9_12_point_below_quadratic_mean (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (A : set X) (h : X -> R) (mass b c : R) :
  is_measure mu -> mu A = mass%:E -> 0 < mass -> 0 <= c ->
  (forall x, A x -> 0 <= h x) ->
  is_measure_integral (measure_restrict mu A) (real_total_integrand (fun x => h x ^+ 2)) b%:E ->
  b <= c^+2*mass -> exists x, A x /\ h x <= c.
Proof.
move=> is_mu mass_A mass0 c0 h0 square_int bound.
apply: contrapT=> no_point.
pose nu := measure_restrict mu A.
have is_nu := measure_restrict_is_measure is_mu A.
have mass_nu : nu setT = mass%:E by rewrite /nu /measure_restrict setIT.
have conull_A : measure_almost_everywhere nu A.
  by rewrite /measure_almost_everywhere /nu /measure_restrict setICr (measure_empty is_mu).
have greater x : A x -> c < h x.
  move=> Ax; rewrite ltNge; apply/negP=> smaller; apply: no_point; by exists x.
have greater_square x : A x -> c^+2 < h x ^+2.
  move=> Ax; rewrite (ltr_sqr c0 (h0 x Ax)); exact: greater.
pose F := real_total_integrand (fun _ : X => c^+2).
pose G := real_total_integrand (fun x => h x ^+2).
have constant_int : is_measure_integral nu F (c^+2*mass)%:E.
  apply: (measure_integral_graph_equivalent _ (@finite_measure_constant_integral R X nu is_nu mass (c^+2) mass_nu)).
  by move=> x z; rewrite real_total_integrand_graph.
have point_order : measure_almost_everywhere nu [set x | exists a b : R,
    partial_function_graph F x a%:E /\ partial_function_graph G x b%:E /\ a <= b].
  apply: (measure_almost_everywhere_mono is_nu _ conull_A)=> x Ax.
  exists (c^+2), (h x ^+2).
  by rewrite !real_total_integrand_graph; split=> //; split=> //; exact: ltW (greater_square x Ax).
have integral_order : c^+2*mass <= b.
  suffices comparison : ((c^+2*mass)%:E <= b%:E)%E by move: comparison; rewrite lee_fin.
  apply: (measure_integral_monotone is_nu constant_int square_int).
  apply: (measure_almost_everywhere_mono is_nu _ point_order)=> x [a [b' [fa [gb ab]]]].
  exists a%:E, b'%:E; by split=> //; split=> //; rewrite lee_fin.
have value_b : b = c^+2*mass by apply/le_anti/andP; split.
have same := @measure_integral_order_equality R X nu is_nu F G (c^+2*mass) constant_int
  (ltac:(by rewrite -value_b)) point_order.
have impossible : measure_almost_everywhere nu set0.
  apply: (measure_almost_everywhere_mono is_nu _ (measure_almost_everywhere_and is_nu conull_A same)).
  move=> x [Ax [z [ha hb]]].
  have ha' := (real_total_integrand_graph _ _ _).1 ha.
  have hb' := (real_total_integrand_graph _ _ _).1 hb.
  have equal := EFin_inj (etrans ha' (esym hb')).
  by move: (greater_square x Ax); rewrite -equal ltxx.
have zero : mass%:E = 0%E.
  by move: impossible; rewrite /measure_almost_everywhere setC0 mass_nu.
have mass_zero : mass = 0 := EFin_inj zero.
by rewrite mass_zero ltxx in mass0.
Qed.

Section DecaySolutionPinning.
Variables (R : realType) (k l : nat).
Local Notation E d := (R_n R d).
Local Notation hP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (hP d)).
Local Notation X := (inner_metric_space (hP k)).
Variable v : E k -> E l.
Variables s L cstar : R.
Local Notation A := (32 * real_power (16:R) (k%:R/2) * (1+6*Num.sqrt (k%:R:R))).
Local Notation cp := (A+6).
Local Notation volume r := (fine (@euclidean_lebesgue_measure R k (metric_open_ball (0:X) r))).

Lemma mk2_9_12_pinning_volume_ratio :
  (0 < k)%N -> 0 < s ->
  real_power (volume (32*s)/volume (2*s)) (1/2) = real_power (16:R) (k%:R/2).
Proof.
move=> k0 s0.
have mass r : 0 < r -> volume r = euclidean_unit_ball_volume R k*r^+k.
  move=> r0.
  have ball : metric_open_ball (0:X) r = [set z : X | `|z-(0:X)| < r].
    apply/seteqP; split=> z; by rewrite /metric_open_ball /= metric_sym
      inner_metric_distanceE inner_norm_topologyE.
  by rewrite ball (@euclidean_ball_measure R k (0:X) r r0).
have two0 : 0 < (2:R) by rewrite ltr0n.
have small0 := mulr_gt0 two0 s0.
have big0 : 0 < 32*s by rewrite mulr_gt0 ?ltr0n.
rewrite (mass _ big0) (mass _ small0).
have scale : 32*s = 16*(2*s) by ring.
have product : euclidean_unit_ball_volume R k*(16*(2*s))^+k =
    (16:R)^+k*(euclidean_unit_ball_volume R k*(2*s)^+k).
  rewrite exprMn; ring.
have mass_ne : euclidean_unit_ball_volume R k*(2*s)^+k != 0 :=
  lt0r_neq0 (mulr_gt0 (euclidean_unit_ball_volumeE R k).2 (exprn_gt0 k small0)).
have sixteen0 : 0 < (16:R) by rewrite ltr0n.
have count0 : 0 < (k%:R:R) by rewrite ltr0n.
have half0 : 0 < (1/2:R) by rewrite divr_gt0 ?ltr0n.
by rewrite scale product mulfK // -(@real_power_natural_exponent R 16 k (ltW sixteen0))
  (@real_power_positive_iterate R 16 k%:R (1/2) (ltW sixteen0) count0 half0) div1r.
Qed.

Theorem mk2_9_12_comparison_pinning :
  0 < s -> 0 <= L -> cp <= cstar -> cstar*L <= 1/16 ->
  (forall x y, N k x <= 4*s -> N k y <= 4*s -> N l (v x-v y) <= L*N k (x-y)) ->
  (exists y, N k y < 2*s /\ N l (v y) <= A*L*s) ->
  forall x, N k x <= 4*s -> N l (v x) <= cp*L*s /\ cp*L*s <= s/16.
Proof.
move=> s0 L0 cp_star small lip [y [near_y at_y]] x near_x.
have y_ball : N k y <= 4*s.
  apply: le_trans (ltW near_y) _; by rewrite (ler_pM2r s0) ler_nat.
have path_bound : N k (x-y) <= 6*s.
  have tri := inner_norm_triangle (hP k) x (-y).
  rewrite inner_normN in tri.
  have sum : 4*s+2*s = 6*s by ring.
  by move: (le_trans tri (lerD near_x (ltW near_y))); rewrite sum.
split.
- have h := inner_norm_triangle (hP l) (v x-v y) (v y).
  rewrite subrK in h.
  have difference := le_trans (lip x y near_x y_ball) (ler_wpM2l L0 path_bound).
  apply: le_trans h (le_trans (lerD difference at_y) _).
  have -> : L*(6*s)+A*L*s = cp*L*s by ring.
  exact: lexx.
- have h := le_trans (ler_wpM2r L0 cp_star) small.
  by move: (ler_wpM2r (ltW s0) h); rewrite div1r (mulrC (16:R)^-1 s).
Qed.

End DecaySolutionPinning.
