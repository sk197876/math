(** Federer (1969), 5.2.12, pp. 550–551. If b in R^m, 0 < rho < oo,
    0 < delta <= 1, V is a normed vectorspace, omega : B(b,rho) -> V,
    0 in im omega and h_delta(omega) < oo, then omega has an extension
    Omega : R^m -> V with spt Omega in B(b, 3 rho/2),
      h_delta(Omega) <= 9 h_delta(omega) and |Omega| <= 2^m |omega|_{b,rho}.
    The printed support condition reads B(0, 3 rho/2); the proof is given
    for b = 0 and the general case is obtained by translation, which gives
    B(b, 3 rho/2). The erratum has no entry for this page. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  RealSeminormDifference MetricClosedBalls CoveringFamilyUP RealPower
  RealPowerNaturalHausdorff RealPowerContinuity HolderConstant
  HolderRegularization NormClassOneUP NormClassZeroTotalMeasurable
  EuclideanDistributionMeasureContext EuclideanLebesgueDimensions
  EuclideanLebesgueRegularity EuclideanAdditiveGroup
  EuclideanLebesgueTranslation BorelRegularMeasureUP TopologicalBorel
  HausdorffMeasure MeasureUP MeasureFiniteClosure MeasureAlmostBasic
  MeasureRestriction MeasurePushforward MeasurableFunctionUP
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  RestrictedIntegralIdentity InjectivePushforwardIntegral
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  PartialFunctionPostcomposition PartialFunctionPrecomposition
  PartialZeroExtension PartialNormPower SummableRealFunctionUP
  ExtendedPositivePower MeasureLpNormUP MeasureLpNorm
  EssentialKernelSphereProfileIntegral RadialHolderExtension
  RadialHolderExtensionPolar.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [restricted_measurable_of_trace]: Federer 2.1.2, p. 54,
    a set is measurable for the restriction of a measure to B if its
    trace on B is measurable for the measure. *)
Lemma restricted_measurable_of_trace (R : realType) (Y : choiceType)
    (nu : set Y -> \bar R) (B E : set Y) :
  measure_measurable nu (E `&` B) ->
  measure_measurable (measure_restrict nu B) E.
Proof.
move=> h T; rewrite /measure_restrict (h (B `&` T)).
have e1 : B `&` T `&` (E `&` B) = B `&` (T `&` E).
  by apply/seteqP; split=> x /=; tauto.
have e2 : B `&` T `\` (E `&` B) = B `&` (T `\` E).
  by apply/seteqP; split=> x /=; tauto.
by rewrite e1 e2.
Qed.

Section RadialHolderExtensionTheorem.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (inner_metric_space ip).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hmu := (euclidean_lebesgue_is_measure R m).
Local Notation H := (@hausdorff_measure R T (m-1)).
Local Notation S := ([set x : X | N x = 1]).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation VT := (real_norm_metric_space hNV).

(** Source for [norm_square_total_graph]: Federer 2.4.12, p. 86, the
    integrand of the square norm of 5.2.1, p. 532, for a total map. *)
Lemma norm_square_total_graph (Y : Type) (f : Y -> V) x z :
  partial_function_graph (partial_norm_power NV 2 (partial_function_total f))
    x z <->
  partial_function_graph (real_total_integrand (fun y => NV (f y) ^+ 2)) x z.
Proof.
rewrite real_total_integrand_graph; split.
  move=> [v [hv <-]]; rewrite -(hv : f x = v).
  by rewrite (real_power_natural_exponent 2
    (real_seminorm_nonnegative hNV.1 _)).
move=> <-; exists (f x); split=> //.
by rewrite (real_power_natural_exponent 2
  (real_seminorm_nonnegative hNV.1 _)).
Qed.

(** Source for [translate_total_integral]: Federer 2.7.16, p. 135,
    L^m is invariant under translation. *)
Lemma translate_total_integral (f : X -> R) (z : X) a :
  is_measure_integral mu (real_total_integrand f) a ->
  is_measure_integral mu (real_total_integrand (fun y => f (z + y))) a.
Proof.
move=> ha.
have hInj : injective (@euclidean_translation R m z).
  by move=> x y; rewrite /euclidean_translation; exact: addrI.
have h := (injective_pushforward_integral_iff hmu (real_total_integrand f)
  hInj a).2.
rewrite (@euclidean_lebesgue_translation_pushforward R m z) in h.
apply: (measure_integral_graph_equivalent _ (h ha))=> x y.
change (partial_function_graph (real_total_integrand f) (z + x) y <->
  partial_function_graph (real_total_integrand (fun y => f (z + y))) x y).
by rewrite !real_total_integrand_graph.
Qed.

(** Source for [holder_square_class]: Federer 5.2.12, p. 550: if F is
    bounded and satisfies a Hölder condition, then each
    x |-> |F(s x)|^2 is continuous. *)
Lemma holder_square_class (F : X -> V) (beta M delta : R) :
  0 < delta -> 0 <= beta -> 0 <= M ->
  (forall x y, NV (F x - F y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, NV (F x) <= M) -> forall s : R,
  norm_class_zero N (fun t : R^o => `|t|) (fun _ => True)
    (fun x => NV (F (s *: x)) ^+ 2).
Proof.
move=> hd hb hM hF hB s.
have hs0 := real_power_nonnegative `|s| delta.
apply: (@holder_regularization_continuous R m R^o _ _ delta
  (2 * M * (beta * real_power `|s| delta)))=> //.
  by rewrite !mulr_ge0 ?ler0n.
move=> x y.
pose a := NV (F (s *: x)); pose b := NV (F (s *: y)).
have ha : 0 <= a := real_seminorm_nonnegative hNV.1 _.
have hb' : 0 <= b := real_seminorm_nonnegative hNV.1 _.
have e : a ^+ 2 - b ^+ 2 = (a - b) * (a + b) by rewrite subr_sqr.
rewrite e normrM (ger0_norm (addr_ge0 ha hb')).
have h1 : `|a - b| <= beta * real_power `|s| delta *
    real_power (N (x - y)) delta.
  apply: le_trans (real_seminorm_absolute_difference hNV.1 _ _) _.
  apply: le_trans (hF _ _) _.
  rewrite -scalerBr inner_normZ real_power_product ?normr_ge0 //.
    by rewrite mulrA.
  exact: inner_norm_nonnegative.
have h2 : a + b <= 2 * M.
  by rewrite /a /b; have := hB (s *: x); have := hB (s *: y); lra.
have h3 := ler_pM (normr_ge0 _) (addr_ge0 ha hb') h1 h2.
apply: le_trans h3 _; lra.
Qed.

Hypothesis hm0 : (0 < m)%N.

(** Source for [holder_square_sphere_integral]: Federer 3.2.13, p. 250,
    as used for 5.2.12, p. 550: the squared norms have finite sphere
    integrals at every radius. *)
Lemma holder_square_sphere_integral (F : X -> V) (beta M delta : R) :
  0 < delta -> 0 <= beta -> 0 <= M ->
  (forall x y, NV (F x - F y) <= beta * real_power (N (x - y)) delta) ->
  (forall x, NV (F x) <= M) -> forall s : R, exists v : R,
  is_measure_subset_integral H S
    (real_total_integrand (fun u => NV (F (s *: u)) ^+ 2)) v%:E.
Proof.
move=> hd hb hM hF hB s.
have hc := holder_square_class hd hb hM hF hB s.
have [q hq] := @kernel_sphere_profile_integral R m R^o (fun t => `|t|)
  (@scalar_absolute_value_norm R) setT _ hm0 (fun _ _ => Logic.I) hc.
exists q; apply: (measure_integral_graph_equivalent _ hq)=> u y.
rewrite !partial_function_zero_extension_graph !real_total_integrand_graph.
by rewrite ger0_norm ?sqr_ge0.
Qed.

(** Source for [radial_retraction_annulus_point]: Federer 5.2.12,
    p. 550, phi(r u) = (2 rho - r) u if |u| = 1 and rho < r <= 2 rho. *)
Lemma radial_retraction_annulus_point (rho r : R) (u : X) :
  0 < rho -> N u = 1 -> rho < r -> r <= 2 * rho ->
  radial_retraction rho (r *: u) = (2 * rho - r) *: u.
Proof.
move=> hrho hu h1 h2.
have hr : 0 <= r by apply: ltW; exact: lt_trans hrho h1.
rewrite /radial_retraction inner_normZ (ger0_norm hr) hu mulr1 scalerA.
rewrite radial_retraction_profile_factor //.
by rewrite /radial_retraction_profile (lt_geF h1) h2.
Qed.

(** Source for [square_root_comparison]: Federer 5.2.12, p. 550,
    (1 + 3^(m-1)) <= 4^m gives the factor 2^m of the square norms. *)
Lemma square_root_comparison (r1 r2 : R) :
  0 <= r1 -> 0 <= r2 -> r1 <= r2 + 3 ^+ (m-1) * r2 ->
  real_power r1 2^-1 <= 2 ^+ m * real_power r2 2^-1.
Proof.
move=> h1 h2 h12.
have hm1 : m = (m-1).+1 by rewrite subn1 prednK.
have h3 : (3 : R) ^+ (m-1) <= 4 ^+ (m-1).
  by apply: lerXn2r; rewrite ?nnegrE ?ler0n ?ler_nat.
have h4 : (1 : R) <= 4 ^+ (m-1) by rewrite exprn_ege1 ?ler1n.
have h5 : (4 : R) ^+ m = 4 * 4 ^+ (m-1) by rewrite {1}hm1 exprS.
have hr1 : r1 <= 4 ^+ m * r2.
  rewrite h5; apply: le_trans h12 _.
  have := ler_wpM2r h2 h3; have := ler_wpM2r h2 h4; lra.
have hp : (0 : R) < 2^-1 by rewrite invr_gt0 ltr0n.
apply: le_trans (real_power_monotone h1 hr1 hp) _.
rewrite real_power_product ?exprn_ge0 ?ler0n //.
have e4 : (4 : R) ^+ m = (2 ^+ m) ^+ 2.
  by rewrite -exprM mulnC exprM expr2 -natrM.
have e : real_power ((4 : R) ^+ m) 2^-1 = 2 ^+ m.
  rewrite e4 -div1r real_power_square_half ?exprn_ge0 ?ler0n ?ltr01 //.
  by rewrite real_power_one_exponent // exprn_ge0 ?ler0n.
by rewrite e.
Qed.

(** Source for [radial_holder_square_integral_bound]: Federer 5.2.12,
    p. 550, for b = 0: the integral of |Omega|^2 is at most
    (1 + 3^(m-1)) times the integral of |omega|^2 over U(0,rho). *)
Lemma radial_holder_square_integral_bound (rho delta c : R)
    (omega0 : X -> V) (z0 : X) a1 a2 :
  0 < rho -> 0 < delta <= 1 -> 0 <= c -> N z0 <= rho -> omega0 z0 = 0 ->
  (forall y y', N y <= rho -> N y' <= rho ->
    NV (omega0 y - omega0 y') <= c * real_power (N (y - y')) delta) ->
  is_measure_integral mu (real_total_integrand
    (fun y => NV (radial_holder_extension rho omega0 y) ^+ 2)) a1 ->
  is_measure_integral mu (real_total_integrand (radial_ball_data rho
    (fun y => NV (omega0 (radial_retraction rho y)) ^+ 2))) a2 ->
  (a1 <= a2 + (3 ^+ (m-1))%:E * a2)%E.
Proof.
move=> hrho hdelta hc hz0 hom0 hHolder h1 h2.
have [hd1 hd2] := andP hdelta.
pose Omega0 := radial_holder_extension rho omega0.
pose M := c * real_power (2 * rho) delta.
have hM : 0 <= M by rewrite mulr_ge0 ?real_power_nonnegative.
have hH0 := @radial_holder_extension_holder R m V NV hNV rho delta c hrho
  hdelta hc omega0 z0 hz0 hom0 hHolder.
have hB0 := @radial_holder_extension_bound R m V NV hNV rho delta c hrho
  hdelta hc omega0 z0 hz0 hom0 hHolder.
have hHc := @radial_holder_composition R m V NV rho delta c hrho
  hdelta hc omega0 hHolder.
have hBc (y : X) : NV (omega0 (radial_retraction rho y)) <= M.
  exact: (@radial_holder_omega_bound R m V NV rho delta c hdelta hc
    omega0 z0 hz0 hom0 hHolder _ (radial_retraction_ball hrho y)).
have hNorm (r : R) (u : X) : 0 <= r -> S u -> N (r *: u) = r.
  by move=> hr hu; rewrite inner_normZ (ger0_norm hr) (hu : N u = 1) mulr1.
apply: (@radial_reflected_integral_bound R m hm0 rho hrho
  (fun y => NV (Omega0 y) ^+ 2)
  (fun y => NV (omega0 (radial_retraction rho y)) ^+ 2)) => //.
- by move=> x; exact: sqr_ge0.
- apply: (holder_square_sphere_integral hd1 _ hM hH0 hB0).
  by rewrite mulr_ge0 ?ler0n.
- exact: (holder_square_sphere_integral hd1 hc hM hHc hBc).
- move=> r u hu hr0 hr1.
  have hN' := hNorm r u (ltW hr0) hu.
  rewrite /Omega0 radial_holder_extension_agrees ?hN' ?(ltW hr1) //.
  by rewrite radial_retraction_inner // hN' ltW.
- move=> r u hu hr1 hr2.
  have hr0 : 0 < r by exact: lt_trans hrho hr1.
  have hs0 : 0 <= 2 * rho - r by lra.
  have hP : radial_retraction rho (r *: u) = (2 * rho - r) *: u.
    by apply: radial_retraction_annulus_point=> //; lra.
  have hI : radial_retraction rho ((2 * rho - r) *: u) = (2 * rho - r) *: u.
    by apply: radial_retraction_inner; rewrite hNorm //; lra.
  rewrite /Omega0 /radial_holder_extension hP hI.
  rewrite (real_seminorm_scale hNV.1) exprMn.
  have [hp0 hp1] := andP (radial_cutoff_bounds hrho (r *: u)).
  rewrite -[X in _ <= X]mul1r; apply: ler_wpM2r; first exact: sqr_ge0.
  rewrite -(expr1n _ 2); apply: lerXn2r; rewrite ?nnegrE ?normr_ge0 ?ler01 //.
  by rewrite ger0_norm.
- move=> r u hu hr.
  have hr0 : 0 <= r by apply: le_trans hr; rewrite divr_ge0 ?mulr_ge0 ?ler0n
    // ltW.
  rewrite /Omega0 radial_holder_extension_outer ?hNorm //.
  by rewrite (real_seminorm_zero hNV.1) expr0n.
Qed.

(** Source for [federer_5_2_12]: Federer 5.2.12, pp. 550–551. Here
    T = R^m with the Euclidean metric, VT = V with the metric of the norm
    NV, h_delta is [holder_constant] of 5.2.1, |Omega| is the square norm
    over R^m and |omega|_{b,rho} the square norm over U(b,rho), as in
    5.2.1, p. 532, with the norm NV. The support of Omega is the closure
    of {x : Omega(x) <> 0}. Federer prints spt Omega in B(0, 3 rho/2); his
    proof treats b = 0, and the translated statement has B(b, 3 rho/2).
    The standing hypothesis 0 < m of section 5.2 is retained. *)
Theorem federer_5_2_12 (b : T) (rho delta : R) (omega : X -> V) :
  0 < rho -> 0 < delta <= 1 ->
  (exists z, metric_closed_ball b rho z /\ omega z = 0) ->
  (@holder_constant R T VT (metric_closed_ball b rho) omega delta < +oo)%E ->
  exists Omega : X -> V,
    (forall x, metric_closed_ball b rho x -> Omega x = omega x) /\
    closure [set x : T | Omega x <> 0] `<=`
      metric_closed_ball b (3 * rho / 2) /\
    (@holder_constant R T VT setT Omega delta <=
      9%:E *
      @holder_constant R T VT (metric_closed_ball b rho) omega delta)%E /\
    (measure_lp_norm mu NV 2 (partial_function_total Omega) <=
      (2 ^+ m)%:E *
      measure_lp_norm (measure_restrict mu (metric_open_ball b rho))
        NV 2 (partial_function_total omega))%E.
Proof.
move=> hrho hdelta [z [hz homz]] hfin.
have [hd1 hd2] := andP hdelta.
pose U := metric_closed_ball b rho.
pose h := @holder_constant R T VT U omega delta.
have h0 : (0 <= h)%E := holder_constant_nonnegative _ _ _.
pose c := fine h.
have hcE : h = c%:E by rewrite /c fineK // ge0_fin_numE.
have hc : 0 <= c by rewrite -lee_fin -hcE.
have hle : (h <= c%:E)%E by rewrite hcE.
have [_ hbound] := @holder_constant_finite_bound R T VT U omega delta c hle.
have hBall x : U x <-> N (x - b) <= rho.
  rewrite /U /metric_closed_ball /= inner_metric_distanceE.
  by rewrite -opprB inner_normN.
pose omega0 := fun y : X => omega (y + b).
have hHolder0 (y y' : X) : N y <= rho -> N y' <= rho ->
    NV (omega0 y - omega0 y') <= c * real_power (N (y - y')) delta.
  move=> hy hy'.
  have hu : U (y + b) by apply/hBall; rewrite addrK.
  have hu' : U (y' + b) by apply/hBall; rewrite addrK.
  have := hbound _ _ hu hu'.
  rewrite real_norm_metric_distanceE inner_metric_distanceE.
  by rewrite opprD addrACA subrr addr0.
have hz0 : N (z - b) <= rho by apply/hBall.
have hom0 : omega0 (z - b) = 0 by rewrite /omega0 subrK.
pose Omega0 := @radial_holder_extension R m V rho omega0.
pose Omega := fun x : X => Omega0 (x - b).
have hH0 := @radial_holder_extension_holder R m V NV hNV rho delta c hrho
  hdelta hc omega0 (z - b) hz0 hom0 hHolder0.
have hB0 := @radial_holder_extension_bound R m V NV hNV rho delta c hrho
  hdelta hc omega0 (z - b) hz0 hom0 hHolder0.
exists Omega; split.
  move=> x /hBall hx.
  by rewrite /Omega /Omega0 radial_holder_extension_agrees // /omega0 subrK.
split.
  rewrite [X in _ `<=` X](closure_id _).1; last first.
    exact: metric_closed_ball_closed.
  apply: closureS=> x hx.
  rewrite /metric_closed_ball /= inner_metric_distanceE -opprB inner_normN.
  have [hx'|hx'] := ltP (N (x - b)) (3 * rho / 2); first exact: ltW.
  by exfalso; apply: hx; rewrite /Omega /Omega0 radial_holder_extension_outer.
split.
  have h9 : is_holder_bound setT (Omega : T -> VT) delta (9 * c).
    split; first by rewrite mulr_ge0 ?ler0n.
    move=> x u _ _; rewrite real_norm_metric_distanceE inner_metric_distanceE.
    have e : x - b - (u - b) = x - u by rewrite opprB addrA subrK.
    by have := hH0 (x - b) (u - b); rewrite e.
  apply: le_trans (holder_constant_least_finite h9) _.
  by rewrite -/h hcE.
pose g := fun y : X => NV (Omega0 y) ^+ 2.
pose w := fun y : X => NV (omega0 (radial_retraction rho y)) ^+ 2.
have hp : (1 <= 2 :> R) by rewrite ler1n.
have hHO (x u : X) :
    NV (Omega x - Omega u) <= 9 * c * real_power (N (x - u)) delta.
  have e : x - b - (u - b) = x - u by rewrite opprB addrA subrK.
  by have := hH0 (x - b) (u - b); rewrite e.
have hClass := @holder_regularization_continuous R m V NV Omega delta (9 * c)
  hd1 (mulr_ge0 (ler0n _ 9) hc) hHO.
have hMeas := @norm_class_zero_total_measurable R X V N NV hN hNV mu hmu
  (@euclidean_distribution_measure_open R m) Omega hClass.
have [_ [a1 [ha1 hE1]]] := @measure_lp_norm_specification R X V NV hNV mu 2
  (partial_function_total Omega) hmu hp hMeas.
pose B := metric_open_ball b rho.
have hBm : measure_measurable mu B.
  exact: (borel_regular_borel_measurable hmu
    (euclidean_lebesgue_borel_regular R m)
    (open_borel_set (metric_open_ball_open b rho))).
have hBall' x : B x <-> N (x - b) < rho.
  rewrite /B /metric_open_ball /= inner_metric_distanceE.
  by rewrite -opprB inner_normN.
have hOmB x : B x -> Omega x = omega x.
  move=> /hBall' hx.
  rewrite /Omega /Omega0 radial_holder_extension_agrees ?ltW //.
  by rewrite /omega0 subrK.
have hMeasB : is_measure_measurable_function (measure_restrict mu B)
    (partial_function_total (omega : X -> VT)).
  constructor.
    rewrite partial_function_total_domain.
    exact: measure_almost_everywhere_true (measure_restrict_is_measure hmu B).
  move=> W hW; rewrite partial_function_total_preimage.
  apply: restricted_measurable_of_trace.
  have e : (omega : X -> VT) @^-1` W `&` B = (Omega : X -> VT) @^-1` W `&` B.
    apply/seteqP; split=> x [hx hxB]; split=> //=.
    - by rewrite hOmB.
    - by rewrite -hOmB.
  rewrite e; apply: (measure_measurable_intersection hmu _ hBm).
  have := measurable_function_open_preimage hMeas hW.
  by rewrite partial_function_total_preimage.
have [_ [a2 [ha2 hE2]]] := @measure_lp_norm_specification R X V NV hNV
  (measure_restrict mu B) 2 (partial_function_total omega)
  (measure_restrict_is_measure hmu B) hp hMeasB.
rewrite hE1 hE2.
have h1 : is_measure_integral mu (real_total_integrand g) a1.
  have hG := measure_integral_graph_equivalent
    (norm_square_total_graph Omega) ha1.
  have h' := translate_total_integral b hG.
  apply: (measure_integral_graph_equivalent _ h')=> x y.
  rewrite !real_total_integrand_graph /g /Omega.
  by rewrite [b + x]addrC addrK.
have h2 :
    is_measure_integral mu (real_total_integrand (radial_ball_data rho w)) a2.
  have hZ := (restricted_integral_zero_extension_iff hmu _ a2 hBm).1 ha2.
  have hT : is_measure_integral mu
      (real_total_integrand (fun x => radial_ball_data rho w (x - b))) a2.
    apply: (measure_integral_graph_equivalent _ hZ)=> x y.
    rewrite partial_function_zero_extension_graph real_total_integrand_graph.
    rewrite /radial_ball_data.
    have [hx|hx] := ltP (N (x - b)) rho.
      have hxB : B x by apply/hBall'.
      rewrite /w radial_retraction_inner ?ltW // /omega0 subrK.
      split=> [[[_ hy]|[hn _]]|hy].
      - by move/norm_square_total_graph: hy; rewrite real_total_integrand_graph.
      - by exfalso; exact: hn hxB.
      left; split=> //; apply/norm_square_total_graph.
      exact/real_total_integrand_graph.
    have hxB : ~ B x by move/hBall'; rewrite ltNge hx.
    split=> [[[hn _]|[_ ->]]|<-].
    - by exfalso; exact: hxB hn.
    - by [].
    - by right.
  have h' := translate_total_integral b hT.
  apply: (measure_integral_graph_equivalent _ h')=> x y.
  by rewrite !real_total_integrand_graph [b + x]addrC addrK.
have hSq := radial_holder_square_integral_bound hrho hdelta hc hz0 hom0
  hHolder0 h1 h2.
have ha10 : (0 <= a1)%E.
  by apply: (total_integral_nonnegative hmu _ h1)=> x; exact: sqr_ge0.
have ha20 : (0 <= a2)%E.
  apply: (total_integral_nonnegative hmu _ h2)=> x.
  by rewrite /radial_ball_data; case: ifP=> // _; exact: sqr_ge0.
case: a2 ha20 hSq {ha2 hE2 h2}=> [r2| |] // hr2 hSq; last first.
  rewrite /extended_positive_power mulry gtr0_sg ?exprn_gt0 ?ltr0n //.
  by rewrite mul1e leey.
case: a1 ha10 hSq {ha1 hE1 h1}=> [r1| |] // hr1 hSq.
rewrite /extended_positive_power -EFinM lee_fin.
rewrite lee_fin in hr1 hr2.
by apply: square_root_comparison.
Qed.

End RadialHolderExtensionTheorem.
